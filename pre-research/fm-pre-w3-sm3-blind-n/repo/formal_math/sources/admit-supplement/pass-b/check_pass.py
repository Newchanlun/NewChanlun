#!/usr/bin/env python3
"""Independent self-check script for #2337 FM-09d supplement Pass B."""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

EXPECTED_MANIFEST_DIGEST = (
    "b72681566c3a980f276ac808ac3dbfda4b775ff5f5c8a56bc048feacbc23219d"
)
EXPECTED_CORPUS_FINGERPRINT = (
    "b6a35574ed6db3625da6d18f4e11c8976874ba66b0e888362e1769483f0c0a0d"
)
EXPECTED_COUNT = 79
EXPECTED_KEYS = [
    "id",
    "lesson",
    "line",
    "quote_spans",
    "author_spans",
    "verdict",
    "nonauthor_kind",
    "reason",
    "author_text_sha256",
]
VALID_VERDICTS = {"clean", "trimmed", "reject"}
VALID_NONAUTHOR_KINDS = {
    "none",
    "editor_note",
    "quoted_other",
    "reader",
    "non_body",
    "not_found",
}
DEFAULT_INPUT_PATH = Path(__file__).resolve().parent.parent / "missing_lines.jsonl"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compute_corpus_fingerprint(blog_dir: Path) -> str:
    md_files = sorted(blog_dir.glob("*.md"), key=lambda p: p.name)
    if not md_files:
        raise RuntimeError(f"No markdown files found in {blog_dir}")
    hasher = hashlib.sha256()
    for p in md_files:
        digest = sha256_file(p)
        hasher.update(f"{digest}  {p.name}\n".encode("utf-8"))
    return hasher.hexdigest()


def is_strict_int(val: object) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def validate_spans(
    spans: object,
    raw_len: int,
    label: str,
    rec_id: int,
    errors: list[str],
) -> list[tuple[int, int]] | None:
    if not isinstance(spans, list):
        errors.append(f"id={rec_id}: {label} must be a list")
        return None
    parsed: list[tuple[int, int]] = []
    prev_end = -1
    for i, seg in enumerate(spans):
        if (
            not isinstance(seg, list)
            or len(seg) != 2
            or not is_strict_int(seg[0])
            or not is_strict_int(seg[1])
        ):
            errors.append(f"id={rec_id}: {label}[{i}] must be [int, int], got {seg!r}")
            return None
        s, e = seg
        if not (0 <= s < e <= raw_len):
            errors.append(
                f"id={rec_id}: {label}[{i}]={[s, e]} out of bounds [0, {raw_len}]"
            )
            return None
        if s < prev_end:
            errors.append(
                f"id={rec_id}: {label}[{i}]={[s, e]} overlaps or is not ordered after {prev_end}"
            )
            return None
        prev_end = e
        parsed.append((s, e))
    return parsed


def main() -> int:
    script_path = Path(__file__).resolve()
    script_dir = script_path.parent
    repo_root = script_path.parents[4]

    parser = argparse.ArgumentParser(description="Validate Pass B annotations.jsonl")
    parser.add_argument(
        "--input",
        type=Path,
        default=DEFAULT_INPUT_PATH,
        help="Path to missing_lines.jsonl",
    )
    parser.add_argument(
        "--annotations",
        type=Path,
        default=script_dir / "annotations.jsonl",
        help="Path to annotations.jsonl",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=repo_root,
        help="Repository root containing docs/chanlun/text/blog/",
    )
    args = parser.parse_args()

    errors: list[str] = []

    # 1. Input manifest sha256
    if not args.input.is_file():
        print(f"FAIL: input file not found: {args.input}", file=sys.stderr)
        return 1
    actual_input_sha = sha256_file(args.input)
    if actual_input_sha != EXPECTED_MANIFEST_DIGEST:
        errors.append(
            f"input sha256 mismatch: expected {EXPECTED_MANIFEST_DIGEST}, got {actual_input_sha}"
        )

    # 2. Corpus fingerprint check against frozen blog directory and CORPUS_FINGERPRINT
    blog_dir = args.repo_root / "docs/chanlun/text/blog"
    fp_file = args.repo_root / "formal_math/sources/admit/CORPUS_FINGERPRINT"
    if not fp_file.is_file():
        errors.append(f"CORPUS_FINGERPRINT not found: {fp_file}")
    else:
        fp_declared = fp_file.read_text(encoding="utf-8").strip().split()[0]
        if fp_declared != EXPECTED_CORPUS_FINGERPRINT:
            errors.append(
                f"CORPUS_FINGERPRINT file mismatch: expected {EXPECTED_CORPUS_FINGERPRINT}, got {fp_declared}"
            )
    actual_corpus_fp = compute_corpus_fingerprint(blog_dir)
    if actual_corpus_fp != EXPECTED_CORPUS_FINGERPRINT:
        errors.append(
            f"corpus fingerprint mismatch: expected {EXPECTED_CORPUS_FINGERPRINT}, got {actual_corpus_fp}"
        )

    # 3. Load input items
    input_lines = args.input.read_text(encoding="utf-8").splitlines()
    input_items = [json.loads(line) for line in input_lines if line.strip()]
    if len(input_items) != EXPECTED_COUNT:
        errors.append(
            f"input item count mismatch: expected {EXPECTED_COUNT}, got {len(input_items)}"
        )

    # 4. Load annotations.jsonl strictly (exact line count, no trailing summary or blank lines)
    if not args.annotations.is_file():
        print(f"FAIL: annotations file not found: {args.annotations}", file=sys.stderr)
        return 1
    ann_raw_text = args.annotations.read_text(encoding="utf-8")
    if not ann_raw_text.endswith("\n"):
        errors.append("annotations.jsonl must end with a single newline")
    ann_lines = ann_raw_text.splitlines()
    if len(ann_lines) != EXPECTED_COUNT:
        errors.append(
            f"annotations.jsonl line count mismatch: expected {EXPECTED_COUNT}, got {len(ann_lines)}"
        )

    ann_records: list[dict[str, object]] = []
    for idx, line in enumerate(ann_lines, 1):
        if not line.strip():
            errors.append(f"line {idx}: blank line is not allowed")
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError as exc:
            errors.append(f"line {idx}: invalid JSON: {exc}")
            continue
        if not isinstance(obj, dict):
            errors.append(f"line {idx}: JSON value must be an object")
            continue
        keys = list(obj.keys())
        if keys != EXPECTED_KEYS:
            errors.append(
                f"line {idx}: key order/set mismatch: expected {EXPECTED_KEYS}, got {keys}"
            )
        ann_records.append(obj)

    if errors:
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1

    # 5. Row-by-row SPEC invariant verification
    blog_cache: dict[Path, list[str]] = {}
    verdict_counts = {"clean": 0, "trimmed": 0, "reject": 0}
    seen_ids: set[int] = set()

    for idx, (inp, rec) in enumerate(zip(input_items, ann_records), 1):
        rec_id = rec["id"]
        lesson = rec["lesson"]
        line_no = rec["line"]
        verdict = rec["verdict"]
        kind = rec["nonauthor_kind"]
        reason = rec["reason"]
        sha = rec["author_text_sha256"]

        if not is_strict_int(rec_id):
            errors.append(f"row {idx}: id must be int, got {rec_id!r}")
            continue
        if rec_id in seen_ids:
            errors.append(f"row {idx}: duplicate id={rec_id}")
        seen_ids.add(rec_id)

        if rec_id != inp["id"]:
            errors.append(f"row {idx}: id order mismatch: expected {inp['id']}, got {rec_id}")
        if not isinstance(lesson, str) or len(lesson) != 3 or not lesson.isdigit():
            errors.append(f"id={rec_id}: lesson must be 3-digit string, got {lesson!r}")
        elif lesson != inp["lesson"]:
            errors.append(f"id={rec_id}: lesson mismatch: expected {inp['lesson']!r}, got {lesson!r}")
        if not is_strict_int(line_no) or line_no < 1:
            errors.append(f"id={rec_id}: line must be int >= 1, got {line_no!r}")
            continue
        elif line_no != inp["line"]:
            errors.append(f"id={rec_id}: line mismatch: expected {inp['line']}, got {line_no}")

        src_path = args.repo_root / inp["source_path"]
        if src_path not in blog_cache:
            if not src_path.is_file():
                errors.append(f"id={rec_id}: source_path not found: {src_path}")
                continue
            blog_cache[src_path] = src_path.read_text(encoding="utf-8").split("\n")
        src_lines = blog_cache[src_path]
        if line_no > len(src_lines):
            errors.append(f"id={rec_id}: line {line_no} > file length {len(src_lines)}")
            continue
        raw_line = src_lines[line_no - 1]
        raw_len = len(raw_line)

        q_spans = validate_spans(rec["quote_spans"], raw_len, "quote_spans", rec_id, errors)
        a_spans = validate_spans(rec["author_spans"], raw_len, "author_spans", rec_id, errors)
        if q_spans is None or a_spans is None:
            continue

        # Verify quote_spans matches input quote when non-empty
        if q_spans:
            q_text = "".join(raw_line[s:e] for s, e in q_spans)
            if len(q_spans) == 1 and q_text != inp["quote"]:
                errors.append(
                    f"id={rec_id}: single quote_span text does not equal input quote"
                )
            elif len(q_spans) > 1:
                for s, e in q_spans:
                    if raw_line[s:e] not in inp["quote"]:
                        errors.append(
                            f"id={rec_id}: quote_span segment {[s, e]} not found in input quote"
                        )

        # Verify every author_span lies inside a single quote_span
        for as_, ae in a_spans:
            if not any(qs <= as_ and ae <= qe for qs, qe in q_spans):
                errors.append(
                    f"id={rec_id}: author_span {[as_, ae]} not contained within any quote_span {q_spans}"
                )

        if verdict not in VALID_VERDICTS:
            errors.append(f"id={rec_id}: invalid verdict {verdict!r}")
            continue
        if kind not in VALID_NONAUTHOR_KINDS:
            errors.append(f"id={rec_id}: invalid nonauthor_kind {kind!r}")
            continue
        if not isinstance(reason, str) or not reason.strip():
            errors.append(f"id={rec_id}: reason must be non-empty string")
        if not isinstance(sha, str):
            errors.append(f"id={rec_id}: author_text_sha256 must be str")
            continue

        q_total = sum(e - s for s, e in q_spans)
        a_total = sum(e - s for s, e in a_spans)

        if verdict == "clean":
            if not q_spans or a_spans != q_spans:
                errors.append(
                    f"id={rec_id}: clean verdict requires non-empty quote_spans == author_spans"
                )
            if kind != "none":
                errors.append(f"id={rec_id}: clean verdict requires nonauthor_kind=='none', got {kind!r}")
        elif verdict == "trimmed":
            if not a_spans or a_total >= q_total:
                errors.append(
                    f"id={rec_id}: trimmed verdict requires non-empty author_spans strictly smaller than quote_spans"
                )
            if kind in ("none", "not_found"):
                errors.append(
                    f"id={rec_id}: trimmed verdict cannot have nonauthor_kind={kind!r}"
                )
            if isinstance(reason, str) and reason.strip() == "干净":
                errors.append(f"id={rec_id}: trimmed verdict must explain non-author text in reason")
        elif verdict == "reject":
            if a_spans:
                errors.append(f"id={rec_id}: reject verdict requires empty author_spans")
            if kind == "none":
                errors.append(f"id={rec_id}: reject verdict cannot have nonauthor_kind=='none'")
            if not q_spans and kind != "not_found":
                errors.append(f"id={rec_id}: empty quote_spans requires nonauthor_kind=='not_found'")
            if q_spans and kind == "not_found":
                errors.append(f"id={rec_id}: nonauthor_kind=='not_found' requires empty quote_spans")
            if isinstance(reason, str) and reason.strip() == "干净":
                errors.append(f"id={rec_id}: reject verdict must explain non-author text in reason")

        expected_sha = (
            hashlib.sha256(
                "".join(raw_line[s:e] for s, e in a_spans).encode("utf-8")
            ).hexdigest()
            if a_spans
            else ""
        )
        if sha != expected_sha:
            errors.append(
                f"id={rec_id}: author_text_sha256 mismatch: expected {expected_sha!r}, got {sha!r}"
            )

        verdict_counts[verdict] += 1

    if errors:
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1

    print(
        f"PASS: verified {len(ann_records)} records "
        f"(clean={verdict_counts['clean']}, trimmed={verdict_counts['trimmed']}, reject={verdict_counts['reject']}); "
        f"input_sha256={actual_input_sha}; corpus_fingerprint={actual_corpus_fp}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
