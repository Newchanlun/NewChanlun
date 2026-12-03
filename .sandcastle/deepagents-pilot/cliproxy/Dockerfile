# syntax=docker/dockerfile:1
FROM golang:1.26.10-bookworm@sha256:5de7c99eb78ca5e515a4c340235d0955ec5964a5071c492c15503d7c267da473 AS deps
WORKDIR /src
COPY go.mod go.sum ./
RUN go mod download

FROM deps AS verify
COPY . .
RUN --network=none mkdir -p /out/receipts && \
    go test -race -count=1 -timeout=120s ./sdk/cliproxy/auth ./sdk/cliproxy \
      -run 'TestPreflightReceipt|TestRoundTripperFor|TestPreflightRoundTripperFor' -v > /out/go-test.txt 2>&1 || (cat /out/go-test.txt; exit 1)
RUN --network=none PREFLIGHT_FIXTURES=/out/receipts go test -tags preflight_test_roots -race -count=1 -timeout=120s \
      ./sdk/preflightreceipt -v >> /out/go-test.txt 2>&1 || (cat /out/go-test.txt; exit 1)
RUN --network=none go test -tags preflight_test_roots -race -c -o /tmp/preflightreceipt.test ./sdk/preflightreceipt && \
    mkdir -p /tmp/nonroot-test && chown 1000:1000 /tmp/nonroot-test && \
    setpriv --reuid=1000 --regid=1000 --clear-groups \
      env HOME=/tmp/nonroot-test TMPDIR=/tmp/nonroot-test PREFLIGHT_REQUIRE_NONROOT=1 \
      /tmp/preflightreceipt.test -test.count=1 -test.timeout=120s -test.v \
      -test.run 'TestR261|TestR262|TestR263|TestR264|TestR265|TestR266|TestR267|TestR268|TestR269|TestR270|TestR271|TestR272' >> /out/go-test.txt 2>&1 || (cat /out/go-test.txt; exit 1) && \
    rm -rf /tmp/preflightreceipt.test /tmp/nonroot-test
RUN --network=none PREFLIGHT_FIXTURES=/out/receipts go test -tags preflight_test_roots -race -count=1 -timeout=120s \
      ./sdk/cliproxy/auth ./sdk/api/handlers ./internal/api ./internal/api/middleware ./internal/pluginhost ./internal/runtime/executor ./internal/runtime/executor/helps \
      -run 'TestPreflightReceipt|TestReviewReceipt|TestCodexSSEScanner' -v >> /out/go-test.txt 2>&1 || (cat /out/go-test.txt; exit 1)
ARG PATCH_REV=preflight-v2-review-seal
RUN --network=none CGO_ENABLED=1 GOOS=linux go build -buildvcs=false \
    -ldflags="-s -w -X main.Version=8.0.63-preflight-v2 -X main.Commit=6db7d4b8+${PATCH_REV} -X main.BuildDate=2026-11-30T00:00:00Z" \
    -o /out/cli-proxy-api ./cmd/server/ && /out/cli-proxy-api --help > /out/version.txt 2>&1

# Match Blackhole's runtime base, without touching its checkout or service.
FROM debian:bookworm-slim AS runtime-check
COPY --from=verify /out/cli-proxy-api /usr/local/bin/cli-proxy-api
USER 1000:1000
RUN --network=none /usr/local/bin/cli-proxy-api --help > /tmp/runtime.txt 2>&1

FROM scratch AS artifacts
COPY --from=verify /out/ /
COPY --from=runtime-check /tmp/runtime.txt /runtime.txt
