from pathlib import Path
import sys
with Path("REPORT.md").open("a") as stream:
    for line in sys.stdin: stream.write(line)
