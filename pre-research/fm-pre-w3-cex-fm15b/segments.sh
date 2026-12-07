#!/bin/bash
set -eu
bash localmod.sh AuditBase > base.log 2>&1
bash localmod.sh SegmentCheck > segment-check.log 2>&1
bash localmod.sh AllMaps > maps.log 2>&1
bash run.sh lean ../../RunSegments.lean > segments.log 2>&1
