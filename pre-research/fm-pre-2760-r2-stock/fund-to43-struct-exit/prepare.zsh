#!/bin/zsh
set -eu
cd "${0:A:h}"
D=/Volumes/AgentStorage/fm-2753-r2
X=${X46_PARENT:-/Volumes/AgentStorage/fm-2756-b11c6-review.a2Es3a}
L="$PWD/lib/ChanLab/Proved"; mkdir -p "$L/Fin/StockVoices" "$L/Fin/FundPriceExit" lib/TO43
[[ -e "$L/Tower" ]] || ln -s "${TOWER_LIB:-$X/objects}/ChanLab/Proved/Tower" "$L/Tower"
[[ -e "$L/Signal" ]] || ln -s "${CERTIFIER_LIB:-$D/fund-7a-canonical/rebuilt/obj}/ChanLab/Proved/Signal" "$L/Signal"
[[ -d "$L/Tower" && -d "$L/Signal" ]] || { print -u2 "匹配缓存缺失：设置 TOWER_LIB、CERTIFIER_LIB 指向相应库根"; exit 1; }
for f in FundFills StockVoices/Allocation FundPriceExit/Execution FundPriceExit/Bounds; do
  echo "编译已入库 $f"
  ./use.zsh -o "$L/Fin/$f.olean" "ChanLab/Proved/Fin/$f.lean"
done
