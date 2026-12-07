import SeqCheck
import AllMaps
open FM
#eval emit "逐位跨度0" (changeSpans 0 (dirs.flatMap fun d => segs 4 d false))
#eval emit "逐位跨度1" (changeSpans 1 (dirs.flatMap fun d => segs 4 d false))
#eval emit "逐位跨度2" (changeSpans 2 (dirs.flatMap fun d => segs 4 d false))
#eval emit "逐位跨度3" (changeSpans 3 (dirs.flatMap fun d => segs 4 d false))
#eval emit "逐位跨度4" (changeSpans 4 (dirs.flatMap fun d => segs 4 d false))
