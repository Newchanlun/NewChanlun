module
public import Walk
public import Pieces
@[expose] public section
namespace Technical.Kernel
open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Alt
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem w141 : segmentTrace.walkMain ps0 (423 + ·) ps423 285 = gs141 := by decide +kernel
theorem w140 : segmentTrace.walkMain ps0 (420 + ·) ps420 286 = gs140 := by
  have sel : ps420.inits.findSome? atTimeMain = some (3,.noGap,2,p423,0) :=
    firstPrefix (r := ps426) (l := [p420, p421, p422, p423, p424, p425]) (by decide +kernel)
  exact (walk_step ps0 ps420 ps423 420 285 2 p423 g140 sel rfl rfl).trans
    (congrArg (g140 :: ·) w141)
theorem w139 : segmentTrace.walkMain ps0 (417 + ·) ps417 287 = gs139 := by
  have sel : ps417.inits.findSome? atTimeMain = some (3,.noGap,2,p420,0) :=
    firstPrefix (r := ps423) (l := [p417, p418, p419, p420, p421, p422]) (by decide +kernel)
  exact (walk_step ps0 ps417 ps420 417 286 2 p420 g139 sel rfl rfl).trans
    (congrArg (g139 :: ·) w140)
theorem w138 : segmentTrace.walkMain ps0 (414 + ·) ps414 288 = gs138 := by
  have sel : ps414.inits.findSome? atTimeMain = some (3,.noGap,2,p417,0) :=
    firstPrefix (r := ps420) (l := [p414, p415, p416, p417, p418, p419]) (by decide +kernel)
  exact (walk_step ps0 ps414 ps417 414 287 2 p417 g138 sel rfl rfl).trans
    (congrArg (g138 :: ·) w139)
theorem w137 : segmentTrace.walkMain ps0 (411 + ·) ps411 289 = gs137 := by
  have sel : ps411.inits.findSome? atTimeMain = some (3,.noGap,2,p414,0) :=
    firstPrefix (r := ps417) (l := [p411, p412, p413, p414, p415, p416]) (by decide +kernel)
  exact (walk_step ps0 ps411 ps414 411 288 2 p414 g137 sel rfl rfl).trans
    (congrArg (g137 :: ·) w138)
theorem w136 : segmentTrace.walkMain ps0 (408 + ·) ps408 290 = gs136 := by
  have sel : ps408.inits.findSome? atTimeMain = some (3,.noGap,2,p411,0) :=
    firstPrefix (r := ps414) (l := [p408, p409, p410, p411, p412, p413]) (by decide +kernel)
  exact (walk_step ps0 ps408 ps411 408 289 2 p411 g136 sel rfl rfl).trans
    (congrArg (g136 :: ·) w137)
theorem w135 : segmentTrace.walkMain ps0 (405 + ·) ps405 291 = gs135 := by
  have sel : ps405.inits.findSome? atTimeMain = some (3,.noGap,2,p408,0) :=
    firstPrefix (r := ps411) (l := [p405, p406, p407, p408, p409, p410]) (by decide +kernel)
  exact (walk_step ps0 ps405 ps408 405 290 2 p408 g135 sel rfl rfl).trans
    (congrArg (g135 :: ·) w136)
theorem w134 : segmentTrace.walkMain ps0 (402 + ·) ps402 292 = gs134 := by
  have sel : ps402.inits.findSome? atTimeMain = some (3,.noGap,2,p405,0) :=
    firstPrefix (r := ps408) (l := [p402, p403, p404, p405, p406, p407]) (by decide +kernel)
  exact (walk_step ps0 ps402 ps405 402 291 2 p405 g134 sel rfl rfl).trans
    (congrArg (g134 :: ·) w135)
theorem w133 : segmentTrace.walkMain ps0 (399 + ·) ps399 293 = gs133 := by
  have sel : ps399.inits.findSome? atTimeMain = some (3,.noGap,2,p402,0) :=
    firstPrefix (r := ps405) (l := [p399, p400, p401, p402, p403, p404]) (by decide +kernel)
  exact (walk_step ps0 ps399 ps402 399 292 2 p402 g133 sel rfl rfl).trans
    (congrArg (g133 :: ·) w134)
theorem w132 : segmentTrace.walkMain ps0 (396 + ·) ps396 294 = gs132 := by
  have sel : ps396.inits.findSome? atTimeMain = some (3,.noGap,2,p399,0) :=
    firstPrefix (r := ps402) (l := [p396, p397, p398, p399, p400, p401]) (by decide +kernel)
  exact (walk_step ps0 ps396 ps399 396 293 2 p399 g132 sel rfl rfl).trans
    (congrArg (g132 :: ·) w133)
theorem w131 : segmentTrace.walkMain ps0 (393 + ·) ps393 295 = gs131 := by
  have sel : ps393.inits.findSome? atTimeMain = some (3,.noGap,2,p396,0) :=
    firstPrefix (r := ps399) (l := [p393, p394, p395, p396, p397, p398]) (by decide +kernel)
  exact (walk_step ps0 ps393 ps396 393 294 2 p396 g131 sel rfl rfl).trans
    (congrArg (g131 :: ·) w132)
theorem w130 : segmentTrace.walkMain ps0 (390 + ·) ps390 296 = gs130 := by
  have sel : ps390.inits.findSome? atTimeMain = some (3,.noGap,2,p393,0) :=
    firstPrefix (r := ps396) (l := [p390, p391, p392, p393, p394, p395]) (by decide +kernel)
  exact (walk_step ps0 ps390 ps393 390 295 2 p393 g130 sel rfl rfl).trans
    (congrArg (g130 :: ·) w131)
theorem w129 : segmentTrace.walkMain ps0 (387 + ·) ps387 297 = gs129 := by
  have sel : ps387.inits.findSome? atTimeMain = some (3,.noGap,2,p390,0) :=
    firstPrefix (r := ps393) (l := [p387, p388, p389, p390, p391, p392]) (by decide +kernel)
  exact (walk_step ps0 ps387 ps390 387 296 2 p390 g129 sel rfl rfl).trans
    (congrArg (g129 :: ·) w130)
theorem w128 : segmentTrace.walkMain ps0 (384 + ·) ps384 298 = gs128 := by
  have sel : ps384.inits.findSome? atTimeMain = some (3,.noGap,2,p387,0) :=
    firstPrefix (r := ps390) (l := [p384, p385, p386, p387, p388, p389]) (by decide +kernel)
  exact (walk_step ps0 ps384 ps387 384 297 2 p387 g128 sel rfl rfl).trans
    (congrArg (g128 :: ·) w129)
theorem w127 : segmentTrace.walkMain ps0 (381 + ·) ps381 299 = gs127 := by
  have sel : ps381.inits.findSome? atTimeMain = some (3,.noGap,2,p384,0) :=
    firstPrefix (r := ps387) (l := [p381, p382, p383, p384, p385, p386]) (by decide +kernel)
  exact (walk_step ps0 ps381 ps384 381 298 2 p384 g127 sel rfl rfl).trans
    (congrArg (g127 :: ·) w128)
theorem w126 : segmentTrace.walkMain ps0 (378 + ·) ps378 300 = gs126 := by
  have sel : ps378.inits.findSome? atTimeMain = some (3,.noGap,2,p381,0) :=
    firstPrefix (r := ps384) (l := [p378, p379, p380, p381, p382, p383]) (by decide +kernel)
  exact (walk_step ps0 ps378 ps381 378 299 2 p381 g126 sel rfl rfl).trans
    (congrArg (g126 :: ·) w127)
theorem w125 : segmentTrace.walkMain ps0 (375 + ·) ps375 301 = gs125 := by
  have sel : ps375.inits.findSome? atTimeMain = some (3,.noGap,2,p378,0) :=
    firstPrefix (r := ps381) (l := [p375, p376, p377, p378, p379, p380]) (by decide +kernel)
  exact (walk_step ps0 ps375 ps378 375 300 2 p378 g125 sel rfl rfl).trans
    (congrArg (g125 :: ·) w126)
theorem w124 : segmentTrace.walkMain ps0 (372 + ·) ps372 302 = gs124 := by
  have sel : ps372.inits.findSome? atTimeMain = some (3,.noGap,2,p375,0) :=
    firstPrefix (r := ps378) (l := [p372, p373, p374, p375, p376, p377]) (by decide +kernel)
  exact (walk_step ps0 ps372 ps375 372 301 2 p375 g124 sel rfl rfl).trans
    (congrArg (g124 :: ·) w125)
theorem w123 : segmentTrace.walkMain ps0 (369 + ·) ps369 303 = gs123 := by
  have sel : ps369.inits.findSome? atTimeMain = some (3,.noGap,2,p372,0) :=
    firstPrefix (r := ps375) (l := [p369, p370, p371, p372, p373, p374]) (by decide +kernel)
  exact (walk_step ps0 ps369 ps372 369 302 2 p372 g123 sel rfl rfl).trans
    (congrArg (g123 :: ·) w124)
theorem w122 : segmentTrace.walkMain ps0 (366 + ·) ps366 304 = gs122 := by
  have sel : ps366.inits.findSome? atTimeMain = some (3,.noGap,2,p369,0) :=
    firstPrefix (r := ps372) (l := [p366, p367, p368, p369, p370, p371]) (by decide +kernel)
  exact (walk_step ps0 ps366 ps369 366 303 2 p369 g122 sel rfl rfl).trans
    (congrArg (g122 :: ·) w123)
theorem w121 : segmentTrace.walkMain ps0 (363 + ·) ps363 305 = gs121 := by
  have sel : ps363.inits.findSome? atTimeMain = some (3,.noGap,2,p366,0) :=
    firstPrefix (r := ps369) (l := [p363, p364, p365, p366, p367, p368]) (by decide +kernel)
  exact (walk_step ps0 ps363 ps366 363 304 2 p366 g121 sel rfl rfl).trans
    (congrArg (g121 :: ·) w122)
theorem w120 : segmentTrace.walkMain ps0 (360 + ·) ps360 306 = gs120 := by
  have sel : ps360.inits.findSome? atTimeMain = some (3,.noGap,2,p363,0) :=
    firstPrefix (r := ps366) (l := [p360, p361, p362, p363, p364, p365]) (by decide +kernel)
  exact (walk_step ps0 ps360 ps363 360 305 2 p363 g120 sel rfl rfl).trans
    (congrArg (g120 :: ·) w121)
theorem w119 : segmentTrace.walkMain ps0 (357 + ·) ps357 307 = gs119 := by
  have sel : ps357.inits.findSome? atTimeMain = some (3,.noGap,2,p360,0) :=
    firstPrefix (r := ps363) (l := [p357, p358, p359, p360, p361, p362]) (by decide +kernel)
  exact (walk_step ps0 ps357 ps360 357 306 2 p360 g119 sel rfl rfl).trans
    (congrArg (g119 :: ·) w120)
theorem w118 : segmentTrace.walkMain ps0 (354 + ·) ps354 308 = gs118 := by
  have sel : ps354.inits.findSome? atTimeMain = some (3,.noGap,2,p357,0) :=
    firstPrefix (r := ps360) (l := [p354, p355, p356, p357, p358, p359]) (by decide +kernel)
  exact (walk_step ps0 ps354 ps357 354 307 2 p357 g118 sel rfl rfl).trans
    (congrArg (g118 :: ·) w119)
theorem w117 : segmentTrace.walkMain ps0 (351 + ·) ps351 309 = gs117 := by
  have sel : ps351.inits.findSome? atTimeMain = some (3,.noGap,2,p354,0) :=
    firstPrefix (r := ps357) (l := [p351, p352, p353, p354, p355, p356]) (by decide +kernel)
  exact (walk_step ps0 ps351 ps354 351 308 2 p354 g117 sel rfl rfl).trans
    (congrArg (g117 :: ·) w118)
theorem w116 : segmentTrace.walkMain ps0 (348 + ·) ps348 310 = gs116 := by
  have sel : ps348.inits.findSome? atTimeMain = some (3,.noGap,2,p351,0) :=
    firstPrefix (r := ps354) (l := [p348, p349, p350, p351, p352, p353]) (by decide +kernel)
  exact (walk_step ps0 ps348 ps351 348 309 2 p351 g116 sel rfl rfl).trans
    (congrArg (g116 :: ·) w117)
theorem w115 : segmentTrace.walkMain ps0 (345 + ·) ps345 311 = gs115 := by
  have sel : ps345.inits.findSome? atTimeMain = some (3,.noGap,2,p348,0) :=
    firstPrefix (r := ps351) (l := [p345, p346, p347, p348, p349, p350]) (by decide +kernel)
  exact (walk_step ps0 ps345 ps348 345 310 2 p348 g115 sel rfl rfl).trans
    (congrArg (g115 :: ·) w116)
theorem w114 : segmentTrace.walkMain ps0 (342 + ·) ps342 312 = gs114 := by
  have sel : ps342.inits.findSome? atTimeMain = some (3,.noGap,2,p345,0) :=
    firstPrefix (r := ps348) (l := [p342, p343, p344, p345, p346, p347]) (by decide +kernel)
  exact (walk_step ps0 ps342 ps345 342 311 2 p345 g114 sel rfl rfl).trans
    (congrArg (g114 :: ·) w115)
theorem w113 : segmentTrace.walkMain ps0 (339 + ·) ps339 313 = gs113 := by
  have sel : ps339.inits.findSome? atTimeMain = some (3,.noGap,2,p342,0) :=
    firstPrefix (r := ps345) (l := [p339, p340, p341, p342, p343, p344]) (by decide +kernel)
  exact (walk_step ps0 ps339 ps342 339 312 2 p342 g113 sel rfl rfl).trans
    (congrArg (g113 :: ·) w114)
theorem w112 : segmentTrace.walkMain ps0 (336 + ·) ps336 314 = gs112 := by
  have sel : ps336.inits.findSome? atTimeMain = some (3,.noGap,2,p339,0) :=
    firstPrefix (r := ps342) (l := [p336, p337, p338, p339, p340, p341]) (by decide +kernel)
  exact (walk_step ps0 ps336 ps339 336 313 2 p339 g112 sel rfl rfl).trans
    (congrArg (g112 :: ·) w113)
theorem w111 : segmentTrace.walkMain ps0 (333 + ·) ps333 315 = gs111 := by
  have sel : ps333.inits.findSome? atTimeMain = some (3,.noGap,2,p336,0) :=
    firstPrefix (r := ps339) (l := [p333, p334, p335, p336, p337, p338]) (by decide +kernel)
  exact (walk_step ps0 ps333 ps336 333 314 2 p336 g111 sel rfl rfl).trans
    (congrArg (g111 :: ·) w112)
theorem w110 : segmentTrace.walkMain ps0 (330 + ·) ps330 316 = gs110 := by
  have sel : ps330.inits.findSome? atTimeMain = some (3,.noGap,2,p333,0) :=
    firstPrefix (r := ps336) (l := [p330, p331, p332, p333, p334, p335]) (by decide +kernel)
  exact (walk_step ps0 ps330 ps333 330 315 2 p333 g110 sel rfl rfl).trans
    (congrArg (g110 :: ·) w111)
theorem w109 : segmentTrace.walkMain ps0 (327 + ·) ps327 317 = gs109 := by
  have sel : ps327.inits.findSome? atTimeMain = some (3,.noGap,2,p330,0) :=
    firstPrefix (r := ps333) (l := [p327, p328, p329, p330, p331, p332]) (by decide +kernel)
  exact (walk_step ps0 ps327 ps330 327 316 2 p330 g109 sel rfl rfl).trans
    (congrArg (g109 :: ·) w110)
theorem w108 : segmentTrace.walkMain ps0 (324 + ·) ps324 318 = gs108 := by
  have sel : ps324.inits.findSome? atTimeMain = some (3,.noGap,2,p327,0) :=
    firstPrefix (r := ps330) (l := [p324, p325, p326, p327, p328, p329]) (by decide +kernel)
  exact (walk_step ps0 ps324 ps327 324 317 2 p327 g108 sel rfl rfl).trans
    (congrArg (g108 :: ·) w109)
theorem w107 : segmentTrace.walkMain ps0 (321 + ·) ps321 319 = gs107 := by
  have sel : ps321.inits.findSome? atTimeMain = some (3,.noGap,2,p324,0) :=
    firstPrefix (r := ps327) (l := [p321, p322, p323, p324, p325, p326]) (by decide +kernel)
  exact (walk_step ps0 ps321 ps324 321 318 2 p324 g107 sel rfl rfl).trans
    (congrArg (g107 :: ·) w108)
theorem w106 : segmentTrace.walkMain ps0 (318 + ·) ps318 320 = gs106 := by
  have sel : ps318.inits.findSome? atTimeMain = some (3,.noGap,2,p321,0) :=
    firstPrefix (r := ps324) (l := [p318, p319, p320, p321, p322, p323]) (by decide +kernel)
  exact (walk_step ps0 ps318 ps321 318 319 2 p321 g106 sel rfl rfl).trans
    (congrArg (g106 :: ·) w107)
theorem w105 : segmentTrace.walkMain ps0 (315 + ·) ps315 321 = gs105 := by
  have sel : ps315.inits.findSome? atTimeMain = some (3,.noGap,2,p318,0) :=
    firstPrefix (r := ps321) (l := [p315, p316, p317, p318, p319, p320]) (by decide +kernel)
  exact (walk_step ps0 ps315 ps318 315 320 2 p318 g105 sel rfl rfl).trans
    (congrArg (g105 :: ·) w106)
theorem w104 : segmentTrace.walkMain ps0 (312 + ·) ps312 322 = gs104 := by
  have sel : ps312.inits.findSome? atTimeMain = some (3,.noGap,2,p315,0) :=
    firstPrefix (r := ps318) (l := [p312, p313, p314, p315, p316, p317]) (by decide +kernel)
  exact (walk_step ps0 ps312 ps315 312 321 2 p315 g104 sel rfl rfl).trans
    (congrArg (g104 :: ·) w105)
theorem w103 : segmentTrace.walkMain ps0 (309 + ·) ps309 323 = gs103 := by
  have sel : ps309.inits.findSome? atTimeMain = some (3,.noGap,2,p312,0) :=
    firstPrefix (r := ps315) (l := [p309, p310, p311, p312, p313, p314]) (by decide +kernel)
  exact (walk_step ps0 ps309 ps312 309 322 2 p312 g103 sel rfl rfl).trans
    (congrArg (g103 :: ·) w104)
theorem w102 : segmentTrace.walkMain ps0 (306 + ·) ps306 324 = gs102 := by
  have sel : ps306.inits.findSome? atTimeMain = some (3,.noGap,2,p309,0) :=
    firstPrefix (r := ps312) (l := [p306, p307, p308, p309, p310, p311]) (by decide +kernel)
  exact (walk_step ps0 ps306 ps309 306 323 2 p309 g102 sel rfl rfl).trans
    (congrArg (g102 :: ·) w103)
theorem w101 : segmentTrace.walkMain ps0 (303 + ·) ps303 325 = gs101 := by
  have sel : ps303.inits.findSome? atTimeMain = some (3,.noGap,2,p306,0) :=
    firstPrefix (r := ps309) (l := [p303, p304, p305, p306, p307, p308]) (by decide +kernel)
  exact (walk_step ps0 ps303 ps306 303 324 2 p306 g101 sel rfl rfl).trans
    (congrArg (g101 :: ·) w102)
theorem w100 : segmentTrace.walkMain ps0 (300 + ·) ps300 326 = gs100 := by
  have sel : ps300.inits.findSome? atTimeMain = some (3,.noGap,2,p303,0) :=
    firstPrefix (r := ps306) (l := [p300, p301, p302, p303, p304, p305]) (by decide +kernel)
  exact (walk_step ps0 ps300 ps303 300 325 2 p303 g100 sel rfl rfl).trans
    (congrArg (g100 :: ·) w101)
theorem w99 : segmentTrace.walkMain ps0 (297 + ·) ps297 327 = gs99 := by
  have sel : ps297.inits.findSome? atTimeMain = some (3,.noGap,2,p300,0) :=
    firstPrefix (r := ps303) (l := [p297, p298, p299, p300, p301, p302]) (by decide +kernel)
  exact (walk_step ps0 ps297 ps300 297 326 2 p300 g99 sel rfl rfl).trans
    (congrArg (g99 :: ·) w100)
theorem w98 : segmentTrace.walkMain ps0 (294 + ·) ps294 328 = gs98 := by
  have sel : ps294.inits.findSome? atTimeMain = some (3,.noGap,2,p297,0) :=
    firstPrefix (r := ps300) (l := [p294, p295, p296, p297, p298, p299]) (by decide +kernel)
  exact (walk_step ps0 ps294 ps297 294 327 2 p297 g98 sel rfl rfl).trans
    (congrArg (g98 :: ·) w99)
theorem w97 : segmentTrace.walkMain ps0 (291 + ·) ps291 329 = gs97 := by
  have sel : ps291.inits.findSome? atTimeMain = some (3,.noGap,2,p294,0) :=
    firstPrefix (r := ps297) (l := [p291, p292, p293, p294, p295, p296]) (by decide +kernel)
  exact (walk_step ps0 ps291 ps294 291 328 2 p294 g97 sel rfl rfl).trans
    (congrArg (g97 :: ·) w98)
theorem w96 : segmentTrace.walkMain ps0 (288 + ·) ps288 330 = gs96 := by
  have sel : ps288.inits.findSome? atTimeMain = some (3,.noGap,2,p291,0) :=
    firstPrefix (r := ps294) (l := [p288, p289, p290, p291, p292, p293]) (by decide +kernel)
  exact (walk_step ps0 ps288 ps291 288 329 2 p291 g96 sel rfl rfl).trans
    (congrArg (g96 :: ·) w97)
theorem w95 : segmentTrace.walkMain ps0 (285 + ·) ps285 331 = gs95 := by
  have sel : ps285.inits.findSome? atTimeMain = some (3,.noGap,2,p288,0) :=
    firstPrefix (r := ps291) (l := [p285, p286, p287, p288, p289, p290]) (by decide +kernel)
  exact (walk_step ps0 ps285 ps288 285 330 2 p288 g95 sel rfl rfl).trans
    (congrArg (g95 :: ·) w96)
theorem w94 : segmentTrace.walkMain ps0 (282 + ·) ps282 332 = gs94 := by
  have sel : ps282.inits.findSome? atTimeMain = some (3,.noGap,2,p285,0) :=
    firstPrefix (r := ps288) (l := [p282, p283, p284, p285, p286, p287]) (by decide +kernel)
  exact (walk_step ps0 ps282 ps285 282 331 2 p285 g94 sel rfl rfl).trans
    (congrArg (g94 :: ·) w95)
theorem w93 : segmentTrace.walkMain ps0 (279 + ·) ps279 333 = gs93 := by
  have sel : ps279.inits.findSome? atTimeMain = some (3,.noGap,2,p282,0) :=
    firstPrefix (r := ps285) (l := [p279, p280, p281, p282, p283, p284]) (by decide +kernel)
  exact (walk_step ps0 ps279 ps282 279 332 2 p282 g93 sel rfl rfl).trans
    (congrArg (g93 :: ·) w94)
theorem w92 : segmentTrace.walkMain ps0 (276 + ·) ps276 334 = gs92 := by
  have sel : ps276.inits.findSome? atTimeMain = some (3,.noGap,2,p279,0) :=
    firstPrefix (r := ps282) (l := [p276, p277, p278, p279, p280, p281]) (by decide +kernel)
  exact (walk_step ps0 ps276 ps279 276 333 2 p279 g92 sel rfl rfl).trans
    (congrArg (g92 :: ·) w93)
theorem w91 : segmentTrace.walkMain ps0 (273 + ·) ps273 335 = gs91 := by
  have sel : ps273.inits.findSome? atTimeMain = some (3,.noGap,2,p276,0) :=
    firstPrefix (r := ps279) (l := [p273, p274, p275, p276, p277, p278]) (by decide +kernel)
  exact (walk_step ps0 ps273 ps276 273 334 2 p276 g91 sel rfl rfl).trans
    (congrArg (g91 :: ·) w92)
theorem w90 : segmentTrace.walkMain ps0 (270 + ·) ps270 336 = gs90 := by
  have sel : ps270.inits.findSome? atTimeMain = some (3,.noGap,2,p273,0) :=
    firstPrefix (r := ps276) (l := [p270, p271, p272, p273, p274, p275]) (by decide +kernel)
  exact (walk_step ps0 ps270 ps273 270 335 2 p273 g90 sel rfl rfl).trans
    (congrArg (g90 :: ·) w91)
theorem w89 : segmentTrace.walkMain ps0 (267 + ·) ps267 337 = gs89 := by
  have sel : ps267.inits.findSome? atTimeMain = some (3,.noGap,2,p270,0) :=
    firstPrefix (r := ps273) (l := [p267, p268, p269, p270, p271, p272]) (by decide +kernel)
  exact (walk_step ps0 ps267 ps270 267 336 2 p270 g89 sel rfl rfl).trans
    (congrArg (g89 :: ·) w90)
theorem w88 : segmentTrace.walkMain ps0 (264 + ·) ps264 338 = gs88 := by
  have sel : ps264.inits.findSome? atTimeMain = some (3,.noGap,2,p267,0) :=
    firstPrefix (r := ps270) (l := [p264, p265, p266, p267, p268, p269]) (by decide +kernel)
  exact (walk_step ps0 ps264 ps267 264 337 2 p267 g88 sel rfl rfl).trans
    (congrArg (g88 :: ·) w89)
theorem w87 : segmentTrace.walkMain ps0 (261 + ·) ps261 339 = gs87 := by
  have sel : ps261.inits.findSome? atTimeMain = some (3,.noGap,2,p264,0) :=
    firstPrefix (r := ps267) (l := [p261, p262, p263, p264, p265, p266]) (by decide +kernel)
  exact (walk_step ps0 ps261 ps264 261 338 2 p264 g87 sel rfl rfl).trans
    (congrArg (g87 :: ·) w88)
theorem w86 : segmentTrace.walkMain ps0 (258 + ·) ps258 340 = gs86 := by
  have sel : ps258.inits.findSome? atTimeMain = some (3,.noGap,2,p261,0) :=
    firstPrefix (r := ps264) (l := [p258, p259, p260, p261, p262, p263]) (by decide +kernel)
  exact (walk_step ps0 ps258 ps261 258 339 2 p261 g86 sel rfl rfl).trans
    (congrArg (g86 :: ·) w87)
theorem w85 : segmentTrace.walkMain ps0 (255 + ·) ps255 341 = gs85 := by
  have sel : ps255.inits.findSome? atTimeMain = some (3,.noGap,2,p258,0) :=
    firstPrefix (r := ps261) (l := [p255, p256, p257, p258, p259, p260]) (by decide +kernel)
  exact (walk_step ps0 ps255 ps258 255 340 2 p258 g85 sel rfl rfl).trans
    (congrArg (g85 :: ·) w86)
theorem w84 : segmentTrace.walkMain ps0 (252 + ·) ps252 342 = gs84 := by
  have sel : ps252.inits.findSome? atTimeMain = some (3,.noGap,2,p255,0) :=
    firstPrefix (r := ps258) (l := [p252, p253, p254, p255, p256, p257]) (by decide +kernel)
  exact (walk_step ps0 ps252 ps255 252 341 2 p255 g84 sel rfl rfl).trans
    (congrArg (g84 :: ·) w85)
theorem w83 : segmentTrace.walkMain ps0 (249 + ·) ps249 343 = gs83 := by
  have sel : ps249.inits.findSome? atTimeMain = some (3,.noGap,2,p252,0) :=
    firstPrefix (r := ps255) (l := [p249, p250, p251, p252, p253, p254]) (by decide +kernel)
  exact (walk_step ps0 ps249 ps252 249 342 2 p252 g83 sel rfl rfl).trans
    (congrArg (g83 :: ·) w84)
theorem w82 : segmentTrace.walkMain ps0 (246 + ·) ps246 344 = gs82 := by
  have sel : ps246.inits.findSome? atTimeMain = some (3,.noGap,2,p249,0) :=
    firstPrefix (r := ps252) (l := [p246, p247, p248, p249, p250, p251]) (by decide +kernel)
  exact (walk_step ps0 ps246 ps249 246 343 2 p249 g82 sel rfl rfl).trans
    (congrArg (g82 :: ·) w83)
theorem w81 : segmentTrace.walkMain ps0 (243 + ·) ps243 345 = gs81 := by
  have sel : ps243.inits.findSome? atTimeMain = some (3,.noGap,2,p246,0) :=
    firstPrefix (r := ps249) (l := [p243, p244, p245, p246, p247, p248]) (by decide +kernel)
  exact (walk_step ps0 ps243 ps246 243 344 2 p246 g81 sel rfl rfl).trans
    (congrArg (g81 :: ·) w82)
theorem w80 : segmentTrace.walkMain ps0 (240 + ·) ps240 346 = gs80 := by
  have sel : ps240.inits.findSome? atTimeMain = some (3,.noGap,2,p243,0) :=
    firstPrefix (r := ps246) (l := [p240, p241, p242, p243, p244, p245]) (by decide +kernel)
  exact (walk_step ps0 ps240 ps243 240 345 2 p243 g80 sel rfl rfl).trans
    (congrArg (g80 :: ·) w81)
theorem w79 : segmentTrace.walkMain ps0 (237 + ·) ps237 347 = gs79 := by
  have sel : ps237.inits.findSome? atTimeMain = some (3,.noGap,2,p240,0) :=
    firstPrefix (r := ps243) (l := [p237, p238, p239, p240, p241, p242]) (by decide +kernel)
  exact (walk_step ps0 ps237 ps240 237 346 2 p240 g79 sel rfl rfl).trans
    (congrArg (g79 :: ·) w80)
theorem w78 : segmentTrace.walkMain ps0 (234 + ·) ps234 348 = gs78 := by
  have sel : ps234.inits.findSome? atTimeMain = some (3,.noGap,2,p237,0) :=
    firstPrefix (r := ps240) (l := [p234, p235, p236, p237, p238, p239]) (by decide +kernel)
  exact (walk_step ps0 ps234 ps237 234 347 2 p237 g78 sel rfl rfl).trans
    (congrArg (g78 :: ·) w79)
theorem w77 : segmentTrace.walkMain ps0 (231 + ·) ps231 349 = gs77 := by
  have sel : ps231.inits.findSome? atTimeMain = some (3,.noGap,2,p234,0) :=
    firstPrefix (r := ps237) (l := [p231, p232, p233, p234, p235, p236]) (by decide +kernel)
  exact (walk_step ps0 ps231 ps234 231 348 2 p234 g77 sel rfl rfl).trans
    (congrArg (g77 :: ·) w78)
theorem w76 : segmentTrace.walkMain ps0 (228 + ·) ps228 350 = gs76 := by
  have sel : ps228.inits.findSome? atTimeMain = some (3,.noGap,2,p231,0) :=
    firstPrefix (r := ps234) (l := [p228, p229, p230, p231, p232, p233]) (by decide +kernel)
  exact (walk_step ps0 ps228 ps231 228 349 2 p231 g76 sel rfl rfl).trans
    (congrArg (g76 :: ·) w77)
theorem w75 : segmentTrace.walkMain ps0 (225 + ·) ps225 351 = gs75 := by
  have sel : ps225.inits.findSome? atTimeMain = some (3,.noGap,2,p228,0) :=
    firstPrefix (r := ps231) (l := [p225, p226, p227, p228, p229, p230]) (by decide +kernel)
  exact (walk_step ps0 ps225 ps228 225 350 2 p228 g75 sel rfl rfl).trans
    (congrArg (g75 :: ·) w76)
theorem w74 : segmentTrace.walkMain ps0 (222 + ·) ps222 352 = gs74 := by
  have sel : ps222.inits.findSome? atTimeMain = some (3,.noGap,2,p225,0) :=
    firstPrefix (r := ps228) (l := [p222, p223, p224, p225, p226, p227]) (by decide +kernel)
  exact (walk_step ps0 ps222 ps225 222 351 2 p225 g74 sel rfl rfl).trans
    (congrArg (g74 :: ·) w75)
theorem w73 : segmentTrace.walkMain ps0 (219 + ·) ps219 353 = gs73 := by
  have sel : ps219.inits.findSome? atTimeMain = some (3,.noGap,2,p222,0) :=
    firstPrefix (r := ps225) (l := [p219, p220, p221, p222, p223, p224]) (by decide +kernel)
  exact (walk_step ps0 ps219 ps222 219 352 2 p222 g73 sel rfl rfl).trans
    (congrArg (g73 :: ·) w74)
theorem w72 : segmentTrace.walkMain ps0 (216 + ·) ps216 354 = gs72 := by
  have sel : ps216.inits.findSome? atTimeMain = some (3,.noGap,2,p219,0) :=
    firstPrefix (r := ps222) (l := [p216, p217, p218, p219, p220, p221]) (by decide +kernel)
  exact (walk_step ps0 ps216 ps219 216 353 2 p219 g72 sel rfl rfl).trans
    (congrArg (g72 :: ·) w73)
theorem w71 : segmentTrace.walkMain ps0 (213 + ·) ps213 355 = gs71 := by
  have sel : ps213.inits.findSome? atTimeMain = some (3,.noGap,2,p216,0) :=
    firstPrefix (r := ps219) (l := [p213, p214, p215, p216, p217, p218]) (by decide +kernel)
  exact (walk_step ps0 ps213 ps216 213 354 2 p216 g71 sel rfl rfl).trans
    (congrArg (g71 :: ·) w72)
theorem w70 : segmentTrace.walkMain ps0 (210 + ·) ps210 356 = gs70 := by
  have sel : ps210.inits.findSome? atTimeMain = some (3,.noGap,2,p213,0) :=
    firstPrefix (r := ps216) (l := [p210, p211, p212, p213, p214, p215]) (by decide +kernel)
  exact (walk_step ps0 ps210 ps213 210 355 2 p213 g70 sel rfl rfl).trans
    (congrArg (g70 :: ·) w71)
theorem w69 : segmentTrace.walkMain ps0 (207 + ·) ps207 357 = gs69 := by
  have sel : ps207.inits.findSome? atTimeMain = some (3,.noGap,2,p210,0) :=
    firstPrefix (r := ps213) (l := [p207, p208, p209, p210, p211, p212]) (by decide +kernel)
  exact (walk_step ps0 ps207 ps210 207 356 2 p210 g69 sel rfl rfl).trans
    (congrArg (g69 :: ·) w70)
theorem w68 : segmentTrace.walkMain ps0 (204 + ·) ps204 358 = gs68 := by
  have sel : ps204.inits.findSome? atTimeMain = some (3,.noGap,2,p207,0) :=
    firstPrefix (r := ps210) (l := [p204, p205, p206, p207, p208, p209]) (by decide +kernel)
  exact (walk_step ps0 ps204 ps207 204 357 2 p207 g68 sel rfl rfl).trans
    (congrArg (g68 :: ·) w69)
theorem w67 : segmentTrace.walkMain ps0 (201 + ·) ps201 359 = gs67 := by
  have sel : ps201.inits.findSome? atTimeMain = some (3,.noGap,2,p204,0) :=
    firstPrefix (r := ps207) (l := [p201, p202, p203, p204, p205, p206]) (by decide +kernel)
  exact (walk_step ps0 ps201 ps204 201 358 2 p204 g67 sel rfl rfl).trans
    (congrArg (g67 :: ·) w68)
theorem w66 : segmentTrace.walkMain ps0 (198 + ·) ps198 360 = gs66 := by
  have sel : ps198.inits.findSome? atTimeMain = some (3,.noGap,2,p201,0) :=
    firstPrefix (r := ps204) (l := [p198, p199, p200, p201, p202, p203]) (by decide +kernel)
  exact (walk_step ps0 ps198 ps201 198 359 2 p201 g66 sel rfl rfl).trans
    (congrArg (g66 :: ·) w67)
theorem w65 : segmentTrace.walkMain ps0 (195 + ·) ps195 361 = gs65 := by
  have sel : ps195.inits.findSome? atTimeMain = some (3,.noGap,2,p198,0) :=
    firstPrefix (r := ps201) (l := [p195, p196, p197, p198, p199, p200]) (by decide +kernel)
  exact (walk_step ps0 ps195 ps198 195 360 2 p198 g65 sel rfl rfl).trans
    (congrArg (g65 :: ·) w66)
theorem w64 : segmentTrace.walkMain ps0 (192 + ·) ps192 362 = gs64 := by
  have sel : ps192.inits.findSome? atTimeMain = some (3,.noGap,2,p195,0) :=
    firstPrefix (r := ps198) (l := [p192, p193, p194, p195, p196, p197]) (by decide +kernel)
  exact (walk_step ps0 ps192 ps195 192 361 2 p195 g64 sel rfl rfl).trans
    (congrArg (g64 :: ·) w65)
theorem w63 : segmentTrace.walkMain ps0 (189 + ·) ps189 363 = gs63 := by
  have sel : ps189.inits.findSome? atTimeMain = some (3,.noGap,2,p192,0) :=
    firstPrefix (r := ps195) (l := [p189, p190, p191, p192, p193, p194]) (by decide +kernel)
  exact (walk_step ps0 ps189 ps192 189 362 2 p192 g63 sel rfl rfl).trans
    (congrArg (g63 :: ·) w64)
theorem w62 : segmentTrace.walkMain ps0 (186 + ·) ps186 364 = gs62 := by
  have sel : ps186.inits.findSome? atTimeMain = some (3,.noGap,2,p189,0) :=
    firstPrefix (r := ps192) (l := [p186, p187, p188, p189, p190, p191]) (by decide +kernel)
  exact (walk_step ps0 ps186 ps189 186 363 2 p189 g62 sel rfl rfl).trans
    (congrArg (g62 :: ·) w63)
theorem w61 : segmentTrace.walkMain ps0 (183 + ·) ps183 365 = gs61 := by
  have sel : ps183.inits.findSome? atTimeMain = some (3,.noGap,2,p186,0) :=
    firstPrefix (r := ps189) (l := [p183, p184, p185, p186, p187, p188]) (by decide +kernel)
  exact (walk_step ps0 ps183 ps186 183 364 2 p186 g61 sel rfl rfl).trans
    (congrArg (g61 :: ·) w62)
theorem w60 : segmentTrace.walkMain ps0 (180 + ·) ps180 366 = gs60 := by
  have sel : ps180.inits.findSome? atTimeMain = some (3,.noGap,2,p183,0) :=
    firstPrefix (r := ps186) (l := [p180, p181, p182, p183, p184, p185]) (by decide +kernel)
  exact (walk_step ps0 ps180 ps183 180 365 2 p183 g60 sel rfl rfl).trans
    (congrArg (g60 :: ·) w61)
theorem w59 : segmentTrace.walkMain ps0 (177 + ·) ps177 367 = gs59 := by
  have sel : ps177.inits.findSome? atTimeMain = some (3,.noGap,2,p180,0) :=
    firstPrefix (r := ps183) (l := [p177, p178, p179, p180, p181, p182]) (by decide +kernel)
  exact (walk_step ps0 ps177 ps180 177 366 2 p180 g59 sel rfl rfl).trans
    (congrArg (g59 :: ·) w60)
theorem w58 : segmentTrace.walkMain ps0 (174 + ·) ps174 368 = gs58 := by
  have sel : ps174.inits.findSome? atTimeMain = some (3,.noGap,2,p177,0) :=
    firstPrefix (r := ps180) (l := [p174, p175, p176, p177, p178, p179]) (by decide +kernel)
  exact (walk_step ps0 ps174 ps177 174 367 2 p177 g58 sel rfl rfl).trans
    (congrArg (g58 :: ·) w59)
theorem w57 : segmentTrace.walkMain ps0 (171 + ·) ps171 369 = gs57 := by
  have sel : ps171.inits.findSome? atTimeMain = some (3,.noGap,2,p174,0) :=
    firstPrefix (r := ps177) (l := [p171, p172, p173, p174, p175, p176]) (by decide +kernel)
  exact (walk_step ps0 ps171 ps174 171 368 2 p174 g57 sel rfl rfl).trans
    (congrArg (g57 :: ·) w58)
theorem w56 : segmentTrace.walkMain ps0 (168 + ·) ps168 370 = gs56 := by
  have sel : ps168.inits.findSome? atTimeMain = some (3,.noGap,2,p171,0) :=
    firstPrefix (r := ps174) (l := [p168, p169, p170, p171, p172, p173]) (by decide +kernel)
  exact (walk_step ps0 ps168 ps171 168 369 2 p171 g56 sel rfl rfl).trans
    (congrArg (g56 :: ·) w57)
theorem w55 : segmentTrace.walkMain ps0 (165 + ·) ps165 371 = gs55 := by
  have sel : ps165.inits.findSome? atTimeMain = some (3,.noGap,2,p168,0) :=
    firstPrefix (r := ps171) (l := [p165, p166, p167, p168, p169, p170]) (by decide +kernel)
  exact (walk_step ps0 ps165 ps168 165 370 2 p168 g55 sel rfl rfl).trans
    (congrArg (g55 :: ·) w56)
theorem w54 : segmentTrace.walkMain ps0 (162 + ·) ps162 372 = gs54 := by
  have sel : ps162.inits.findSome? atTimeMain = some (3,.noGap,2,p165,0) :=
    firstPrefix (r := ps168) (l := [p162, p163, p164, p165, p166, p167]) (by decide +kernel)
  exact (walk_step ps0 ps162 ps165 162 371 2 p165 g54 sel rfl rfl).trans
    (congrArg (g54 :: ·) w55)
theorem w53 : segmentTrace.walkMain ps0 (159 + ·) ps159 373 = gs53 := by
  have sel : ps159.inits.findSome? atTimeMain = some (3,.noGap,2,p162,0) :=
    firstPrefix (r := ps165) (l := [p159, p160, p161, p162, p163, p164]) (by decide +kernel)
  exact (walk_step ps0 ps159 ps162 159 372 2 p162 g53 sel rfl rfl).trans
    (congrArg (g53 :: ·) w54)
theorem w52 : segmentTrace.walkMain ps0 (156 + ·) ps156 374 = gs52 := by
  have sel : ps156.inits.findSome? atTimeMain = some (3,.noGap,2,p159,0) :=
    firstPrefix (r := ps162) (l := [p156, p157, p158, p159, p160, p161]) (by decide +kernel)
  exact (walk_step ps0 ps156 ps159 156 373 2 p159 g52 sel rfl rfl).trans
    (congrArg (g52 :: ·) w53)
theorem w51 : segmentTrace.walkMain ps0 (153 + ·) ps153 375 = gs51 := by
  have sel : ps153.inits.findSome? atTimeMain = some (3,.noGap,2,p156,0) :=
    firstPrefix (r := ps159) (l := [p153, p154, p155, p156, p157, p158]) (by decide +kernel)
  exact (walk_step ps0 ps153 ps156 153 374 2 p156 g51 sel rfl rfl).trans
    (congrArg (g51 :: ·) w52)
theorem w50 : segmentTrace.walkMain ps0 (150 + ·) ps150 376 = gs50 := by
  have sel : ps150.inits.findSome? atTimeMain = some (3,.noGap,2,p153,0) :=
    firstPrefix (r := ps156) (l := [p150, p151, p152, p153, p154, p155]) (by decide +kernel)
  exact (walk_step ps0 ps150 ps153 150 375 2 p153 g50 sel rfl rfl).trans
    (congrArg (g50 :: ·) w51)
theorem w49 : segmentTrace.walkMain ps0 (147 + ·) ps147 377 = gs49 := by
  have sel : ps147.inits.findSome? atTimeMain = some (3,.noGap,2,p150,0) :=
    firstPrefix (r := ps153) (l := [p147, p148, p149, p150, p151, p152]) (by decide +kernel)
  exact (walk_step ps0 ps147 ps150 147 376 2 p150 g49 sel rfl rfl).trans
    (congrArg (g49 :: ·) w50)
theorem w48 : segmentTrace.walkMain ps0 (144 + ·) ps144 378 = gs48 := by
  have sel : ps144.inits.findSome? atTimeMain = some (3,.noGap,2,p147,0) :=
    firstPrefix (r := ps150) (l := [p144, p145, p146, p147, p148, p149]) (by decide +kernel)
  exact (walk_step ps0 ps144 ps147 144 377 2 p147 g48 sel rfl rfl).trans
    (congrArg (g48 :: ·) w49)
theorem w47 : segmentTrace.walkMain ps0 (141 + ·) ps141 379 = gs47 := by
  have sel : ps141.inits.findSome? atTimeMain = some (3,.noGap,2,p144,0) :=
    firstPrefix (r := ps147) (l := [p141, p142, p143, p144, p145, p146]) (by decide +kernel)
  exact (walk_step ps0 ps141 ps144 141 378 2 p144 g47 sel rfl rfl).trans
    (congrArg (g47 :: ·) w48)
theorem w46 : segmentTrace.walkMain ps0 (138 + ·) ps138 380 = gs46 := by
  have sel : ps138.inits.findSome? atTimeMain = some (3,.noGap,2,p141,0) :=
    firstPrefix (r := ps144) (l := [p138, p139, p140, p141, p142, p143]) (by decide +kernel)
  exact (walk_step ps0 ps138 ps141 138 379 2 p141 g46 sel rfl rfl).trans
    (congrArg (g46 :: ·) w47)
theorem w45 : segmentTrace.walkMain ps0 (135 + ·) ps135 381 = gs45 := by
  have sel : ps135.inits.findSome? atTimeMain = some (3,.noGap,2,p138,0) :=
    firstPrefix (r := ps141) (l := [p135, p136, p137, p138, p139, p140]) (by decide +kernel)
  exact (walk_step ps0 ps135 ps138 135 380 2 p138 g45 sel rfl rfl).trans
    (congrArg (g45 :: ·) w46)
theorem w44 : segmentTrace.walkMain ps0 (132 + ·) ps132 382 = gs44 := by
  have sel : ps132.inits.findSome? atTimeMain = some (3,.noGap,2,p135,0) :=
    firstPrefix (r := ps138) (l := [p132, p133, p134, p135, p136, p137]) (by decide +kernel)
  exact (walk_step ps0 ps132 ps135 132 381 2 p135 g44 sel rfl rfl).trans
    (congrArg (g44 :: ·) w45)
theorem w43 : segmentTrace.walkMain ps0 (129 + ·) ps129 383 = gs43 := by
  have sel : ps129.inits.findSome? atTimeMain = some (3,.noGap,2,p132,0) :=
    firstPrefix (r := ps135) (l := [p129, p130, p131, p132, p133, p134]) (by decide +kernel)
  exact (walk_step ps0 ps129 ps132 129 382 2 p132 g43 sel rfl rfl).trans
    (congrArg (g43 :: ·) w44)
theorem w42 : segmentTrace.walkMain ps0 (126 + ·) ps126 384 = gs42 := by
  have sel : ps126.inits.findSome? atTimeMain = some (3,.noGap,2,p129,0) :=
    firstPrefix (r := ps132) (l := [p126, p127, p128, p129, p130, p131]) (by decide +kernel)
  exact (walk_step ps0 ps126 ps129 126 383 2 p129 g42 sel rfl rfl).trans
    (congrArg (g42 :: ·) w43)
theorem w41 : segmentTrace.walkMain ps0 (123 + ·) ps123 385 = gs41 := by
  have sel : ps123.inits.findSome? atTimeMain = some (3,.noGap,2,p126,0) :=
    firstPrefix (r := ps129) (l := [p123, p124, p125, p126, p127, p128]) (by decide +kernel)
  exact (walk_step ps0 ps123 ps126 123 384 2 p126 g41 sel rfl rfl).trans
    (congrArg (g41 :: ·) w42)
theorem w40 : segmentTrace.walkMain ps0 (120 + ·) ps120 386 = gs40 := by
  have sel : ps120.inits.findSome? atTimeMain = some (3,.noGap,2,p123,0) :=
    firstPrefix (r := ps126) (l := [p120, p121, p122, p123, p124, p125]) (by decide +kernel)
  exact (walk_step ps0 ps120 ps123 120 385 2 p123 g40 sel rfl rfl).trans
    (congrArg (g40 :: ·) w41)
theorem w39 : segmentTrace.walkMain ps0 (117 + ·) ps117 387 = gs39 := by
  have sel : ps117.inits.findSome? atTimeMain = some (3,.noGap,2,p120,0) :=
    firstPrefix (r := ps123) (l := [p117, p118, p119, p120, p121, p122]) (by decide +kernel)
  exact (walk_step ps0 ps117 ps120 117 386 2 p120 g39 sel rfl rfl).trans
    (congrArg (g39 :: ·) w40)
theorem w38 : segmentTrace.walkMain ps0 (114 + ·) ps114 388 = gs38 := by
  have sel : ps114.inits.findSome? atTimeMain = some (3,.noGap,2,p117,0) :=
    firstPrefix (r := ps120) (l := [p114, p115, p116, p117, p118, p119]) (by decide +kernel)
  exact (walk_step ps0 ps114 ps117 114 387 2 p117 g38 sel rfl rfl).trans
    (congrArg (g38 :: ·) w39)
theorem w37 : segmentTrace.walkMain ps0 (111 + ·) ps111 389 = gs37 := by
  have sel : ps111.inits.findSome? atTimeMain = some (3,.noGap,2,p114,0) :=
    firstPrefix (r := ps117) (l := [p111, p112, p113, p114, p115, p116]) (by decide +kernel)
  exact (walk_step ps0 ps111 ps114 111 388 2 p114 g37 sel rfl rfl).trans
    (congrArg (g37 :: ·) w38)
theorem w36 : segmentTrace.walkMain ps0 (108 + ·) ps108 390 = gs36 := by
  have sel : ps108.inits.findSome? atTimeMain = some (3,.noGap,2,p111,0) :=
    firstPrefix (r := ps114) (l := [p108, p109, p110, p111, p112, p113]) (by decide +kernel)
  exact (walk_step ps0 ps108 ps111 108 389 2 p111 g36 sel rfl rfl).trans
    (congrArg (g36 :: ·) w37)
theorem w35 : segmentTrace.walkMain ps0 (105 + ·) ps105 391 = gs35 := by
  have sel : ps105.inits.findSome? atTimeMain = some (3,.noGap,2,p108,0) :=
    firstPrefix (r := ps111) (l := [p105, p106, p107, p108, p109, p110]) (by decide +kernel)
  exact (walk_step ps0 ps105 ps108 105 390 2 p108 g35 sel rfl rfl).trans
    (congrArg (g35 :: ·) w36)
theorem w34 : segmentTrace.walkMain ps0 (102 + ·) ps102 392 = gs34 := by
  have sel : ps102.inits.findSome? atTimeMain = some (3,.noGap,2,p105,0) :=
    firstPrefix (r := ps108) (l := [p102, p103, p104, p105, p106, p107]) (by decide +kernel)
  exact (walk_step ps0 ps102 ps105 102 391 2 p105 g34 sel rfl rfl).trans
    (congrArg (g34 :: ·) w35)
theorem w33 : segmentTrace.walkMain ps0 (99 + ·) ps99 393 = gs33 := by
  have sel : ps99.inits.findSome? atTimeMain = some (3,.noGap,2,p102,0) :=
    firstPrefix (r := ps105) (l := [p99, p100, p101, p102, p103, p104]) (by decide +kernel)
  exact (walk_step ps0 ps99 ps102 99 392 2 p102 g33 sel rfl rfl).trans
    (congrArg (g33 :: ·) w34)
theorem w32 : segmentTrace.walkMain ps0 (96 + ·) ps96 394 = gs32 := by
  have sel : ps96.inits.findSome? atTimeMain = some (3,.noGap,2,p99,0) :=
    firstPrefix (r := ps102) (l := [p96, p97, p98, p99, p100, p101]) (by decide +kernel)
  exact (walk_step ps0 ps96 ps99 96 393 2 p99 g32 sel rfl rfl).trans
    (congrArg (g32 :: ·) w33)
theorem w31 : segmentTrace.walkMain ps0 (93 + ·) ps93 395 = gs31 := by
  have sel : ps93.inits.findSome? atTimeMain = some (3,.noGap,2,p96,0) :=
    firstPrefix (r := ps99) (l := [p93, p94, p95, p96, p97, p98]) (by decide +kernel)
  exact (walk_step ps0 ps93 ps96 93 394 2 p96 g31 sel rfl rfl).trans
    (congrArg (g31 :: ·) w32)
theorem w30 : segmentTrace.walkMain ps0 (90 + ·) ps90 396 = gs30 := by
  have sel : ps90.inits.findSome? atTimeMain = some (3,.noGap,2,p93,0) :=
    firstPrefix (r := ps96) (l := [p90, p91, p92, p93, p94, p95]) (by decide +kernel)
  exact (walk_step ps0 ps90 ps93 90 395 2 p93 g30 sel rfl rfl).trans
    (congrArg (g30 :: ·) w31)
theorem w29 : segmentTrace.walkMain ps0 (87 + ·) ps87 397 = gs29 := by
  have sel : ps87.inits.findSome? atTimeMain = some (3,.noGap,2,p90,0) :=
    firstPrefix (r := ps93) (l := [p87, p88, p89, p90, p91, p92]) (by decide +kernel)
  exact (walk_step ps0 ps87 ps90 87 396 2 p90 g29 sel rfl rfl).trans
    (congrArg (g29 :: ·) w30)
theorem w28 : segmentTrace.walkMain ps0 (84 + ·) ps84 398 = gs28 := by
  have sel : ps84.inits.findSome? atTimeMain = some (3,.noGap,2,p87,0) :=
    firstPrefix (r := ps90) (l := [p84, p85, p86, p87, p88, p89]) (by decide +kernel)
  exact (walk_step ps0 ps84 ps87 84 397 2 p87 g28 sel rfl rfl).trans
    (congrArg (g28 :: ·) w29)
theorem w27 : segmentTrace.walkMain ps0 (81 + ·) ps81 399 = gs27 := by
  have sel : ps81.inits.findSome? atTimeMain = some (3,.noGap,2,p84,0) :=
    firstPrefix (r := ps87) (l := [p81, p82, p83, p84, p85, p86]) (by decide +kernel)
  exact (walk_step ps0 ps81 ps84 81 398 2 p84 g27 sel rfl rfl).trans
    (congrArg (g27 :: ·) w28)
theorem w26 : segmentTrace.walkMain ps0 (78 + ·) ps78 400 = gs26 := by
  have sel : ps78.inits.findSome? atTimeMain = some (3,.noGap,2,p81,0) :=
    firstPrefix (r := ps84) (l := [p78, p79, p80, p81, p82, p83]) (by decide +kernel)
  exact (walk_step ps0 ps78 ps81 78 399 2 p81 g26 sel rfl rfl).trans
    (congrArg (g26 :: ·) w27)
theorem w25 : segmentTrace.walkMain ps0 (75 + ·) ps75 401 = gs25 := by
  have sel : ps75.inits.findSome? atTimeMain = some (3,.noGap,2,p78,0) :=
    firstPrefix (r := ps81) (l := [p75, p76, p77, p78, p79, p80]) (by decide +kernel)
  exact (walk_step ps0 ps75 ps78 75 400 2 p78 g25 sel rfl rfl).trans
    (congrArg (g25 :: ·) w26)
theorem w24 : segmentTrace.walkMain ps0 (72 + ·) ps72 402 = gs24 := by
  have sel : ps72.inits.findSome? atTimeMain = some (3,.noGap,2,p75,0) :=
    firstPrefix (r := ps78) (l := [p72, p73, p74, p75, p76, p77]) (by decide +kernel)
  exact (walk_step ps0 ps72 ps75 72 401 2 p75 g24 sel rfl rfl).trans
    (congrArg (g24 :: ·) w25)
theorem w23 : segmentTrace.walkMain ps0 (69 + ·) ps69 403 = gs23 := by
  have sel : ps69.inits.findSome? atTimeMain = some (3,.noGap,2,p72,0) :=
    firstPrefix (r := ps75) (l := [p69, p70, p71, p72, p73, p74]) (by decide +kernel)
  exact (walk_step ps0 ps69 ps72 69 402 2 p72 g23 sel rfl rfl).trans
    (congrArg (g23 :: ·) w24)
theorem w22 : segmentTrace.walkMain ps0 (66 + ·) ps66 404 = gs22 := by
  have sel : ps66.inits.findSome? atTimeMain = some (3,.noGap,2,p69,0) :=
    firstPrefix (r := ps72) (l := [p66, p67, p68, p69, p70, p71]) (by decide +kernel)
  exact (walk_step ps0 ps66 ps69 66 403 2 p69 g22 sel rfl rfl).trans
    (congrArg (g22 :: ·) w23)
theorem w21 : segmentTrace.walkMain ps0 (63 + ·) ps63 405 = gs21 := by
  have sel : ps63.inits.findSome? atTimeMain = some (3,.noGap,2,p66,0) :=
    firstPrefix (r := ps69) (l := [p63, p64, p65, p66, p67, p68]) (by decide +kernel)
  exact (walk_step ps0 ps63 ps66 63 404 2 p66 g21 sel rfl rfl).trans
    (congrArg (g21 :: ·) w22)
theorem w20 : segmentTrace.walkMain ps0 (60 + ·) ps60 406 = gs20 := by
  have sel : ps60.inits.findSome? atTimeMain = some (3,.noGap,2,p63,0) :=
    firstPrefix (r := ps66) (l := [p60, p61, p62, p63, p64, p65]) (by decide +kernel)
  exact (walk_step ps0 ps60 ps63 60 405 2 p63 g20 sel rfl rfl).trans
    (congrArg (g20 :: ·) w21)
theorem w19 : segmentTrace.walkMain ps0 (57 + ·) ps57 407 = gs19 := by
  have sel : ps57.inits.findSome? atTimeMain = some (3,.noGap,2,p60,0) :=
    firstPrefix (r := ps63) (l := [p57, p58, p59, p60, p61, p62]) (by decide +kernel)
  exact (walk_step ps0 ps57 ps60 57 406 2 p60 g19 sel rfl rfl).trans
    (congrArg (g19 :: ·) w20)
theorem w18 : segmentTrace.walkMain ps0 (54 + ·) ps54 408 = gs18 := by
  have sel : ps54.inits.findSome? atTimeMain = some (3,.noGap,2,p57,0) :=
    firstPrefix (r := ps60) (l := [p54, p55, p56, p57, p58, p59]) (by decide +kernel)
  exact (walk_step ps0 ps54 ps57 54 407 2 p57 g18 sel rfl rfl).trans
    (congrArg (g18 :: ·) w19)
theorem w17 : segmentTrace.walkMain ps0 (51 + ·) ps51 409 = gs17 := by
  have sel : ps51.inits.findSome? atTimeMain = some (3,.noGap,2,p54,0) :=
    firstPrefix (r := ps57) (l := [p51, p52, p53, p54, p55, p56]) (by decide +kernel)
  exact (walk_step ps0 ps51 ps54 51 408 2 p54 g17 sel rfl rfl).trans
    (congrArg (g17 :: ·) w18)
theorem w16 : segmentTrace.walkMain ps0 (48 + ·) ps48 410 = gs16 := by
  have sel : ps48.inits.findSome? atTimeMain = some (3,.noGap,2,p51,0) :=
    firstPrefix (r := ps54) (l := [p48, p49, p50, p51, p52, p53]) (by decide +kernel)
  exact (walk_step ps0 ps48 ps51 48 409 2 p51 g16 sel rfl rfl).trans
    (congrArg (g16 :: ·) w17)
theorem w15 : segmentTrace.walkMain ps0 (45 + ·) ps45 411 = gs15 := by
  have sel : ps45.inits.findSome? atTimeMain = some (3,.noGap,2,p48,0) :=
    firstPrefix (r := ps51) (l := [p45, p46, p47, p48, p49, p50]) (by decide +kernel)
  exact (walk_step ps0 ps45 ps48 45 410 2 p48 g15 sel rfl rfl).trans
    (congrArg (g15 :: ·) w16)
theorem w14 : segmentTrace.walkMain ps0 (42 + ·) ps42 412 = gs14 := by
  have sel : ps42.inits.findSome? atTimeMain = some (3,.noGap,2,p45,0) :=
    firstPrefix (r := ps48) (l := [p42, p43, p44, p45, p46, p47]) (by decide +kernel)
  exact (walk_step ps0 ps42 ps45 42 411 2 p45 g14 sel rfl rfl).trans
    (congrArg (g14 :: ·) w15)
theorem w13 : segmentTrace.walkMain ps0 (39 + ·) ps39 413 = gs13 := by
  have sel : ps39.inits.findSome? atTimeMain = some (3,.noGap,2,p42,0) :=
    firstPrefix (r := ps45) (l := [p39, p40, p41, p42, p43, p44]) (by decide +kernel)
  exact (walk_step ps0 ps39 ps42 39 412 2 p42 g13 sel rfl rfl).trans
    (congrArg (g13 :: ·) w14)
theorem w12 : segmentTrace.walkMain ps0 (36 + ·) ps36 414 = gs12 := by
  have sel : ps36.inits.findSome? atTimeMain = some (3,.noGap,2,p39,0) :=
    firstPrefix (r := ps42) (l := [p36, p37, p38, p39, p40, p41]) (by decide +kernel)
  exact (walk_step ps0 ps36 ps39 36 413 2 p39 g12 sel rfl rfl).trans
    (congrArg (g12 :: ·) w13)
theorem w11 : segmentTrace.walkMain ps0 (33 + ·) ps33 415 = gs11 := by
  have sel : ps33.inits.findSome? atTimeMain = some (3,.noGap,2,p36,0) :=
    firstPrefix (r := ps39) (l := [p33, p34, p35, p36, p37, p38]) (by decide +kernel)
  exact (walk_step ps0 ps33 ps36 33 414 2 p36 g11 sel rfl rfl).trans
    (congrArg (g11 :: ·) w12)
theorem w10 : segmentTrace.walkMain ps0 (30 + ·) ps30 416 = gs10 := by
  have sel : ps30.inits.findSome? atTimeMain = some (3,.noGap,2,p33,0) :=
    firstPrefix (r := ps36) (l := [p30, p31, p32, p33, p34, p35]) (by decide +kernel)
  exact (walk_step ps0 ps30 ps33 30 415 2 p33 g10 sel rfl rfl).trans
    (congrArg (g10 :: ·) w11)
theorem w9 : segmentTrace.walkMain ps0 (27 + ·) ps27 417 = gs9 := by
  have sel : ps27.inits.findSome? atTimeMain = some (3,.noGap,2,p30,0) :=
    firstPrefix (r := ps33) (l := [p27, p28, p29, p30, p31, p32]) (by decide +kernel)
  exact (walk_step ps0 ps27 ps30 27 416 2 p30 g9 sel rfl rfl).trans
    (congrArg (g9 :: ·) w10)
theorem w8 : segmentTrace.walkMain ps0 (24 + ·) ps24 418 = gs8 := by
  have sel : ps24.inits.findSome? atTimeMain = some (3,.noGap,2,p27,0) :=
    firstPrefix (r := ps30) (l := [p24, p25, p26, p27, p28, p29]) (by decide +kernel)
  exact (walk_step ps0 ps24 ps27 24 417 2 p27 g8 sel rfl rfl).trans
    (congrArg (g8 :: ·) w9)
theorem w7 : segmentTrace.walkMain ps0 (21 + ·) ps21 419 = gs7 := by
  have sel : ps21.inits.findSome? atTimeMain = some (3,.noGap,2,p24,0) :=
    firstPrefix (r := ps27) (l := [p21, p22, p23, p24, p25, p26]) (by decide +kernel)
  exact (walk_step ps0 ps21 ps24 21 418 2 p24 g7 sel rfl rfl).trans
    (congrArg (g7 :: ·) w8)
theorem w6 : segmentTrace.walkMain ps0 (18 + ·) ps18 420 = gs6 := by
  have sel : ps18.inits.findSome? atTimeMain = some (3,.noGap,2,p21,0) :=
    firstPrefix (r := ps24) (l := [p18, p19, p20, p21, p22, p23]) (by decide +kernel)
  exact (walk_step ps0 ps18 ps21 18 419 2 p21 g6 sel rfl rfl).trans
    (congrArg (g6 :: ·) w7)
theorem w5 : segmentTrace.walkMain ps0 (15 + ·) ps15 421 = gs5 := by
  have sel : ps15.inits.findSome? atTimeMain = some (3,.noGap,2,p18,0) :=
    firstPrefix (r := ps21) (l := [p15, p16, p17, p18, p19, p20]) (by decide +kernel)
  exact (walk_step ps0 ps15 ps18 15 420 2 p18 g5 sel rfl rfl).trans
    (congrArg (g5 :: ·) w6)
theorem w4 : segmentTrace.walkMain ps0 (12 + ·) ps12 422 = gs4 := by
  have sel : ps12.inits.findSome? atTimeMain = some (3,.noGap,2,p15,0) :=
    firstPrefix (r := ps18) (l := [p12, p13, p14, p15, p16, p17]) (by decide +kernel)
  exact (walk_step ps0 ps12 ps15 12 421 2 p15 g4 sel rfl rfl).trans
    (congrArg (g4 :: ·) w5)
theorem w3 : segmentTrace.walkMain ps0 (9 + ·) ps9 423 = gs3 := by
  have sel : ps9.inits.findSome? atTimeMain = some (3,.noGap,2,p12,0) :=
    firstPrefix (r := ps15) (l := [p9, p10, p11, p12, p13, p14]) (by decide +kernel)
  exact (walk_step ps0 ps9 ps12 9 422 2 p12 g3 sel rfl rfl).trans
    (congrArg (g3 :: ·) w4)
theorem w2 : segmentTrace.walkMain ps0 (6 + ·) ps6 424 = gs2 := by
  have sel : ps6.inits.findSome? atTimeMain = some (3,.noGap,2,p9,0) :=
    firstPrefix (r := ps12) (l := [p6, p7, p8, p9, p10, p11]) (by decide +kernel)
  exact (walk_step ps0 ps6 ps9 6 423 2 p9 g2 sel rfl rfl).trans
    (congrArg (g2 :: ·) w3)
theorem w1 : segmentTrace.walkMain ps0 (3 + ·) ps3 425 = gs1 := by
  have sel : ps3.inits.findSome? atTimeMain = some (3,.noGap,2,p6,0) :=
    firstPrefix (r := ps9) (l := [p3, p4, p5, p6, p7, p8]) (by decide +kernel)
  exact (walk_step ps0 ps3 ps6 3 424 2 p6 g1 sel rfl rfl).trans
    (congrArg (g1 :: ·) w2)
theorem w0 : segmentTrace.walkMain ps0 (0 + ·) ps0 426 = gs0 := by
  have sel : ps0.inits.findSome? atTimeMain = some (3,.noGap,2,p3,0) :=
    firstPrefix (r := ps6) (l := [p0, p1, p2, p3, p4, p5]) (by decide +kernel)
  exact (walk_step ps0 ps0 ps3 0 425 2 p3 g0 sel rfl rfl).trans
    (congrArg (g0 :: ·) w1)
theorem trace_eq : segmentTrace .main ps0 0 = gs0 := w0
end Technical.Kernel
