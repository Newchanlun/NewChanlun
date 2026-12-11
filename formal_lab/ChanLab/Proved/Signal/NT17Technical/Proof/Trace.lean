module
public import ChanLab.Proved.Signal.NT17Technical.Proof.Pieces
public import ChanLab.Proved.Signal.NT17Technical.Proof.Walk

/-! 由 tools/nt17/generate.py 生成。 -/
@[expose] public section
namespace ChanLab.Signal.NT17Technical.Proof
open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Alt
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem fullTrace : segmentTrace .main ps0 0 = gs0 := by
  change segmentTrace.walkMain ps0 (0 + ·) ps0 426 = gs0
  refine (walk_step ps0 ps0 ps3 0 425 2 p3 g0
    (firstPrefix (r := ps6) (l := [p0, p1, p2, p3, p4, p5]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g0 :: ·) ?_)
  refine (walk_step ps0 ps3 ps6 3 424 2 p6 g1
    (firstPrefix (r := ps9) (l := [p3, p4, p5, p6, p7, p8]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g1 :: ·) ?_)
  refine (walk_step ps0 ps6 ps9 6 423 2 p9 g2
    (firstPrefix (r := ps12) (l := [p6, p7, p8, p9, p10, p11]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g2 :: ·) ?_)
  refine (walk_step ps0 ps9 ps12 9 422 2 p12 g3
    (firstPrefix (r := ps15) (l := [p9, p10, p11, p12, p13, p14]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g3 :: ·) ?_)
  refine (walk_step ps0 ps12 ps15 12 421 2 p15 g4
    (firstPrefix (r := ps18) (l := [p12, p13, p14, p15, p16, p17]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g4 :: ·) ?_)
  refine (walk_step ps0 ps15 ps18 15 420 2 p18 g5
    (firstPrefix (r := ps21) (l := [p15, p16, p17, p18, p19, p20]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g5 :: ·) ?_)
  refine (walk_step ps0 ps18 ps21 18 419 2 p21 g6
    (firstPrefix (r := ps24) (l := [p18, p19, p20, p21, p22, p23]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g6 :: ·) ?_)
  refine (walk_step ps0 ps21 ps24 21 418 2 p24 g7
    (firstPrefix (r := ps27) (l := [p21, p22, p23, p24, p25, p26]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g7 :: ·) ?_)
  refine (walk_step ps0 ps24 ps27 24 417 2 p27 g8
    (firstPrefix (r := ps30) (l := [p24, p25, p26, p27, p28, p29]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g8 :: ·) ?_)
  refine (walk_step ps0 ps27 ps30 27 416 2 p30 g9
    (firstPrefix (r := ps33) (l := [p27, p28, p29, p30, p31, p32]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g9 :: ·) ?_)
  refine (walk_step ps0 ps30 ps33 30 415 2 p33 g10
    (firstPrefix (r := ps36) (l := [p30, p31, p32, p33, p34, p35]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g10 :: ·) ?_)
  refine (walk_step ps0 ps33 ps36 33 414 2 p36 g11
    (firstPrefix (r := ps39) (l := [p33, p34, p35, p36, p37, p38]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g11 :: ·) ?_)
  refine (walk_step ps0 ps36 ps39 36 413 2 p39 g12
    (firstPrefix (r := ps42) (l := [p36, p37, p38, p39, p40, p41]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g12 :: ·) ?_)
  refine (walk_step ps0 ps39 ps42 39 412 2 p42 g13
    (firstPrefix (r := ps45) (l := [p39, p40, p41, p42, p43, p44]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g13 :: ·) ?_)
  refine (walk_step ps0 ps42 ps45 42 411 2 p45 g14
    (firstPrefix (r := ps48) (l := [p42, p43, p44, p45, p46, p47]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g14 :: ·) ?_)
  refine (walk_step ps0 ps45 ps48 45 410 2 p48 g15
    (firstPrefix (r := ps51) (l := [p45, p46, p47, p48, p49, p50]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g15 :: ·) ?_)
  refine (walk_step ps0 ps48 ps51 48 409 2 p51 g16
    (firstPrefix (r := ps54) (l := [p48, p49, p50, p51, p52, p53]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g16 :: ·) ?_)
  refine (walk_step ps0 ps51 ps54 51 408 2 p54 g17
    (firstPrefix (r := ps57) (l := [p51, p52, p53, p54, p55, p56]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g17 :: ·) ?_)
  refine (walk_step ps0 ps54 ps57 54 407 2 p57 g18
    (firstPrefix (r := ps60) (l := [p54, p55, p56, p57, p58, p59]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g18 :: ·) ?_)
  refine (walk_step ps0 ps57 ps60 57 406 2 p60 g19
    (firstPrefix (r := ps63) (l := [p57, p58, p59, p60, p61, p62]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g19 :: ·) ?_)
  refine (walk_step ps0 ps60 ps63 60 405 2 p63 g20
    (firstPrefix (r := ps66) (l := [p60, p61, p62, p63, p64, p65]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g20 :: ·) ?_)
  refine (walk_step ps0 ps63 ps66 63 404 2 p66 g21
    (firstPrefix (r := ps69) (l := [p63, p64, p65, p66, p67, p68]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g21 :: ·) ?_)
  refine (walk_step ps0 ps66 ps69 66 403 2 p69 g22
    (firstPrefix (r := ps72) (l := [p66, p67, p68, p69, p70, p71]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g22 :: ·) ?_)
  refine (walk_step ps0 ps69 ps72 69 402 2 p72 g23
    (firstPrefix (r := ps75) (l := [p69, p70, p71, p72, p73, p74]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g23 :: ·) ?_)
  refine (walk_step ps0 ps72 ps75 72 401 2 p75 g24
    (firstPrefix (r := ps78) (l := [p72, p73, p74, p75, p76, p77]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g24 :: ·) ?_)
  refine (walk_step ps0 ps75 ps78 75 400 2 p78 g25
    (firstPrefix (r := ps81) (l := [p75, p76, p77, p78, p79, p80]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g25 :: ·) ?_)
  refine (walk_step ps0 ps78 ps81 78 399 2 p81 g26
    (firstPrefix (r := ps84) (l := [p78, p79, p80, p81, p82, p83]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g26 :: ·) ?_)
  refine (walk_step ps0 ps81 ps84 81 398 2 p84 g27
    (firstPrefix (r := ps87) (l := [p81, p82, p83, p84, p85, p86]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g27 :: ·) ?_)
  refine (walk_step ps0 ps84 ps87 84 397 2 p87 g28
    (firstPrefix (r := ps90) (l := [p84, p85, p86, p87, p88, p89]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g28 :: ·) ?_)
  refine (walk_step ps0 ps87 ps90 87 396 2 p90 g29
    (firstPrefix (r := ps93) (l := [p87, p88, p89, p90, p91, p92]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g29 :: ·) ?_)
  refine (walk_step ps0 ps90 ps93 90 395 2 p93 g30
    (firstPrefix (r := ps96) (l := [p90, p91, p92, p93, p94, p95]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g30 :: ·) ?_)
  refine (walk_step ps0 ps93 ps96 93 394 2 p96 g31
    (firstPrefix (r := ps99) (l := [p93, p94, p95, p96, p97, p98]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g31 :: ·) ?_)
  refine (walk_step ps0 ps96 ps99 96 393 2 p99 g32
    (firstPrefix (r := ps102) (l := [p96, p97, p98, p99, p100, p101]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g32 :: ·) ?_)
  refine (walk_step ps0 ps99 ps102 99 392 2 p102 g33
    (firstPrefix (r := ps105) (l := [p99, p100, p101, p102, p103, p104]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g33 :: ·) ?_)
  refine (walk_step ps0 ps102 ps105 102 391 2 p105 g34
    (firstPrefix (r := ps108) (l := [p102, p103, p104, p105, p106, p107]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g34 :: ·) ?_)
  refine (walk_step ps0 ps105 ps108 105 390 2 p108 g35
    (firstPrefix (r := ps111) (l := [p105, p106, p107, p108, p109, p110]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g35 :: ·) ?_)
  refine (walk_step ps0 ps108 ps111 108 389 2 p111 g36
    (firstPrefix (r := ps114) (l := [p108, p109, p110, p111, p112, p113]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g36 :: ·) ?_)
  refine (walk_step ps0 ps111 ps114 111 388 2 p114 g37
    (firstPrefix (r := ps117) (l := [p111, p112, p113, p114, p115, p116]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g37 :: ·) ?_)
  refine (walk_step ps0 ps114 ps117 114 387 2 p117 g38
    (firstPrefix (r := ps120) (l := [p114, p115, p116, p117, p118, p119]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g38 :: ·) ?_)
  refine (walk_step ps0 ps117 ps120 117 386 2 p120 g39
    (firstPrefix (r := ps123) (l := [p117, p118, p119, p120, p121, p122]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g39 :: ·) ?_)
  refine (walk_step ps0 ps120 ps123 120 385 2 p123 g40
    (firstPrefix (r := ps126) (l := [p120, p121, p122, p123, p124, p125]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g40 :: ·) ?_)
  refine (walk_step ps0 ps123 ps126 123 384 2 p126 g41
    (firstPrefix (r := ps129) (l := [p123, p124, p125, p126, p127, p128]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g41 :: ·) ?_)
  refine (walk_step ps0 ps126 ps129 126 383 2 p129 g42
    (firstPrefix (r := ps132) (l := [p126, p127, p128, p129, p130, p131]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g42 :: ·) ?_)
  refine (walk_step ps0 ps129 ps132 129 382 2 p132 g43
    (firstPrefix (r := ps135) (l := [p129, p130, p131, p132, p133, p134]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g43 :: ·) ?_)
  refine (walk_step ps0 ps132 ps135 132 381 2 p135 g44
    (firstPrefix (r := ps138) (l := [p132, p133, p134, p135, p136, p137]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g44 :: ·) ?_)
  refine (walk_step ps0 ps135 ps138 135 380 2 p138 g45
    (firstPrefix (r := ps141) (l := [p135, p136, p137, p138, p139, p140]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g45 :: ·) ?_)
  refine (walk_step ps0 ps138 ps141 138 379 2 p141 g46
    (firstPrefix (r := ps144) (l := [p138, p139, p140, p141, p142, p143]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g46 :: ·) ?_)
  refine (walk_step ps0 ps141 ps144 141 378 2 p144 g47
    (firstPrefix (r := ps147) (l := [p141, p142, p143, p144, p145, p146]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g47 :: ·) ?_)
  refine (walk_step ps0 ps144 ps147 144 377 2 p147 g48
    (firstPrefix (r := ps150) (l := [p144, p145, p146, p147, p148, p149]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g48 :: ·) ?_)
  refine (walk_step ps0 ps147 ps150 147 376 2 p150 g49
    (firstPrefix (r := ps153) (l := [p147, p148, p149, p150, p151, p152]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g49 :: ·) ?_)
  refine (walk_step ps0 ps150 ps153 150 375 2 p153 g50
    (firstPrefix (r := ps156) (l := [p150, p151, p152, p153, p154, p155]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g50 :: ·) ?_)
  refine (walk_step ps0 ps153 ps156 153 374 2 p156 g51
    (firstPrefix (r := ps159) (l := [p153, p154, p155, p156, p157, p158]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g51 :: ·) ?_)
  refine (walk_step ps0 ps156 ps159 156 373 2 p159 g52
    (firstPrefix (r := ps162) (l := [p156, p157, p158, p159, p160, p161]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g52 :: ·) ?_)
  refine (walk_step ps0 ps159 ps162 159 372 2 p162 g53
    (firstPrefix (r := ps165) (l := [p159, p160, p161, p162, p163, p164]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g53 :: ·) ?_)
  refine (walk_step ps0 ps162 ps165 162 371 2 p165 g54
    (firstPrefix (r := ps168) (l := [p162, p163, p164, p165, p166, p167]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g54 :: ·) ?_)
  refine (walk_step ps0 ps165 ps168 165 370 2 p168 g55
    (firstPrefix (r := ps171) (l := [p165, p166, p167, p168, p169, p170]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g55 :: ·) ?_)
  refine (walk_step ps0 ps168 ps171 168 369 2 p171 g56
    (firstPrefix (r := ps174) (l := [p168, p169, p170, p171, p172, p173]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g56 :: ·) ?_)
  refine (walk_step ps0 ps171 ps174 171 368 2 p174 g57
    (firstPrefix (r := ps177) (l := [p171, p172, p173, p174, p175, p176]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g57 :: ·) ?_)
  refine (walk_step ps0 ps174 ps177 174 367 2 p177 g58
    (firstPrefix (r := ps180) (l := [p174, p175, p176, p177, p178, p179]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g58 :: ·) ?_)
  refine (walk_step ps0 ps177 ps180 177 366 2 p180 g59
    (firstPrefix (r := ps183) (l := [p177, p178, p179, p180, p181, p182]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g59 :: ·) ?_)
  refine (walk_step ps0 ps180 ps183 180 365 2 p183 g60
    (firstPrefix (r := ps186) (l := [p180, p181, p182, p183, p184, p185]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g60 :: ·) ?_)
  refine (walk_step ps0 ps183 ps186 183 364 2 p186 g61
    (firstPrefix (r := ps189) (l := [p183, p184, p185, p186, p187, p188]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g61 :: ·) ?_)
  refine (walk_step ps0 ps186 ps189 186 363 2 p189 g62
    (firstPrefix (r := ps192) (l := [p186, p187, p188, p189, p190, p191]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g62 :: ·) ?_)
  refine (walk_step ps0 ps189 ps192 189 362 2 p192 g63
    (firstPrefix (r := ps195) (l := [p189, p190, p191, p192, p193, p194]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g63 :: ·) ?_)
  refine (walk_step ps0 ps192 ps195 192 361 2 p195 g64
    (firstPrefix (r := ps198) (l := [p192, p193, p194, p195, p196, p197]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g64 :: ·) ?_)
  refine (walk_step ps0 ps195 ps198 195 360 2 p198 g65
    (firstPrefix (r := ps201) (l := [p195, p196, p197, p198, p199, p200]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g65 :: ·) ?_)
  refine (walk_step ps0 ps198 ps201 198 359 2 p201 g66
    (firstPrefix (r := ps204) (l := [p198, p199, p200, p201, p202, p203]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g66 :: ·) ?_)
  refine (walk_step ps0 ps201 ps204 201 358 2 p204 g67
    (firstPrefix (r := ps207) (l := [p201, p202, p203, p204, p205, p206]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g67 :: ·) ?_)
  refine (walk_step ps0 ps204 ps207 204 357 2 p207 g68
    (firstPrefix (r := ps210) (l := [p204, p205, p206, p207, p208, p209]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g68 :: ·) ?_)
  refine (walk_step ps0 ps207 ps210 207 356 2 p210 g69
    (firstPrefix (r := ps213) (l := [p207, p208, p209, p210, p211, p212]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g69 :: ·) ?_)
  refine (walk_step ps0 ps210 ps213 210 355 2 p213 g70
    (firstPrefix (r := ps216) (l := [p210, p211, p212, p213, p214, p215]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g70 :: ·) ?_)
  refine (walk_step ps0 ps213 ps216 213 354 2 p216 g71
    (firstPrefix (r := ps219) (l := [p213, p214, p215, p216, p217, p218]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g71 :: ·) ?_)
  refine (walk_step ps0 ps216 ps219 216 353 2 p219 g72
    (firstPrefix (r := ps222) (l := [p216, p217, p218, p219, p220, p221]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g72 :: ·) ?_)
  refine (walk_step ps0 ps219 ps222 219 352 2 p222 g73
    (firstPrefix (r := ps225) (l := [p219, p220, p221, p222, p223, p224]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g73 :: ·) ?_)
  refine (walk_step ps0 ps222 ps225 222 351 2 p225 g74
    (firstPrefix (r := ps228) (l := [p222, p223, p224, p225, p226, p227]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g74 :: ·) ?_)
  refine (walk_step ps0 ps225 ps228 225 350 2 p228 g75
    (firstPrefix (r := ps231) (l := [p225, p226, p227, p228, p229, p230]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g75 :: ·) ?_)
  refine (walk_step ps0 ps228 ps231 228 349 2 p231 g76
    (firstPrefix (r := ps234) (l := [p228, p229, p230, p231, p232, p233]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g76 :: ·) ?_)
  refine (walk_step ps0 ps231 ps234 231 348 2 p234 g77
    (firstPrefix (r := ps237) (l := [p231, p232, p233, p234, p235, p236]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g77 :: ·) ?_)
  refine (walk_step ps0 ps234 ps237 234 347 2 p237 g78
    (firstPrefix (r := ps240) (l := [p234, p235, p236, p237, p238, p239]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g78 :: ·) ?_)
  refine (walk_step ps0 ps237 ps240 237 346 2 p240 g79
    (firstPrefix (r := ps243) (l := [p237, p238, p239, p240, p241, p242]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g79 :: ·) ?_)
  refine (walk_step ps0 ps240 ps243 240 345 2 p243 g80
    (firstPrefix (r := ps246) (l := [p240, p241, p242, p243, p244, p245]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g80 :: ·) ?_)
  refine (walk_step ps0 ps243 ps246 243 344 2 p246 g81
    (firstPrefix (r := ps249) (l := [p243, p244, p245, p246, p247, p248]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g81 :: ·) ?_)
  refine (walk_step ps0 ps246 ps249 246 343 2 p249 g82
    (firstPrefix (r := ps252) (l := [p246, p247, p248, p249, p250, p251]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g82 :: ·) ?_)
  refine (walk_step ps0 ps249 ps252 249 342 2 p252 g83
    (firstPrefix (r := ps255) (l := [p249, p250, p251, p252, p253, p254]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g83 :: ·) ?_)
  refine (walk_step ps0 ps252 ps255 252 341 2 p255 g84
    (firstPrefix (r := ps258) (l := [p252, p253, p254, p255, p256, p257]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g84 :: ·) ?_)
  refine (walk_step ps0 ps255 ps258 255 340 2 p258 g85
    (firstPrefix (r := ps261) (l := [p255, p256, p257, p258, p259, p260]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g85 :: ·) ?_)
  refine (walk_step ps0 ps258 ps261 258 339 2 p261 g86
    (firstPrefix (r := ps264) (l := [p258, p259, p260, p261, p262, p263]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g86 :: ·) ?_)
  refine (walk_step ps0 ps261 ps264 261 338 2 p264 g87
    (firstPrefix (r := ps267) (l := [p261, p262, p263, p264, p265, p266]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g87 :: ·) ?_)
  refine (walk_step ps0 ps264 ps267 264 337 2 p267 g88
    (firstPrefix (r := ps270) (l := [p264, p265, p266, p267, p268, p269]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g88 :: ·) ?_)
  refine (walk_step ps0 ps267 ps270 267 336 2 p270 g89
    (firstPrefix (r := ps273) (l := [p267, p268, p269, p270, p271, p272]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g89 :: ·) ?_)
  refine (walk_step ps0 ps270 ps273 270 335 2 p273 g90
    (firstPrefix (r := ps276) (l := [p270, p271, p272, p273, p274, p275]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g90 :: ·) ?_)
  refine (walk_step ps0 ps273 ps276 273 334 2 p276 g91
    (firstPrefix (r := ps279) (l := [p273, p274, p275, p276, p277, p278]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g91 :: ·) ?_)
  refine (walk_step ps0 ps276 ps279 276 333 2 p279 g92
    (firstPrefix (r := ps282) (l := [p276, p277, p278, p279, p280, p281]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g92 :: ·) ?_)
  refine (walk_step ps0 ps279 ps282 279 332 2 p282 g93
    (firstPrefix (r := ps285) (l := [p279, p280, p281, p282, p283, p284]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g93 :: ·) ?_)
  refine (walk_step ps0 ps282 ps285 282 331 2 p285 g94
    (firstPrefix (r := ps288) (l := [p282, p283, p284, p285, p286, p287]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g94 :: ·) ?_)
  refine (walk_step ps0 ps285 ps288 285 330 2 p288 g95
    (firstPrefix (r := ps291) (l := [p285, p286, p287, p288, p289, p290]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g95 :: ·) ?_)
  refine (walk_step ps0 ps288 ps291 288 329 2 p291 g96
    (firstPrefix (r := ps294) (l := [p288, p289, p290, p291, p292, p293]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g96 :: ·) ?_)
  refine (walk_step ps0 ps291 ps294 291 328 2 p294 g97
    (firstPrefix (r := ps297) (l := [p291, p292, p293, p294, p295, p296]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g97 :: ·) ?_)
  refine (walk_step ps0 ps294 ps297 294 327 2 p297 g98
    (firstPrefix (r := ps300) (l := [p294, p295, p296, p297, p298, p299]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g98 :: ·) ?_)
  refine (walk_step ps0 ps297 ps300 297 326 2 p300 g99
    (firstPrefix (r := ps303) (l := [p297, p298, p299, p300, p301, p302]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g99 :: ·) ?_)
  refine (walk_step ps0 ps300 ps303 300 325 2 p303 g100
    (firstPrefix (r := ps306) (l := [p300, p301, p302, p303, p304, p305]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g100 :: ·) ?_)
  refine (walk_step ps0 ps303 ps306 303 324 2 p306 g101
    (firstPrefix (r := ps309) (l := [p303, p304, p305, p306, p307, p308]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g101 :: ·) ?_)
  refine (walk_step ps0 ps306 ps309 306 323 2 p309 g102
    (firstPrefix (r := ps312) (l := [p306, p307, p308, p309, p310, p311]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g102 :: ·) ?_)
  refine (walk_step ps0 ps309 ps312 309 322 2 p312 g103
    (firstPrefix (r := ps315) (l := [p309, p310, p311, p312, p313, p314]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g103 :: ·) ?_)
  refine (walk_step ps0 ps312 ps315 312 321 2 p315 g104
    (firstPrefix (r := ps318) (l := [p312, p313, p314, p315, p316, p317]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g104 :: ·) ?_)
  refine (walk_step ps0 ps315 ps318 315 320 2 p318 g105
    (firstPrefix (r := ps321) (l := [p315, p316, p317, p318, p319, p320]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g105 :: ·) ?_)
  refine (walk_step ps0 ps318 ps321 318 319 2 p321 g106
    (firstPrefix (r := ps324) (l := [p318, p319, p320, p321, p322, p323]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g106 :: ·) ?_)
  refine (walk_step ps0 ps321 ps324 321 318 2 p324 g107
    (firstPrefix (r := ps327) (l := [p321, p322, p323, p324, p325, p326]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g107 :: ·) ?_)
  refine (walk_step ps0 ps324 ps327 324 317 2 p327 g108
    (firstPrefix (r := ps330) (l := [p324, p325, p326, p327, p328, p329]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g108 :: ·) ?_)
  refine (walk_step ps0 ps327 ps330 327 316 2 p330 g109
    (firstPrefix (r := ps333) (l := [p327, p328, p329, p330, p331, p332]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g109 :: ·) ?_)
  refine (walk_step ps0 ps330 ps333 330 315 2 p333 g110
    (firstPrefix (r := ps336) (l := [p330, p331, p332, p333, p334, p335]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g110 :: ·) ?_)
  refine (walk_step ps0 ps333 ps336 333 314 2 p336 g111
    (firstPrefix (r := ps339) (l := [p333, p334, p335, p336, p337, p338]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g111 :: ·) ?_)
  refine (walk_step ps0 ps336 ps339 336 313 2 p339 g112
    (firstPrefix (r := ps342) (l := [p336, p337, p338, p339, p340, p341]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g112 :: ·) ?_)
  refine (walk_step ps0 ps339 ps342 339 312 2 p342 g113
    (firstPrefix (r := ps345) (l := [p339, p340, p341, p342, p343, p344]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g113 :: ·) ?_)
  refine (walk_step ps0 ps342 ps345 342 311 2 p345 g114
    (firstPrefix (r := ps348) (l := [p342, p343, p344, p345, p346, p347]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g114 :: ·) ?_)
  refine (walk_step ps0 ps345 ps348 345 310 2 p348 g115
    (firstPrefix (r := ps351) (l := [p345, p346, p347, p348, p349, p350]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g115 :: ·) ?_)
  refine (walk_step ps0 ps348 ps351 348 309 2 p351 g116
    (firstPrefix (r := ps354) (l := [p348, p349, p350, p351, p352, p353]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g116 :: ·) ?_)
  refine (walk_step ps0 ps351 ps354 351 308 2 p354 g117
    (firstPrefix (r := ps357) (l := [p351, p352, p353, p354, p355, p356]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g117 :: ·) ?_)
  refine (walk_step ps0 ps354 ps357 354 307 2 p357 g118
    (firstPrefix (r := ps360) (l := [p354, p355, p356, p357, p358, p359]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g118 :: ·) ?_)
  refine (walk_step ps0 ps357 ps360 357 306 2 p360 g119
    (firstPrefix (r := ps363) (l := [p357, p358, p359, p360, p361, p362]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g119 :: ·) ?_)
  refine (walk_step ps0 ps360 ps363 360 305 2 p363 g120
    (firstPrefix (r := ps366) (l := [p360, p361, p362, p363, p364, p365]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g120 :: ·) ?_)
  refine (walk_step ps0 ps363 ps366 363 304 2 p366 g121
    (firstPrefix (r := ps369) (l := [p363, p364, p365, p366, p367, p368]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g121 :: ·) ?_)
  refine (walk_step ps0 ps366 ps369 366 303 2 p369 g122
    (firstPrefix (r := ps372) (l := [p366, p367, p368, p369, p370, p371]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g122 :: ·) ?_)
  refine (walk_step ps0 ps369 ps372 369 302 2 p372 g123
    (firstPrefix (r := ps375) (l := [p369, p370, p371, p372, p373, p374]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g123 :: ·) ?_)
  refine (walk_step ps0 ps372 ps375 372 301 2 p375 g124
    (firstPrefix (r := ps378) (l := [p372, p373, p374, p375, p376, p377]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g124 :: ·) ?_)
  refine (walk_step ps0 ps375 ps378 375 300 2 p378 g125
    (firstPrefix (r := ps381) (l := [p375, p376, p377, p378, p379, p380]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g125 :: ·) ?_)
  refine (walk_step ps0 ps378 ps381 378 299 2 p381 g126
    (firstPrefix (r := ps384) (l := [p378, p379, p380, p381, p382, p383]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g126 :: ·) ?_)
  refine (walk_step ps0 ps381 ps384 381 298 2 p384 g127
    (firstPrefix (r := ps387) (l := [p381, p382, p383, p384, p385, p386]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g127 :: ·) ?_)
  refine (walk_step ps0 ps384 ps387 384 297 2 p387 g128
    (firstPrefix (r := ps390) (l := [p384, p385, p386, p387, p388, p389]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g128 :: ·) ?_)
  refine (walk_step ps0 ps387 ps390 387 296 2 p390 g129
    (firstPrefix (r := ps393) (l := [p387, p388, p389, p390, p391, p392]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g129 :: ·) ?_)
  refine (walk_step ps0 ps390 ps393 390 295 2 p393 g130
    (firstPrefix (r := ps396) (l := [p390, p391, p392, p393, p394, p395]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g130 :: ·) ?_)
  refine (walk_step ps0 ps393 ps396 393 294 2 p396 g131
    (firstPrefix (r := ps399) (l := [p393, p394, p395, p396, p397, p398]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g131 :: ·) ?_)
  refine (walk_step ps0 ps396 ps399 396 293 2 p399 g132
    (firstPrefix (r := ps402) (l := [p396, p397, p398, p399, p400, p401]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g132 :: ·) ?_)
  refine (walk_step ps0 ps399 ps402 399 292 2 p402 g133
    (firstPrefix (r := ps405) (l := [p399, p400, p401, p402, p403, p404]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g133 :: ·) ?_)
  refine (walk_step ps0 ps402 ps405 402 291 2 p405 g134
    (firstPrefix (r := ps408) (l := [p402, p403, p404, p405, p406, p407]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g134 :: ·) ?_)
  refine (walk_step ps0 ps405 ps408 405 290 2 p408 g135
    (firstPrefix (r := ps411) (l := [p405, p406, p407, p408, p409, p410]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g135 :: ·) ?_)
  refine (walk_step ps0 ps408 ps411 408 289 2 p411 g136
    (firstPrefix (r := ps414) (l := [p408, p409, p410, p411, p412, p413]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g136 :: ·) ?_)
  refine (walk_step ps0 ps411 ps414 411 288 2 p414 g137
    (firstPrefix (r := ps417) (l := [p411, p412, p413, p414, p415, p416]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g137 :: ·) ?_)
  refine (walk_step ps0 ps414 ps417 414 287 2 p417 g138
    (firstPrefix (r := ps420) (l := [p414, p415, p416, p417, p418, p419]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g138 :: ·) ?_)
  refine (walk_step ps0 ps417 ps420 417 286 2 p420 g139
    (firstPrefix (r := ps423) (l := [p417, p418, p419, p420, p421, p422]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g139 :: ·) ?_)
  refine (walk_step ps0 ps420 ps423 420 285 2 p423 g140
    (firstPrefix (r := ps426) (l := [p420, p421, p422, p423, p424, p425]) (by decide +kernel)) rfl rfl).trans
    (congrArg (g140 :: ·) ?_)
  decide +kernel

end ChanLab.Signal.NT17Technical.Proof
