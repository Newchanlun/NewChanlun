from ledger import *
allT=[t for tt in T.values() for t in tt.values()]; outputs=[]; valuepairs=[]
baseTs=[t for f in basefiles for t in read(f).values()]
maps={'Cases':{'ruleSL0':'ruleSL0Cases','ruleCNDef':'ruleCNDefCases'}, 'Agreement':{'vector':'readerVector','row':'agreementRow'}, 'Extra':{'rs':'sevenReaders','line':'comboLine','six':'comboSix'},'Probe':{'tj':'trueJudge','ci':'connNine','ends':'仅供原件 #eval 显示端点，未入库'},'More':{'small':'smallDecomp'},'Next':dict(zip('path base zig row tower d'.split(),'pathOscNext23 baseOscNext23 zigOscNext23 rowOscNext23 tOscNext23 dOscNext23'.split())),'Delegate':dict(zip('r row1 tower d'.split(),'rSLSearch1Delegate rowSLSearch1Delegate1 tSLSearch1Delegate dSLSearch1Delegate'.split()))}
for f,prefix,old,new in [('Joined','joined79','prices seg base zig row0 row1 towert dec_t towerf dec_f','Prices Seg Base Zig Row0 Row1 TowerT DecT TowerF DecF'),('Seeded','seeded37','vals baseSeg base row0 row1 towert dec_t towerf dec_f','Vals BaseSeg Base Row0 Row1 TowerT DecT TowerF DecF')]:maps[f]=dict(zip(old.split(),[prefix+s for s in new.split()]))
for f in ('Seeded','Joined','Reachability'):maps.setdefault(f,{})['mkFPDecomp']='mkFPDecomp9'
for f,prefix,old,new in [('BaselineReachability','osc','path base zig rule row tower xs z led cert extracted d','Path Base Zig Rule Row Tower Xs Center Ledger Cert Extracted Decomp'),('BaselineReachableTrend','trend','path base zig rule row row2 tower xs a b f led cert extracted d','Path Base Zig Rule Row0 Row1 Tower Xs CenterA CenterB Finished Ledger Cert Extracted Decomp')]:
 maps[f]=dict(zip(old.split(),[prefix+s for s in new.split()]))|{'seg':'mkStepSeg','modified':'firstPointWithConnectorDir','withDir':'oscillationWithDir'}
common={'dualCoreHull':'原稿私有镜像几何辅助，不另立，改用 InterfaceLaws.zZone_dual','hullStep':'原稿私有折叠辅助，不另立，改用 InterfaceLaws.zZone_dual','mkSeg':'mkSegInt','segsOfPath':'segsOfPathInt','segsInt':'segsOfPathInt','segsRat':'segsOfPathRat','trueJudgeInt':'trueJudge','mkOsc4Decomp':'mkOscDecomp'}
for f,ss in S.items():
 for s in ss.values():
  if s['k'] not in ('def','abbrev','structure') or s['name'] in ('frame_t','frame_f'):continue
  g=Path(f).stem; nn=maps.get(g,{}).get(s['name'],common.get(s['name'],s['name']))
  pool=baseTs if f.startswith('Baseline') else allT
  h=[t for t in pool if t['name']==nn and (g!='BridgeFrames' or t['q'].endswith(s['q'].split('BridgeFrames.',1)[1]) and t['f'].stem=='Fm2555BridgeFramesWitnesses') and (g!='JoinedFrame' or t['f'].stem=='Fm2555JoinedFrameWitnesses')]
  if len(h)!=1 and nn.isascii():print('需判',s['q'],nn,[a['q'] for a in h])
  d=h[0]['q'] if len(h)==1 else nn
  outputs.append(f"| {f}:{s['n']} | `{s['q']}` | {d} |")
  if len(h)==1 and not s['priv'] and not h[0]['priv'] and s['k']!='structure' and nn not in ('ReaderMirrorEquiv','trueJudge') and not f.startswith('Baseline'):
   valuepairs.append((s['q'],d))
Path('辅助定义对账.md').write_text('# 辅助定义去向\n\n| 来源位置 | 来源名 | 去向 |\n|:--|:--|:--|\n'+'\n'.join(outputs)+'\n')
i=Path('scripts/pairs.lean').read_text().split('#pair Research2555.firstPointWith_main_eq')[0]
i=i.replace('if a.getId.getString! == "frame_t" || a.getId.getString! == "frame_f" then','if true then')
Path('scripts/values.lean').write_text(i+'\n'.join('#pair '+s+' '+t for s,t in valuepairs)+'\n')
