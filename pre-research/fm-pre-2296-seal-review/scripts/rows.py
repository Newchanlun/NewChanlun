from pathlib import Path
from collections import Counter,defaultdict
import json,re
w=Path.cwd();f=w/'checkout/formal_math'
rows=json.loads(Path('logs/差集.json').read_text())
data={}
def add(group,mod,line,base,desc,note='',pending=''):
 data[base]=(group,mod,line,desc,note,pending)
def D(group,mod,ns,values):
 for line,name,desc,*args in values:add(group,mod,line,ns+'.'+name,desc,*args)
D('甲','Chan/Defs/Level/Canonical','Chan.Defs.Level',[(33,'IsLocalCanonical','非顶层仍需唯一占优与尾部穷尽；塔顶由所有起点缩到 0。','甲1','11')])
D('甲','Chan/Defs/Limits/Liveness','Chan.Defs.Limits',[(52,'CanonicalUniqueSpec','从任给筛选谓词改为固定局部规范，存在塔且任意二塔切点相同。','甲1','11')])
D('乙','Chan/Defs/Alt/Basic','Chan.Defs.Alt',[(44,'Seg','三字段改为七字段，起笔、包络、来源外另存首尾价及两证书。','','3下沉'),(48,'Seg.entry','存入入口价，只保证包络内；不是从范围唯一恢复。','乙1','3下沉'),(49,'Seg.exit','存入出口价，只保证包络内；不是从范围唯一恢复。','乙1','3下沉'),(50,'Seg.entryInside','入口价闭区间界的投影。'),(51,'Seg.exitInside','出口价闭区间界的投影。'),(55,'Seg.priceDir?','严格价序派生上、下；相等无方向，不回退取起笔。','','1、2候选'),(71,'Seg.mapEmb','原来映射包络，现在同时映射实价并保持界证。'),(61,'dualSeg','反转方向与价序；两价各自对偶化，不互换时间顺序。'),(52,'instDecidableEqSeg','派生段判等由三项数据扩至五项数据，界证明无关。'),(99,'Seg.ofBounds','过渡助手曾丢弃两价；最终原样存两价与界证。','','3下沉')])
D('乙','Chan/Defs/Signal/Phase','Chan.Defs.Signal',[(22,'DirectedEndpoints','由原方向的两端允许值改为段价的绑定证书；构造器五字段变六字段。'),(27,'DirectedEndpoints.bound','入口与出口必须逐个等于同一段的两价，不能另选。'),(28,'DirectedEndpoints.directed','由起笔二分改为净价三分；在 bound 后总可导出，不是独立市场信号。','乙1'),(155,'DirectedEndpoints.fromSeg','曾按方向取包络两端，最终直接投影段内价并派生三分支顺序。')])
D('乙','Chan/Defs/Base/Segment','Chan.Defs.Base',[(228,'segment_ends_inside','从首笔、末笔及全笔凸包证明两端位于闭包络。'),(268,'Segment.toSeg','补存首笔起与末笔止分型极值，不再只给凸包。','','3下沉'),(464,'alternateRanges_ends_inside','以方向代填两端的闭区间包含证明。'),(472,'alternateRanges','递归按方向代填包络两端，非历史开收。','','3下沉'),(495,'parseSegments','旧版仅传包络与跨度，现保留真实端价；采样引文混入读者问句。','阻1','3下沉'),(500,'parseSegments.go','递归保留四项价格、范围、来源投影，按指定首向整成交替，不保任意列表的原方向。','乙2','3下沉')])
D('乙','Chan/Defs/Level/Rule','Chan.Defs.Level',[(43,'coarsen_ends_inside','证明块首入口与块末出口均落在全块凸包。'),(81,'BlockRule.coarsen','原来仅合并范围、来源；新段继承首入口及末出口，方向仍取首子段起笔。','乙1','3下沉')])
D('乙','Chan/Defs/Dynamics/Divergence','Chan.Defs.Dynamics',[(143,'DivGeometry.leaveAt','局部离开门由起笔改为净方向，仍须末价严格越沿和相交。','乙3','6间接、10邻接'),(156,'DivGeometry.consolWindowPair','入枢同向、再离回拉反向两门改读净价，调用的新 leaveAt 也改变再离窗。','乙3','6')])
D('丙','Chan/Defs/Base/Segment','Chan.Defs.Base',[(150,'observeBreakMain','双栈扫描；无缺口先判撤回，有缺口先判双转折。累计 Bool 是内部状态。','丙1'),(181,'segmentBreak','主配置改进新双栈；其他配置不变，三笔方向、共交、越旧极值仍须成立。'),(306,'splicePen?','保留首起分型和末止分型，异类且下标间距至少三才拼接。'),(316,'markFirstAbsorb','按实际反向笔更新首笔并入位置；越远端或并列回查触发止步。'),(331,'editConfirmOnce','仅单向闭包含、拼接成功才一次净删两笔；不循环，不成功返回原表。'),(350,'atTimeMain','在给定观察前缀内按长度选首个可确认项，附确认方式及工作表编辑信息。'),(388,'nextSegment','主配置改最早可确认前缀优先，再取短候选；无确认则取最长合法开放段。'),(414,'segmentTrace','主配置递推编辑后的工作表并映回原笔表，非主继续走旧路径。','丙1'),(435,'segmentTrace.walkMain','按燃料递减、保留坐标映射；投回原切片不能成段的行不发出。')])
D('丁','Chan/Defs/Level/CleanSplit','Chan.Defs.Level',[(21,'cleanNineAt','nineAt 加三组三段的闭区间成核。'),(28,'isCleanNineUpgradeAt','从当前块首搜首核；无核为假。'),(36,'CleanSplitState','四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。'),(41,'instDecidableEqCleanSplitState','四态及携带下标的派生判等。'),(54,'stepCleanSplitState','验相邻步和各态预定端点；fresh 的不足九段分支只在已脱核时前进。'),(72,'walkCleanSplitState','以当前状态遍历相邻块首，少于两个不走一步。'),(78,'evalCleanSplitState','从 fresh 出发，逆序历史翻正后与当前块首拼接重建。'),(89,'cleanSplitClass','由状态及三核产生 1、0 或无类。fresh 非洁净才进入默认分类。','','12'),(114,'cleanSplitScore','最早升级候选排 2，稍后升级排 1，普通排 0，非法无分。','','12'),(122,'cleanSplitConfirmed','首选升级立即确认，fresh 的合格封顶在无更早升级时另行确认。','','12'),(158,'cleanSplitRule','各层共用同一判定，洁净九段三分是并列实例；非另一个失败放行档。','丁1','4应用、12')])
D('戊','Chan/Defs/Level/SameLevelSearchLead','Chan.Defs.Level',[(21,'sameLevelSearchLeadRule','目标层搜首核，前导并入块；下层委托、上层停止。','戊1','4')])
D('己','Chan/Hypotheses/Dynamics','Chan.Hypotheses',[(100,'DivReturnsToCenterHyp','新经验命题删除四个动力前件，仅在所给回调、最近枢配准为真时要求将来越沿。','己1','5、6仅判据实例')])
D('庚','Chan/Audit/Literal/MainlinePen','Chan.Audit.Literal',[(24,'b7_penDecompUniqueLiteral','无包含 Int 输入、任一笔规则、任意两条合法分解至多一个；未断言存在。','庚1'),(40,'b7_penOnlineStateAlwaysSomeLiteral','任一规则、破平策略，非空无包含输入的在线状态须有值；字面否证靶。','庚1')])
def cls(r):
 k=r['key']
 if k.startswith('_private.'):k=k.split('.0.',1)[1]
 b=max((b for b in data if k==b or k.startswith(b+'.')),key=len);g,m,l,d,n,p=data[b];suffix=k[len(b):].lstrip('.')
 path=f/(m+'.lean');lines=path.read_text().splitlines()
 name=b.split('Chan.Defs.')[-1].split('.') if b.startswith('Chan.Defs.') else b.split('.')
 short='.'.join(name[1:]) if b.startswith('Chan.Defs.') else name[-1]
 if b.endswith('instDecidableEqSeg'):l=next(i for i,t in enumerate(lines,1) if i>=44 and 'deriving DecidableEq' in t)
 elif b.endswith('instDecidableEqCleanSplitState'):l=next(i for i,t in enumerate(lines,1) if 'deriving DecidableEq' in t)
 elif b.endswith('parseSegments.go'):l=next(i for i,t in enumerate(lines,1) if re.match(r'^  go \(d : Dir',t))
 elif b.endswith('segmentTrace.walkMain'):l=next(i for i,t in enumerate(lines,1) if re.match(r'^  walkMain \(',t))
 elif b.startswith('Chan.Defs.Alt.Seg.') and short.split('.')[-1] in ['entry','exit','entryInside','exitInside'] or b in ['Chan.Defs.Signal.DirectedEndpoints.directed','Chan.Defs.Signal.DirectedEndpoints.bound']:l=next(i for i,t in enumerate(lines,1) if re.match(r'^  '+b.split('.')[-1]+r' :',t))
 else:
  l=next(i for i,t in enumerate(lines,1) if re.match(r'^(?:structure|def|inductive|theorem) '+re.escape(short)+r'(?=\s|$)',t))
 if suffix:
  if suffix.startswith('_proof_') or '._proof_' in suffix or suffix.startswith('_simp_'):a='派生的局部证明，确切前件和结论见该键内核类型。'
  elif 'match_' in suffix or 'sparseCasesOn' in suffix:a='生成的分支消去器，随匹配对象和分支改变。'
  elif 'inj' in suffix:a='构造器同一性的字段分解。'
  elif 'noConfusion' in suffix:a='构造器不混同及同构造器字段判等。'
  elif 'sizeOf' in suffix:a='结构大小或构造项大小公式。'
  elif suffix in ['fresh','invalid','last','mid']:a='状态构造子 '+suffix+'。'
  elif suffix.startswith('mk'):a='构造器或扁平构造、构造器合同引理；采用本行所属载体的新字段。'
  elif suffix.startswith('rec') or 'elim' in suffix.lower() or suffix=='casesOn':a='对本载体按构造子或字段消去。'
  elif 'ctorIdx' in suffix:a='构造器序号计算。'
  elif suffix in ['_f','_unsafe_rec','_sunfold']:a='编译器递归或展开实现；不单独充当业务公理。'
  elif suffix=='eq_1':a='新函数体对应的展开等式。'
  else:a='由所属定义派生，见该键内核类型。'
  d=a+' 所属语义：'+d.split('；采样引文')[0]
  specific={
   'Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_1':'旧为三字段段的自等；新为段价在界证明的自等。',
   'Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_3':'旧用来源跨度不同推出段不等，新用出口价不同推出段不等。',
   'Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_4':'旧用包络不同推出段不等，新用入口价不同推出段不等。',
   'Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_5':'旧用起笔方向不同推出段不等，新用来源跨度不同推出段不等。',
   'Chan.Defs.Base.nextSegment.match_1':'旧消去可选终止原因，新消去可选的最早确认候选，包含长度、原因和工作表编辑数据。',
   'Chan.Defs.Base.nextSegment.match_3':'旧消去笔列表，新消去可选终止原因；不是同编号指同一输入。',
   'Chan.Defs.Signal.DirectedEndpoints.match_1':'旧按起笔方向二分；新对可选净价方向分无、上、下三支。',
   'Chan.Defs.Base.alternateRanges._proof_6':'旧新均由尾交替及尾首向推得全表交替；新表头另带按方向代填的首末价与两份界证明。'}
  if k in specific:d=specific[k]
  n=''
 # portable risk notes on main objects rather than repeating notes on generated proof terms
 return dict(**r,g=g,module=m,line=l,parent=b,role=d,notes=n,pending=p,result='不适合原样封闸' if n=='阻1' else '带备注可以' if n else '适合')
rr=[cls(r) for r in rows if r['new']]
Path('logs/逐键判定.json').write_text(json.dumps(rr,ensure_ascii=False,indent=1)+'\n')
print(Counter(r['result'] for r in rr))
for g in '甲乙丙丁戊己庚':print(g, Counter((r['status'],r['result']) for r in rr if r['g']==g))
