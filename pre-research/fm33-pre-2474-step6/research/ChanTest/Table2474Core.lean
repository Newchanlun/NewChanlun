import ChanTest.Table2474Input

namespace FM33.Table2474.Core

open Chan.Defs.Base FM33.Table2474

-- 078:52：没有形成第二特征序列分型又直接新高，只能算一段
theorem cell_78_52_c1  : runC1  q78_52 0 = [(0, 9, none)] := by decide +kernel
theorem cell_78_52_c2  : runC2  q78_52 0 = [(0, 9, none)] := by decide +kernel
theorem cell_78_52_c3  : runC3  q78_52 0 = [(0, 9, none)] := by decide +kernel
theorem cell_78_52_c4  : runC4  q78_52 0 = [(0, 9, none)] := by decide +kernel
theorem cell_78_52_c5  : runC5  q78_52 0 = [(0, 9, none)] := by decide +kernel
theorem cell_78_52_c6  : runC6  q78_52 0 = [(0, 9, none)] := by decide +kernel
theorem cell_78_52_c7  : runC7  q78_52 0 = [(0, 9, none)] := by decide +kernel
theorem cell_78_52_c8  : runC8  q78_52 0 = [(0, 9, none)] := by decide +kernel
theorem cell_78_52_c8b : runC8b q78_52 0 = [(0, 9, none)] := by decide +kernel

-- 067:28 第一种情况标准形（向上段顶分型无缺口）
theorem cell_67_28_up_c1  : runC1  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_up_c2  : runC2  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_up_c3  : runC3  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_up_c4  : runC4  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_up_c5  : runC5  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_up_c6  : runC6  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_up_c7  : runC7  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_up_c8  : runC8  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_up_c8b : runC8b q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel

-- 067:28 第一种情况标准形（向下段底分型无缺口）
theorem cell_67_28_down_c1  : runC1  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_down_c2  : runC2  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_down_c3  : runC3  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_down_c4  : runC4  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_down_c5  : runC5  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_down_c6  : runC6  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_down_c7  : runC7  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_down_c8  : runC8  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem cell_67_28_down_c8b : runC8b q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel

end FM33.Table2474.Core
