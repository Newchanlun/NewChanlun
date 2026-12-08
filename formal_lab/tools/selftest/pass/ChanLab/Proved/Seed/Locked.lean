module

public import Chan.Defs.Alt.Zigzag

namespace ChanLab.Selftest

public section

/- 注释中的 #eval 和 set_option linter 不算命令。 -/
theorem Locked (s : Chan.Defs.Alt.Seg Nat) : s.entry = s.entry := rfl

end

end ChanLab.Selftest
