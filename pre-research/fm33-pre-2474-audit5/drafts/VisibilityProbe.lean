module
public import Chan.Defs.Base.Segment
@[expose] public section
namespace AuditVisibility
private def privateHelperAudit2474 (i : Nat) := i + 1
def visible (i : Nat) := privateHelperAudit2474 i
end AuditVisibility
