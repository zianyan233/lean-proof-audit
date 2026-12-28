/- Small original test module: compiled separately for each candidate. -/
namespace AuditFixture

private theorem secret : True := True.intro

theorem stable (n : Nat) : n = n := rfl

def inc (n : Nat) : Nat := n + 1

theorem trustBoundary : True := by sorry

theorem removable : True := True.intro

end AuditFixture
