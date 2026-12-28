/- Small original test module: compiled separately for each candidate. -/
namespace AuditFixture

theorem stable (n : Nat) : n = n := rfl

def inc (n : Nat) : Nat := n + 1

theorem trustBoundary : True := True.intro

theorem removable : True := True.intro

end AuditFixture
