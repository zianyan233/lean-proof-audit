/- Small original test module: compiled separately for each candidate. -/
namespace AuditFixture

private theorem secret : True := True.intro

theorem stable (n : Nat) : n = n := rfl

def inc (n : Nat) : Nat := n + 1

axiom bad : False

theorem trustBoundary : True := False.elim bad

theorem removable : True := True.intro

end AuditFixture
