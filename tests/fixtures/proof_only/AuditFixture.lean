/- Small original test module: compiled separately for each candidate. -/
namespace AuditFixture

private theorem secret : True := True.intro

theorem stable (n : Nat) : n = n := Eq.trans (Eq.refl n) (Eq.refl n)

def inc (n : Nat) : Nat := n + 1

theorem trustBoundary : True := secret

theorem removable : True := True.intro

end AuditFixture
