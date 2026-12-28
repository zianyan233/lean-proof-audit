module

public import Init

public section

namespace AuditKinds

private theorem hidden : True := True.intro

opaque storedValue : Nat := 3

inductive Token where
  | a
  | b

def select : Token → Nat
  | .a => 1
  | .b => 2

@[expose] def exposedSelect : Token → Nat
  | .a => 3
  | .b => 4

end AuditKinds
