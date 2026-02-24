Inductive Val : Type :=
| ValInt :: n -> Val (* n is the bit size *)
.

Inductive Ty : Type :=
  (* Base *)

| TyPair : Ty
| TyUnit : Ty
| TyVal  : Val -> Ty
.


Inductive Op : Ty -> Ty -> Set :=
| ArithAddIntTy : Op (TyPair (TyVal (ValInt n)) (TyVal (ValInt n))) (TyVal (ValInt n))
.


