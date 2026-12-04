import PEqualNP.CircuitLowerBounds.CliqueInnerProduct.Edges

namespace PEqualNP.CircuitLowerBounds.CliqueInnerProduct
open Finset EdgeBalance97
open scoped Classical

def both {t} (x y : Fin t → Bool) := (univ : Finset (Input t)).filter (fun i => Sum.elim x y i=true)

theorem signedSplit {t} {p : Finset (Input t) → Prop} (sg : signed p) :
    ∃ a b : (Fin t → Bool) → Int, ∀ x y,
      (if p (both x y) then (1:Int) else 0) = a x+b y := by
  rcases sg with yes|no|⟨i,pos⟩|⟨i,neg⟩
  · exact ⟨fun _ => 1,fun _ => 0,fun x y => by simp [yes]⟩
  · exact ⟨fun _ => 0,fun _ => 0,fun x y => by simp [no]⟩
  · cases i with
    | inl j => exact ⟨fun x => if x j then 1 else 0,fun _ => 0,fun x y => by simp [pos,both]⟩
    | inr j => exact ⟨fun _ => 0,fun y => if y j then 1 else 0,fun x y => by simp [pos,both]⟩
  · cases i with
    | inl j => exact ⟨fun x => if x j=false then 1 else 0,fun _ => 0,fun x y => by simp [neg,both]⟩
    | inr j => exact ⟨fun _ => 0,fun y => if y j=false then 1 else 0,fun x y => by simp [neg,both]⟩

theorem bankSplit {t} {B : Type} [Fintype B] (p : B → Finset (Input t) → Prop)
    (sg : ∀ e,signed (p e)) (w : B → Int) :
    ∃ a b : (Fin t → Bool) → Int, ∀ x y,
      (∑ e, w e * (if p e (both x y) then 1 else 0)) = a x+b y := by
  choose left right eq using fun e => signedSplit (sg e)
  refine ⟨fun x => ∑ e, w e*left e x,fun y => ∑ e, w e*right e y,fun x y => ?_⟩
  simp_rw [eq,mul_add,Finset.sum_add_distrib]

#print axioms bankSplit
end PEqualNP.CircuitLowerBounds.CliqueInnerProduct
