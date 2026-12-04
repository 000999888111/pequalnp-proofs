import PEqualNP.Defs

/- The public MachineOwnCnf helpers encodeCNF_items and headI_dropI_iter
   treat a concrete reader. This proof works with any pair of readers that
   satisfies the stated equations. -/

namespace PEqualNP.Outside.L_meta_364_aux.Helper
def digitPairs : List Bool → List Bool
  | [] => []
  | d :: ds => true :: d :: digitPairs ds

def advance (drop : List Bool → List Bool) : Nat → List Bool → List Bool
 | 0, bs => bs
 | j+1, bs => advance drop j (drop bs)

theorem parserForTokens {α : Type} (digits : α → List Bool) (pol : α → Bool)
    (headI dropI : List Bool → List Bool)
    (h0 : headI [] = []) (ht : ∀ d r, headI (true::d::r) = true::d::headI r)
    (hf : ∀ d r, headI (false::d::r) = [false,d])
    (d0 : dropI [] = []) (dt : ∀ d r, dropI (true::d::r) = dropI r)
    (df : ∀ d r, dropI (false::d::r) = r) :
    let token := fun (t : Option α) => t.elim [false,false]
      (fun a => digitPairs (pol a :: digits a) ++ [false,true])
    ∀ (j : Nat) (xs : List (Option α)), headI (advance dropI j (xs.flatMap token)) =
      (xs[j]?).elim [] token := by
  dsimp only
  have scanH : ∀ (ds r : List Bool), headI (digitPairs ds ++ [false,true] ++ r) = digitPairs ds ++ [false,true] := by
    intro ds; induction ds with
    | nil => intro r; simpa [digitPairs] using hf true r
    | cons d ds ih => intro r; simpa [digitPairs, ht] using congrArg (fun s : List Bool => true :: d :: s) (ih r)
  have scanD : ∀ (ds r : List Bool), dropI (digitPairs ds ++ [false,true] ++ r) = r := by
    intro ds; induction ds with
    | nil => intro r; simpa [digitPairs] using df true r
    | cons d ds ih => intro r; simpa [digitPairs, dt] using ih r
  intro j; induction j with
  | zero =>
    intro xs; cases xs with
    | nil => exact h0
    | cons t ts =>
      cases t with
      | none => apply hf
      | some a => apply scanH
  | succ j ih =>
    intro xs; cases xs with
    | nil => simpa [advance, d0] using ih []
    | cons t ts =>
      cases t with
      | none => simpa [advance, df] using ih ts
      | some a => simpa only [advance, List.flatMap_cons, Option.elim_some, scanD, List.getElem?_cons_succ] using ih ts
theorem pairs_flatMap (ds : List Bool) :
    digitPairs ds = ds.flatMap (fun d => [true, d]) := by
  induction ds with | nil => rfl | cons b bs ih => simp [digitPairs,ih]
end PEqualNP.Outside.L_meta_364_aux.Helper

namespace PEqualNP.Outside.L_meta_364_aux
open PEqualNP.Search
def token (t : Option Literal) : List Bool := t.elim [false,false] encodeLiteral
theorem cnfTokens (φ : CNF) : encodeCNF φ = (φ.flatMap (fun c => c.map some ++ [none])).flatMap token := by
  simp [encodeCNF, List.flatMap_assoc, List.flatMap_append, List.flatMap_map, token]
  rfl
theorem advance_eq (f : List Bool → List Bool) (j : Nat) (bs : List Bool) :
    PEqualNP.Outside.L_meta_364_aux.Helper.advance f j bs = (f^[j]) bs := by
  induction j generalizing bs with
  | zero => rfl
  | succ j ih => exact ih (f bs)
theorem exact364 : ∀ (headI dropI : List Bool → List Bool), headI [] = [] → (∀ a : Bool, headI [a] = [a]) → (∀ (d : Bool) (r : List Bool), headI (true :: d :: r) = true :: d :: headI r) → (∀ (d : Bool) (r : List Bool), headI (false :: d :: r) = [false, d]) → dropI [] = [] → (∀ a : Bool, dropI [a] = []) → (∀ (d : Bool) (r : List Bool), dropI (true :: d :: r) = dropI r) → (∀ (d : Bool) (r : List Bool), dropI (false :: d :: r) = r) → ∀ (φ : PEqualNP.Search.CNF) (j : ℕ), headI (dropI^[j] (PEqualNP.Search.encodeCNF φ)) = ((φ.flatMap (fun c => c.map some ++ [none]))[j]?).elim [] (fun o => o.elim [false, false] PEqualNP.Search.encodeLiteral) := by
  intro h d h0 _ ht hf d0 _ dt df φ j
  have a := PEqualNP.Outside.L_meta_364_aux.Helper.parserForTokens (fun a : Literal => a.1.bits) (fun a : Literal => a.2)
    h d h0 ht hf d0 dt df j (φ.flatMap (fun c => c.map some ++ [none]))
  have e : (fun (t : Option Literal) => t.elim [false,false]
       (fun a => PEqualNP.Outside.L_meta_364_aux.Helper.digitPairs (a.2 :: a.1.bits) ++ [false,true])) = token := by
    funext t; cases t <;> simp [token, encodeLiteral, PEqualNP.Outside.L_meta_364_aux.Helper.pairs_flatMap]
  rw [e, ← cnfTokens, advance_eq] at a
  exact a
end PEqualNP.Outside.L_meta_364_aux

theorem PEqualNP.Outside.L_meta_364 : ∀ (headI dropI : List Bool → List Bool), headI [] = [] → (∀ a : Bool, headI [a] = [a]) → (∀ (d : Bool) (r : List Bool), headI (true :: d :: r) = true :: d :: headI r) → (∀ (d : Bool) (r : List Bool), headI (false :: d :: r) = [false, d]) → dropI [] = [] → (∀ a : Bool, dropI [a] = []) → (∀ (d : Bool) (r : List Bool), dropI (true :: d :: r) = dropI r) → (∀ (d : Bool) (r : List Bool), dropI (false :: d :: r) = r) → ∀ (φ : PEqualNP.Search.CNF) (j : ℕ), headI (dropI^[j] (PEqualNP.Search.encodeCNF φ)) = ((φ.flatMap (fun c => c.map some ++ [none]))[j]?).elim [] (fun o => o.elim [false, false] PEqualNP.Search.encodeLiteral) :=
  PEqualNP.Outside.L_meta_364_aux.exact364
