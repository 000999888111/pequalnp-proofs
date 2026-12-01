import PEqualNP.Library.NotProfileGuard
import PEqualNP.Library.NotProfileFirstDrop
import Mathlib.Algebra.BigOperators.Fin

namespace NotProfileWeightBand

open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.Helpers.EdgeUpperMono
open NotProfileComposition NotProfileGuard

def weight {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ i, (x i).toNat

def band {n : ℕ} (f : Rule n) (a w : ℕ) : Rule n := fun x =>
  if weight x < a then false else if a+w ≤ weight x then true else f x

private theorem weight_mono {n : ℕ} : Monotone (@weight n) := by
  intro x y xy
  apply Finset.sum_le_sum
  intro i _
  have := xy i
  cases hx : x i <;> cases hy : y i <;> simp_all
  exact Bool.noConfusion (Bool.le_iff_imp.mp this rfl)

private theorem band_mono {n : ℕ} {f : Rule n} (hf : Monotone f) (a w : ℕ) :
    Monotone (band f a w) := by
  intro x y xy
  have wt := weight_mono xy
  have v := hf xy
  simp only [band]
  split_ifs <;> first | exact Bool.false_le _ | exact Bool.le_true _ | exact v | omega

private theorem splitValue {n : ℕ} (f : Rule n) (a w : ℕ) (x : Fin n → Bool) :
    (band f (a+w) w x || ((!decide (a+w ≤ weight x)) && band f a w x))
      = band f a (2*w) x := by
  unfold band
  by_cases low : weight x < a
  · simp [low,show weight x < a+w by omega]
  by_cases mid : weight x < a+w
  · simp [low,mid,show ¬ a+w ≤ weight x by omega,show ¬ a+2*w ≤ weight x by omega]
  · simp [low,mid,show a+w ≤ weight x by omega,show a+w+w = a+2*w by omega]

private def existsOn {k m : ℕ} (S : Finset (Fin k)) (wire : Fin k → Fin m) : Rule m :=
  fun y => decide (∃ i ∈ S, y (wire i) = true)

private def allOn {k m : ℕ} (S : Finset (Fin k)) (wire : Fin k → Fin m) : Rule m :=
  fun y => decide (∀ i ∈ S, y (wire i) = true)

private theorem constBuild (n : ℕ) (b : Bool) : Bld n (fun _ => b) 1 := by
  intro m _
  let g : Gate := if b then ⟨.and,[]⟩ else ⟨.or,[]⟩
  refine ⟨[g],m,?_,?_,by simp,by simp,?_⟩
  · cases b <;> simp [g,Ok]
  · cases b <;> simp [g]
  · intro w hw
    subst m
    cases b <;> simp [g,PEqualNP.MetaComplexity.OneNot.on1_wiresFrom_cons,
      PEqualNP.MetaComplexity.OneNot.on1_wiresFrom_nil,GateOp.eval,getD_snoc_eq]

private theorem masks {k m : ℕ} (S : Finset (Fin k)) (wire : Fin k → Fin m) :
    Bld m (existsOn S wire) (S.card+1) ∧ Bld m (allOn S wire) (S.card+1) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty]
    constructor
    · exact bld_congr (constBuild m false) (by intro y; simp [existsOn])
    · exact bld_congr (constBuild m true) (by intro y; simp [allOn])
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    constructor
    · apply bld_mono (bld_congr (bld_or (bld_var (wire i)) ih.1) _) (by omega)
      intro y; simp [existsOn]
    · apply bld_mono (bld_congr (bld_and (bld_var (wire i)) ih.2) _) (by omega)
      intro y; simp [allOn]

private abbrev N (n : ℕ) := n+(n+1)
private def core {n : ℕ} (y : Fin (N n) → Bool) := fun i : Fin n => y (Fin.castAdd (n+1) i)
private def padWire (n : ℕ) (i : Fin (n+1)) := Fin.natAdd n i
private def refWord {n : ℕ} (S : Finset (Fin (n+1))) (i : Fin (n+1)) := decide (i ∈ S)

def maj (n : ℕ) : Rule (N n) := fun y => decide (n+1 ≤ weight y)

private def extend {n : ℕ} (S : Finset (Fin (n+1))) (h : Rule n) : Rule (N n) :=
  fun y => existsOn Sᶜ (padWire n) y || (allOn S (padWire n) y && h (core y))

private theorem extend_mono {n : ℕ} (S : Finset (Fin (n+1))) {h : Rule n} (hm : Monotone h) :
    Monotone (extend S h) := by
  intro x y xy
  apply Bool.le_iff_imp.mpr
  simp only [extend,existsOn,allOn,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rintro (⟨i,hi,v⟩ | ⟨allx,hx⟩)
  · exact .inl ⟨i,hi,Bool.le_iff_imp.mp (xy _) v⟩
  · exact .inr ⟨fun i hi => Bool.le_iff_imp.mp (xy _) (allx i hi),
      Bool.le_iff_imp.mp (hm (fun i => xy (Fin.castAdd _ i))) hx⟩

private theorem atRef {n : ℕ} (S : Finset (Fin (n+1))) (h : Rule n) (x : Fin n → Bool) :
    extend S h (Fin.append x (refWord S)) = h x := by
  have base : core (Fin.append x (refWord S)) = x := by funext i; simp [core,Fin.append_left]
  simp [extend,base,existsOn,allOn,padWire,refWord,Fin.append_right]

private theorem recover {n v : ℕ} (S : Finset (Fin (n+1))) (h : Rule n)
    (fit : Budget (extend S h) 0 v) : Budget h 0 (v+2) := by
  let p : Fin (N n) → Pin n := Fin.append (fun i => .inr i) (fun i => .inl (refWord S i))
  apply budgetOfBuilt (bld_congr (project fit p) _)
  intro x
  rw [←atRef S h x]
  apply congrArg (extend S h)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [p,Fin.append_left,Fin.append_right,pinValue]

private theorem weight_at_ref {n : ℕ} (S : Finset (Fin (n+1))) (x : Fin n → Bool) :
    weight (Fin.append x (refWord S)) = weight x + S.card := by
  unfold weight
  rw [Fin.sum_univ_add]
  simp [refWord,Fin.append_left,Fin.append_right,Bool.toNat]

private theorem aligned {n : ℕ} (S : Finset (Fin (n+1))) {y : Fin (N n) → Bool}
    (noneOn : existsOn Sᶜ (padWire n) y = false) (allYes : allOn S (padWire n) y = true) :
    y = Fin.append (core y) (refWord S) := by
  simp [existsOn] at noneOn
  simp [allOn] at allYes
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [core,Fin.append_left]
  · by_cases hj : j ∈ S
    · simpa [refWord,hj,Fin.append_right,padWire] using allYes j hj
    · simpa [refWord,hj,Fin.append_right,padWire] using noneOn j hj

/-- Turn a split at weight c into one computation with the complemented strict
majority of all public inputs. The new bits carry a fixed reference word. -/
private theorem paddedSplit {n v : ℕ} (f : Rule n) (a w : ℕ) (hcut : a+w ≤ n+1)
    (low : Budget (band f a w) 0 v) (high : Budget (band f (a+w) w) 0 v) :
    ∃ (S : Finset (Fin (n+1))) (D : Rule (N n+1)),
      Budget D 0 (2*v+2*n+12) ∧ ∀ y, D (Fin.cons (!(maj n y)) y) = extend S (band f a (2*w)) y := by
  classical
  obtain ⟨S,_,hsize⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (n+1)))) (n := n+1-(a+w)) (by simp)
  let wire (i : Fin (n+1)) := (padWire n i).succ
  let ptr (i : Fin n) := (Fin.castAdd (n+1) i).succ
  let X (t : Fin (N n + 1) → Bool) := core (Fin.tail t)
  let L : Rule (N n+1) := fun t => band f a w (X t)
  let U : Rule (N n+1) := fun t => band f (a+w) w (X t)
  have lo : Bld _ L (v+2) := project low (fun i => .inr (ptr i))
  have hi : Bld _ U (v+2) := project high (fun i => .inr (ptr i))
  let D : Rule (N n+1) := fun t => existsOn Sᶜ wire t ||
      (allOn S wire t && (U t || (t 0 && L t)))
  refine ⟨S,D,?_,?_⟩
  · apply budgetOfBuilt (bld_mono (bld_or (masks Sᶜ wire).1
        (bld_and (masks S wire).2 (bld_or hi (bld_and (bld_var 0) lo)))) _)
    have hs : S.card ≤ n+1 := by simpa using Finset.card_le_univ S
    have hc : Sᶜ.card ≤ n+1 := by simpa using Finset.card_le_univ Sᶜ
    omega
  · intro y
    have ev : D (Fin.cons (!(maj n y)) y) = (existsOn Sᶜ (padWire n) y ||
        (allOn S (padWire n) y && (band f (a+w) w (core y) ||
          (!(maj n y) && band f a w (core y))))) := by
      simp [D,U,L,X,existsOn,allOn,wire,Fin.tail_cons]
    rw [ev]
    unfold extend
    cases ho : existsOn Sᶜ (padWire n) y
    · cases ha : allOn S (padWire n) y
      · rfl
      · have atWord := congrArg weight (aligned S ho ha)
        rw [weight_at_ref,hsize] at atWord
        have cut : maj n y = decide (a+w ≤ weight (core y)) := by
          unfold maj; congr 1; apply propext; omega
        simp only [Bool.false_or,Bool.true_and,cut,splitValue]
    · rfl

def cap (n p q s d : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) s (fun _ v => q * (2*v+2*n+12+p+1) + 2) d

def Witness (n p q : ℕ) : Prop :=
  ∃ (u : ℕ) (h : Rule (N n)) (D : Rule (N n+1)), Monotone h ∧ Budget D 0 u ∧
    (∀ x, D (Fin.cons (!(maj n x)) x) = h x) ∧ Budget h 1 (u+p+1) ∧
    ¬ Budget h 0 (q*(u+p+1))

private theorem findBand {n p q s : ℕ} (f : Rule n) (hf : Monotone f) (major : Budget (maj n) 0 p)
    (leaves : ∀ j, j ≤ n → Budget (band f j 1) 0 s) (d a : ℕ) (room : a + 2^d ≤ n+1)
    (hard : ¬ Budget (band f a (2^d)) 0 (cap n p q s d)) : Witness n p q := by
  induction d generalizing a with
  | zero =>
    exact False.elim (hard (by simpa [cap] using leaves a (by simp at room; omega)))
  | succ d ih =>
    let w := 2^d
    let v := cap n p q s d
    have len : 2^(d+1) = 2*w := by rw [pow_succ']
    rw [len] at room hard
    by_cases hl : Budget (band f a w) 0 v
    · by_cases hh : Budget (band f (a+w) w) 0 v
      · obtain ⟨S,D,fit,diag⟩ := paddedSplit f a w (by omega) hl hh
        refine ⟨2*v+2*n+12,extend S (band f a (2*w)),D,extend_mono S (band_mono hf _ _),
          fit,diag,NotProfileFirstDrop.attachInverter major fit diag,?_⟩
        intro cheap
        exact hard (recover S _ cheap)
      · exact ih (a+w) (by omega) hh
    · exact ih a (by omega) hl

theorem majorityDrop (n d p q s : ℕ) (f : Rule n) (width : 2^d = n+1) (hf : Monotone f)
    (major : Budget (maj n) 0 p) (leaves : ∀ j, j ≤ n → Budget (band f j 1) 0 s)
    (hard : ¬ Budget f 0 (cap n p q s d)) : Witness n p q := by
  apply findBand f hf major leaves d 0 (by omega)
  have full : band f 0 (2^d) = f := by
    funext x
    have bound : weight x ≤ n := by
      calc
        weight x ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (fun i _ => by cases x i <;> decide)
        _ = n := by simp
    simp [band,width,show ¬ n+1 ≤ weight x by omega]
  simpa only [full] using hard

end NotProfileWeightBand
