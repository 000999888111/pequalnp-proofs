import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_708

namespace Cube708
abbrev Word := Fin 3 → Bool
def dist (p q : Word) : ℕ := ((Finset.univ : Finset (Fin 3)).filter (fun i => p i ≠ q i)).card
def ones (p : Word) : ℕ := ((Finset.univ : Finset (Fin 3)).filter (fun i => p i = true)).card
def Good {n : ℕ} (E : Fin n → Fin n → Bool) (f : Fin n → Bool) : Prop :=
  ∀ v, 4*((Finset.univ : Finset (Fin n)).filter (fun j => E v j ≠ decide (f v ≠ f j))).card ≤ n
noncomputable def words {n : ℕ} (E : Fin n → Fin n → Bool) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (Good E)
def Model {n : ℕ} (E : Fin n → Fin n → Bool) (w : Fin n → Word) : Prop :=
  (∀ p : Word, 4*((Finset.univ : Finset (Fin n)).filter (fun v => w v = p ∨ ∀ i, w v i ≠ p i)).card = n) ∧
  ∀ u v, E u v = decide (2 ≤ dist (w u) (w v))
def Col {n : ℕ} (E : Fin n → Fin n → Bool) : Prop :=
  ∃ c : Fin n → Fin 3, ∀ u v, E u v = true → c u ≠ c v
end Cube708

namespace Cube708
namespace Forward
variable {n : ℕ}
def bit (b : Bool) : ℕ := if b then 1 else 0
def count (p : Fin n → Bool) : ℕ := ∑ j, bit (p j)
def cut (f : Fin n → Bool) (v j : Fin n) : Bool := xor (f v) (f j)
def err (E : Fin n → Fin n → Bool) (f : Fin n → Bool) (v j : Fin n) : Bool := xor (E v j) (cut f v j)
def Apart (f g : Fin n → Bool) : Prop := (∃ u, f u = g u) ∧ ∃ v, f v ≠ g v
theorem count_card (p : Fin n → Bool) : count p = (Finset.univ.filter (fun j => p j = true)).card := by
  classical
  simp [count,bit]
theorem complement (p : Fin n → Bool) : count p + count (fun j => !(p j)) = n := by
  unfold count
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑ _j : Fin n, 1 := by apply Finset.sum_congr rfl; intro j _; dsimp only; cases p j <;> rfl
    _ = _ := by simp
theorem good_bound {E : Fin n → Fin n → Bool} {f : Fin n → Bool} (h : Good E f) (v : Fin n) :
    4 * count (err E f v) ≤ n := by
  rw [count_card]
  convert h v using 3
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  unfold err cut
  cases E v j <;> cases f v <;> cases f j <;> decide
theorem pair_identity (E : Fin n → Fin n → Bool) (f g : Fin n → Bool) (v : Fin n) :
    count (err E f v) + count (err E g v) =
    count (fun j => xor (cut f v j) (cut g v j)) +
    2 * count (fun j => (err E f v j) && (err E g v j)) := by
  unfold count
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  unfold err
  cases E v j <;> cases cut f v j <;> cases cut g v j <;> rfl
theorem switch_bit (a b c d : Bool) : xor (xor a c) (xor b d) =
    if a = b then xor c d else !(xor c d) := by cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem pair (E : Fin n → Fin n → Bool) {f g : Fin n → Bool} (hf : Good E f) (hg : Good E g)
    (sep : Apart f g) :
    2 * count (fun j => xor (f j) (g j)) = n ∧
    ∀ v j, ¬(err E f v j = true ∧ err E g v j = true) := by
  let p := fun j => xor (f j) (g j)
  have pos (v : Fin n) (h : f v = g v) :
      count (fun j => xor (cut f v j) (cut g v j)) = count p := by
    apply congrArg count
    funext j
    unfold cut
    rw [switch_bit,if_pos h]
  have neg (v : Fin n) (h : f v ≠ g v) :
      count (fun j => xor (cut f v j) (cut g v j)) = count (fun j => !(p j)) := by
    apply congrArg count
    funext j
    unfold cut
    rw [switch_bit,if_neg h]
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := sep
  have bfu := good_bound hf u
  have bgu := good_bound hg u
  have bfv := good_bound hf v
  have bgv := good_bound hg v
  have iu := pair_identity E f g u
  have iv := pair_identity E f g v
  rw [pos u hu] at iu
  rw [neg v hv] at iv
  have cp := complement p
  have half : 2 * count p = n := by omega
  refine ⟨half,?_⟩
  intro z j both
  have bf := good_bound hf z
  have bg := good_bound hg z
  have id := pair_identity E f g z
  have rz : 2 * count (fun j => xor (cut f z j) (cut g z j)) = n := by
    by_cases hz : f z = g z
    · rw [pos z hz];exact half
    · rw [neg z hz];omega
  have zero : count (fun k => err E f z k && err E g z k) = 0 := by omega
  have le : bit (err E f z j && err E g z j) ≤ count (fun k => err E f z k && err E g z k) :=
    Finset.single_le_sum (f := fun k => bit (err E f z k && err E g z k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [zero,both.1,both.2] at le
  contradiction
end Forward
end Cube708

namespace Cube708.Forward
variable {n : ℕ}
theorem apart_of_outside {f g : Fin n → Bool} (hne : g ≠ f)
    (hopp : g ≠ fun j => !(f j)) : Apart f g := by
  classical
  constructor
  · by_contra! no
    apply hopp
    funext j
    have h := no j
    cases hf : f j <;> cases hg : g j <;> simp_all
  · by_contra! no
    exact hne (funext fun j => (no j).symm)

theorem pick_three {E : Fin n → Fin n → Bool} (six : 6 ≤ (words E).card) :
    ∃ f g h, Good E f ∧ Good E g ∧ Good E h ∧ Apart f g ∧ Apart f h ∧ Apart g h := by
  classical
  have good {x} (hx : x∈words E) : Good E x := (Finset.mem_filter.mp hx).2
  have ne : (words E).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨f,hf⟩ := ne
  let A : Finset (Fin n → Bool) := {f, fun j => !(f j)}
  have boundA : A.card ≤ 2 := Finset.card_le_two
  obtain ⟨g,hg,nga⟩ := Finset.exists_mem_notMem_of_card_lt_card (show A.card < (words E).card by omega)
  have apartA (x) (nx : x∉A) : Apart f x := by
    simp only [A,Finset.mem_insert,Finset.mem_singleton,not_or] at nx
    exact apart_of_outside nx.1 nx.2
  let B : Finset (Fin n → Bool) := {g,fun j => !(g j)}
  have boundB : B.card ≤ 2 := Finset.card_le_two
  have size := Finset.card_union_le A B
  obtain ⟨h,hh,nh⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (A ∪ B).card < (words E).card by omega)
  have ha : h∉A := fun mem => nh (Finset.mem_union_left B mem)
  have hb : h∉B := fun mem => nh (Finset.mem_union_right A mem)
  simp only [B,Finset.mem_insert,Finset.mem_singleton,not_or] at hb
  exact ⟨f,g,h,good hf,good hg,good hh,apartA g nga,apartA h ha,apart_of_outside hb.1 hb.2⟩
end Cube708.Forward

namespace Cube708.Forward

variable {n : Nat}

def antipodalMatch (p q : Word) : Bool := decide (q = p ∨ ∀ i, q i ≠ p i)

def relativeDisagreement (p q : Word) (i j : Fin 3) : Bool :=
  xor (xor (p i) (q i)) (xor (p j) (q j))

theorem tripleIdentity : ∀ p q : Word,
    2 * bit (antipodalMatch p q) + bit (relativeDisagreement p q 0 1) +
      bit (relativeDisagreement p q 0 2) + bit (relativeDisagreement p q 1 2) = 2 := by decide

theorem relativeHalf (p : Word) (w : Fin n → Word) (i j : Fin 3)
    (half : 2 * count (fun v => xor (w v i) (w v j)) = n) :
    2 * count (fun v => relativeDisagreement p (w v) i j) = n := by
  simp only [relativeDisagreement, switch_bit]
  by_cases eq : p i = p j
  · simpa only [ite_eq_left eq] using half
  · simp only [ite_eq_right eq]
    have comp := complement (fun v => xor (w v i) (w v j))
    omega

theorem tripleBalance (p : Word) (w : Fin n → Word)
    (a : 2 * count (fun v => relativeDisagreement p (w v) 0 1) = n)
    (b : 2 * count (fun v => relativeDisagreement p (w v) 0 2) = n)
    (c : 2 * count (fun v => relativeDisagreement p (w v) 1 2) = n) :
    4 * ((Finset.univ : Finset (Fin n)).filter (fun v => w v = p ∨ ∀ i, w v i ≠ p i)).card = n := by
  have sumid : 2 * count (fun v => antipodalMatch p (w v)) +
        count (fun v => relativeDisagreement p (w v) 0 1) +
        count (fun v => relativeDisagreement p (w v) 0 2) +
        count (fun v => relativeDisagreement p (w v) 1 2) = 2 * n := by
    unfold count
    rw [Finset.mul_sum, ←Finset.sum_add_distrib, ←Finset.sum_add_distrib, ←Finset.sum_add_distrib]
    simp only [tripleIdentity, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  rw [count_card] at sumid
  simp only [antipodalMatch, decide_eq_true_eq] at sumid
  omega

theorem majority : ∀ (e : Bool) (p q : Word),
    let bad := fun i => xor e (xor (p i) (q i)) = true
    ¬ (bad 0 ∧ bad 1) → ¬ (bad 0 ∧ bad 2) → ¬ (bad 1 ∧ bad 2) →
      e = decide (2 ≤ dist p q) := by decide

theorem three {E : Fin n → Fin n → Bool} {f g h : Fin n → Bool}
    (hf : Good E f) (hg : Good E g) (hh : Good E h)
    (fg : Apart f g) (fh : Apart f h) (gh : Apart g h) : ∃ w, Model E w := by
  let w : Fin n → Word := fun v => ![f v, g v, h v]
  obtain ⟨h01,d01⟩ := pair E hf hg fg
  obtain ⟨h02,d02⟩ := pair E hf hh fh
  obtain ⟨h12,d12⟩ := pair E hg hh gh
  refine ⟨w, ?_, ?_⟩
  · intro p
    exact tripleBalance p w (relativeHalf p w 0 1 h01) (relativeHalf p w 0 2 h02) (relativeHalf p w 1 2 h12)
  · intro u v
    exact majority (E u v) (w u) (w v) (d01 u v) (d02 u v) (d12 u v)

end Cube708.Forward

namespace Cube708
namespace GoodCube

abbrev K := Bool × Bool
abbrev Label := Fin 3 × Bool
def key (p : Word) : K := (xor (p 0) (p 1), xor (p 0) (p 2))
def rep (k : K) : Word := ![false,k.1,k.2]
def sw (p : Word) (b : Bool) := xor (p 0) b
def edge (a b : K) := decide (a.1 ≠ b.1 ∧ a.2 ≠ b.2)
def coord (p : Word) (z : Label) := xor (p z.1) z.2
def small (q : K) (z : Label) := coord (rep q) z

lemma key_spec : ∀ (p : Word) (q : K), key p = q ↔ p = rep q ∨ ∀ i, p i ≠ rep q i := by decide
lemma switched : ∀ (p q : Word) (a b : Bool),
    (decide (2 ≤ dist p q) ≠ decide (a ≠ b)) ↔
      edge (key p) (key q) ≠ decide (sw p a ≠ sw q b) := by decide
lemma coord_spec : ∀ p z, sw p (coord p z) = small (key p) z := by decide
lemma sw_inj : ∀ (p : Word) (x y : Bool), sw p x = sw p y → x=y := by decide
lemma opposite : ∀ (e a b c : Bool), a ≠ b →
    e ≠ decide (a ≠ c) ∨ e ≠ decide (b ≠ c) := by decide

def profile (b : K → Bool) (q : K) : Finset K :=
  Finset.univ.filter fun r => edge q r ≠ decide (b q ≠ b r)
def adequate (b : K → Bool) : Prop := ∀ q, (profile b q).card ≤ 1
lemma adequate_iff : ∀ b : K → Bool, (∀ q, (profile b q).card ≤ 1) ↔ ∃ z : Label, ∀ q, b q = small q z := by decide
lemma labels_inj : ∀ z t : Label, (∀ q : K, small q z = small q t) → z=t := by decide

def fiber {n : Nat} (c : Fin n → K) (q : K) := Finset.univ.filter fun v => c v = q
def lift {n : Nat} (c : Fin n → K) (s : Finset K) := Finset.univ.filter fun v => c v ∈ s

lemma uniform {n : Nat} {w : Fin n → Word} {E} (hm : Model E w) (q : K) :
    4 * (fiber (fun v => key (w v)) q).card = n := by
  have h := hm.1 (rep q)
  simpa only [fiber, key_spec] using h

lemma count_lift {n : Nat} {c : Fin n → K} (eq : ∀ q, 4 * (fiber c q).card = n)
    (s : Finset K) : 4 * (lift c s).card = n * s.card := by
  induction s using Finset.induction_on with
  | empty => simp [lift]
  | @insert q s hq ih =>
    have parts : lift c (insert q s) = fiber c q ∪ lift c s := by
      ext v
      simp [fiber,lift]
    have apart : Disjoint (fiber c q) (lift c s) := by
      apply Finset.disjoint_left.mpr
      intro v hv hs
      simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and] at hv
      simp only [lift,Finset.mem_filter,Finset.mem_univ,true_and] at hs
      exact hq (hv ▸ hs)
    rw [parts,Finset.card_union_of_disjoint apart,Nat.mul_add,eq,ih,Finset.card_insert_of_notMem hq,Nat.mul_add]
    omega

lemma surjective {n : Nat} {c : Fin n → K} (hn : 0 < n) (eq : ∀ q, 4 * (fiber c q).card=n) :
    Function.Surjective c := by
  intro q
  have h := eq q
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (fiber c q).card by omega)
  exact ⟨v,(Finset.mem_filter.mp hv).2⟩

def errors {n : Nat} (c : Fin n → K) (g : Fin n → Bool) (u : Fin n) :=
  Finset.univ.filter fun v => edge (c u) (c v) ≠ decide (g u ≠ g v)

lemma switch_good {n : Nat} {E} {w : Fin n → Word} (hm : Model E w) (f : Fin n → Bool) :
    Good E f ↔ ∀ u, 4*(errors (fun v => key (w v)) (fun v => sw (w v) (f v)) u).card ≤ n := by
  unfold Good errors
  simp only [hm.2,switched]

lemma fiber_constant {n : Nat} {c : Fin n → K} {g : Fin n → Bool} (hn : 0<n)
    (eg : ∀ u, 4*(errors c g u).card ≤ n) {u v} (eq : c u = c v) : g u = g v := by
  by_contra ne
  have allv : Finset.univ ⊆ errors c g u ∪ errors c g v := by
    intro j hj
    have cover := opposite (edge (c v) (c j)) (g u) (g v) (g j) ne
    simpa only [errors,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,eq] using cover
  have size := Finset.card_le_card allv
  rw [Finset.card_univ,Fintype.card_fin] at size
  have upper := Finset.card_union_le (errors c g u) (errors c g v)
  have a := eg u
  have b := eg v
  omega

lemma good_of_profile {n : Nat} {w : Fin n → Word} {E} (hn : 0 < n) (hm : Model E w)
    {b : K → Bool} {f : Fin n → Bool} (hf : ∀ v, sw (w v) (f v) = b (key (w v))) :
    Good E f ↔ adequate b := by
  let c := fun v => key (w v)
  have eq := uniform hm
  have onto := surjective hn eq
  have counts (u : Fin n) : 4*(errors c (fun v => sw (w v) (f v)) u).card = n*(profile b (c u)).card := by
    have e : errors c (fun v => sw (w v) (f v)) u = lift c (profile b (c u)) := by
      ext v
      simp only [errors,lift,profile,Finset.mem_filter,Finset.mem_univ,true_and,hf,c]
    rw [e]
    exact count_lift eq _
  rw [switch_good hm]
  constructor
  · intro h q
    obtain ⟨u,rfl⟩ := onto q
    have bound := h u
    change 4*(errors c (fun v => sw (w v) (f v)) u).card ≤ n at bound
    rw [counts] at bound
    exact Nat.le_of_mul_le_mul_left (show n * (profile b (c u)).card ≤ n*1 by simpa using bound) hn
  · intro h u
    change 4*(errors c (fun v => sw (w v) (f v)) u).card ≤ n
    rw [counts]
    simpa using (Nat.mul_le_mul_left n (h (c u)))

lemma classify {n : Nat} {w : Fin n → Word} {E} (hn : 0<n) (hm : Model E w) (f : Fin n → Bool) :
    Good E f ↔ ∃ z : Label, f = fun v => coord (w v) z := by
  constructor
  · intro h
    let c := fun v => key (w v)
    have onto : Function.Surjective c := surjective hn (uniform hm)
    choose pick hPick using onto
    let b := fun q => sw (w (pick q)) (f (pick q))
    have repf (v : Fin n) : sw (w v) (f v) = b (c v) :=
      fiber_constant hn ((switch_good hm f).mp h) (hPick (c v)).symm
    have valid := (good_of_profile hn hm repf).mp h
    obtain ⟨z,hz⟩ := (adequate_iff b).mp valid
    refine ⟨z,funext (fun v => sw_inj (w v) _ _ ?_)⟩
    exact (repf v).trans ((hz (c v)).trans (coord_spec _ _).symm)
  · rintro ⟨z,rfl⟩
    exact (good_of_profile hn hm (b:=fun q => small q z) (fun v => coord_spec (w v) z)).mpr
      ((adequate_iff _).mpr ⟨z,fun _ => rfl⟩)

end GoodCube

theorem goodWords {n : Nat} {E : Fin n → Fin n → Bool} {w : Fin n → Word} (hn : 0<n) (hm : Model E w) :
    words E = (Finset.univ : Finset (Fin 3 × Bool)).image (fun z => fun v => xor (w v z.1) z.2) ∧
      6 ≤ (words E).card := by
  classical
  have eq : words E = (Finset.univ : Finset GoodCube.Label).image (fun z => fun v => GoodCube.coord (w v) z) := by
    ext f
    simp only [words,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    rw [GoodCube.classify hn hm]
    exact exists_congr (fun _ => eq_comm)
  refine ⟨eq,?_⟩
  rw [eq,Finset.card_image_of_injective]
  · decide
  · intro z t e
    apply GoodCube.labels_inj z t
    intro q
    obtain ⟨v,hv⟩ := GoodCube.surjective hn (GoodCube.uniform hm) q
    rw [←hv,←GoodCube.coord_spec,←GoodCube.coord_spec]
    exact congrArg (GoodCube.sw (w v)) (congrFun e v)

end Cube708

namespace Cube708

def cubeIndex (p : Word) : Fin 8 :=
  Fin.ofNat 8 ((p 0).toNat + 2 * (p 1).toNat + 4 * (p 2).toNat)

def relativeIndex (p x : Word) : Fin 8 := cubeIndex (fun i => xor (p i) (x i))

def cubeColour (p q x : Word) : Fin 3 :=
  let y := relativeIndex p x
  if relativeIndex p q = 4 then (![0,0,2,0,0,1,2,1] : Fin 8 → Fin 3) y
  else if relativeIndex p q = 7 then (![0,0,2,0,1,1,2,0] : Fin 8 → Fin 3) y
  else (![0,0,0,0,1,1,2,2] : Fin 8 → Fin 3) y

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeColour_separates :
    ∀ p q x y : Word, ones p % 2 = 0 → ones q % 2 = 1 →
    x ≠ p → x ≠ q → y ≠ p → y ≠ q → 2 ≤ dist x y →
    cubeColour p q x ≠ cubeColour p q y := by decide +kernel

def parityWord (b : Fin 2) (i : Fin 4) : Word :=
  let p := decide (i.val % 2 = 1)
  let q := decide (2 ≤ i.val)
  ![p,q,xor (xor p q) (decide (b.val = 1))]

theorem parityWord_parity : ∀ b i, (ones (parityWord b i)) % 2 = b.val := by decide +kernel

theorem parityWord_apart : ∀ b (i j : Fin 4), i ≠ j → 2 ≤ dist (parityWord b i) (parityWord b j) :=
  by decide +kernel

theorem parityWord_injective : ∀ b, Function.Injective (parityWord b) := by
  intro b i j
  exact (by decide +kernel : ∀ (b : Fin 2) (i j : Fin 4), parityWord b i = parityWord b j → i = j) b i j

def FourClique {n : Nat} (E : Fin n → Fin n → Bool) : Prop :=
  ∃ P : Finset (Fin n), P.card = 4 ∧ ∀ u ∈ P, ∀ v ∈ P, u ≠ v → E u v = true

def MissingParities {n : Nat} (w : Fin n → Word) : Prop :=
  ∀ b : Fin 2, ∃ p : Word, ones p % 2 = b.val ∧ ∀ v, w v ≠ p

theorem colour_of_missing {n : Nat} {E : Fin n → Fin n → Bool} {w : Fin n → Word}
    (h : Model E w) (missing : MissingParities w) : Col E := by
  obtain ⟨p,hp,absentP⟩ := missing 0
  obtain ⟨q,hq,absentQ⟩ := missing 1
  refine ⟨fun v => cubeColour p q (w v), ?_⟩
  intro u v hadj
  rw [h.2 u v] at hadj
  exact cubeColour_separates p q (w u) (w v) hp hq
    (absentP u) (absentQ u) (absentP v) (absentQ v) (of_decide_eq_true hadj)

theorem clique_of_present_parity {n : Nat} {E : Fin n → Fin n → Bool} {w : Fin n → Word}
    (h : Model E w) (occupied : ¬MissingParities w) : FourClique E := by
  classical
  unfold MissingParities at occupied
  push Not at occupied
  obtain ⟨b,present⟩ := occupied
  have realize (i : Fin 4) : ∃ v, w v = parityWord b i :=
    present (parityWord b i) (parityWord_parity b i)
  choose v points using realize
  have inj : Function.Injective v := by
    intro i j hij
    exact parityWord_injective b (by rw [← points i, ← points j, hij])
  refine ⟨Finset.univ.image v, by simp [Finset.card_image_of_injective _ inj], ?_⟩
  intro u hu x hx hux
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
  rw [h.2, points i, points j]
  exact decide_eq_true (parityWord_apart b i j (fun hij => hux (congrArg v hij)))

theorem clique_excludes_colour {n : Nat} {E : Fin n → Fin n → Bool} (clique : FourClique E) : ¬Col E := by
  classical
  obtain ⟨P,size,edges⟩ := clique
  rintro ⟨c,colours⟩
  have inj : Set.InjOn c (P : Set (Fin n)) := by
    intro u hu v hv huv
    by_contra different
    exact colours u v (edges u hu v hv different) huv
  have four : (P.image c).card = 4 := (Finset.card_image_of_injOn inj).trans size
  have bound : (P.image c).card ≤ 3 := (P.image c).card_le_univ
  omega

theorem colour_iff_missing {n : Nat} {E : Fin n → Fin n → Bool} {w : Fin n → Word} (h : Model E w) :
    Col E ↔ MissingParities w := by
  refine ⟨?_, colour_of_missing h⟩
  intro coloured
  by_contra occupied
  exact clique_excludes_colour (clique_of_present_parity h occupied) coloured

theorem no_colour_iff_four {n : Nat} {E : Fin n → Fin n → Bool} {w : Fin n → Word} (h : Model E w) :
    ¬Col E ↔ FourClique E :=
  ⟨fun nc => clique_of_present_parity h (fun missing => nc (colour_of_missing h missing)), clique_excludes_colour⟩

end Cube708

namespace Cube708
theorem classification (n : ℕ) (hn : 0 < n) (E : Fin n → Fin n → Bool) :
    (6 ≤ (words E).card ↔ ∃ w, Model E w) ∧
    ∀ w, Model E w → words E = (Finset.univ : Finset (Fin 3 × Bool)).image
        (fun z => fun v => xor (w v z.1) z.2) ∧
      (Col E ↔ ∀ b : Fin 2, ∃ p : Word, ones p % 2 = b.val ∧ ∀ v, w v ≠ p) ∧
      (¬ Col E ↔ ∃ P : Finset (Fin n), P.card = 4 ∧
        ∀ u ∈ P, ∀ v ∈ P, u ≠ v → E u v = true) := by
  constructor
  · constructor
    · intro six
      obtain ⟨f,g,h,hf,hg,hh,fg,fh,gh⟩ := Forward.pick_three six
      exact Forward.three hf hg hh fg fh gh
    · rintro ⟨w,hm⟩
      exact (goodWords hn hm).2
  · intro w hm
    exact ⟨(goodWords hn hm).1, colour_iff_missing hm, no_colour_iff_four hm⟩
end Cube708

end PEqualNP.Outside.L_pcx_708

open PEqualNP.Outside.L_pcx_708.Cube708 in
theorem PEqualNP.Outside.L_pcx_708 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ, 0 < n → ∀ E : Fin n → Fin n → Bool,
  let V : Finset (Fin n) := Finset.univ
  let C : Finset (Fin n → Bool) := Finset.univ
  let good := C.filter (fun f => ∀ v, 4*(V.filter (fun j => E v j ≠ decide (f v ≠ f j))).card ≤ n)
  let Word := Fin 3 → Bool
  let dist := fun (p q : Word) => ((Finset.univ : Finset (Fin 3)).filter (fun i => p i ≠ q i)).card
  let ones := fun (p : Word) => ((Finset.univ : Finset (Fin 3)).filter (fun i => p i = true)).card
  let model := fun (w : Fin n → Word) =>
    (∀ p : Word, 4*(V.filter (fun v => w v = p ∨ ∀ i, w v i ≠ p i)).card = n) ∧
    ∀ u v, E u v = decide (2 ≤ dist (w u) (w v))
  let col := ∃ c : Fin n → Fin 3, ∀ u v, E u v = true → c u ≠ c v
  (6 ≤ good.card ↔ ∃ w, model w) ∧
  ∀ w, model w →
    good = (Finset.univ : Finset (Fin 3 × Bool)).image
      (fun z => fun v => xor (w v z.1) z.2) ∧
    (col ↔ ∀ b : Fin 2, ∃ p : Word, ones p % 2 = b.val ∧ ∀ v, w v ≠ p) ∧
    (¬ col ↔ ∃ P : Finset (Fin n), P.card = 4 ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → E u v = true)) := by
  classical
  intro n hn E
  have h := classification n hn E
  unfold words Good Model Col ones PEqualNP.Outside.L_pcx_708.Cube708.dist at h
  dsimp only
  convert! h using 0 <;> congr!
