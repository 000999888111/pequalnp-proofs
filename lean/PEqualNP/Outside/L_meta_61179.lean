import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.List.OfFn
import PEqualNP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Finset.Basic

/- The finite height extension, majority solver, and monotone gate bank are adapted from L-meta-61176 (PR 66723). -/

namespace PEqualNP.Outside.L_meta_61179_aux

namespace HeightExtension

def bitInt (b : Bool) : ℤ := if b then 1 else 0

theorem bit_step {a b : Bool} (e : a ≠ b) :
    bitInt b - bitInt a = 1 ∨ bitInt b - bitInt a = -1 := by
  cases a <;> cases b <;> norm_num [bitInt] at *

variable {V : Type*} {G : SimpleGraph V}

theorem walk_parity (side : V → Bool) (bip : ∀ a b, G.Adj a b → side a ≠ side b)
    {a b : V} (p : G.Walk a b) :
    ((p.length : ℤ) - (bitInt (side b) - bitInt (side a))) % 2 = 0 := by
  induction p with
  | nil => simp
  | @cons u v w near p ih =>
    have e := bit_step (bip u v near)
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem dist_parity (connected : G.Connected) (side : V → Bool)
    (bip : ∀ a b, G.Adj a b → side a ≠ side b) (a b : V) :
    ((G.dist a b : ℤ) - (bitInt (side b) - bitInt (side a))) % 2 = 0 := by
  obtain ⟨p,e⟩ := connected.exists_walk_length_eq_dist a b
  rw [← e]
  exact walk_parity side bip p

theorem walk_limit (H : V → ℤ) (slope : ∀ a b, G.Adj a b → |H a-H b|=1)
    {a b : V} (p : G.Walk a b) : H b-H a ≤ (p.length:ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    have upper := neg_le_abs (H u-H v)
    rw [slope u v e] at upper
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem dist_limit (connected : G.Connected) (H : V → ℤ)
    (slope : ∀ a b, G.Adj a b → |H a-H b|=1) (a b : V) :
    H b-H a ≤ (G.dist a b:ℤ) := by
  obtain ⟨p,e⟩ := connected.exists_walk_length_eq_dist a b
  rw [← e]
  exact walk_limit H slope p

theorem extend [Fintype V] (connected : G.Connected) (side : V → Bool)
    (bip : ∀ a b, G.Adj a b → side a ≠ side b)
    (pin : V → Prop) (value : V → ℤ)
    (parity : ∀ a, pin a → (value a-bitInt (side a)) % 2=0)
    (bounded : ∀ a b, pin a → pin b → value b-value a ≤ (G.dist a b:ℤ)) :
    ∃ H : V → ℤ, (∀ a, pin a → H a = value a) ∧
      ∀ a b, G.Adj a b → |H a-H b|=1 := by
  classical
  by_cases occupied : ∃ a, pin a
  · let pins := (Finset.univ : Finset V).filter pin
    let score (a b : V) : ℤ := value a+(G.dist a b:ℤ)
    let values (b : V) := pins.image (fun a => score a b)
    have nonempty (b : V) : (values b).Nonempty := by
      obtain ⟨a,h⟩ := occupied
      exact ⟨score a b,Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩⟩
    let H (b : V) := (values b).min' (nonempty b)
    have minimize (a b : V) (ha : pin a) : H b ≤ score a b :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩)
    have attainable (b : V) : ∃ a, pin a ∧ H b = score a b := by
      obtain ⟨a,ha,e⟩ := Finset.mem_image.mp (Finset.min'_mem (values b) (nonempty b))
      exact ⟨a,(Finset.mem_filter.mp ha).2,e.symm⟩
    have exactPins (b : V) (hb : pin b) : H b = value b := by
      have top := minimize b b hb
      have low : value b ≤ H b := by
        obtain ⟨a,ha,e⟩ := attainable b
        rw [e]
        have u := bounded a b ha hb
        dsimp [score]
        omega
      simp [score] at top
      exact le_antisymm top low
    have edgeUpper (a b : V) (e : G.Adj a b) : H b ≤ H a+1 := by
      obtain ⟨s,hs,eq⟩ := attainable a
      have upper := minimize s b hs
      have tri := connected.dist_triangle (u:=s) (v:=a) (w:=b)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr e] at tri
      dsimp [score] at upper eq
      omega
    have heightPar (a : V) : (H a-bitInt (side a)) % 2=0 := by
      obtain ⟨s,hs,e⟩ := attainable a
      have p := parity s hs
      have pd := dist_parity connected side bip s a
      dsimp [score] at e
      omega
    refine ⟨H,exactPins,fun a b e => ?_⟩
    have u := edgeUpper a b e
    have v := edgeUpper b a e.symm
    have pa := heightPar a
    have pb := heightPar b
    rcases bit_step (bip a b e) with w | w
    · have k : H a-H b=1 ∨ H a-H b= -1 := by omega
      rcases k with x | x <;> norm_num [x]
    · have k : H a-H b=1 ∨ H a-H b= -1 := by omega
      rcases k with x | x <;> norm_num [x]
  · refine ⟨fun a => bitInt (side a),fun a ha => (occupied ⟨a,ha⟩).elim,?_⟩
    intro a b e
    rcases bit_step (bip b a e.symm) with h | h <;> norm_num [h]

end HeightExtension

end PEqualNP.Outside.L_meta_61179_aux

namespace PEqualNP.Outside.L_meta_61179_aux.Majority

variable {I D : Type*}

abbrev Rel (I D : Type*) := I → D → I → D → Prop
abbrev Op (I D : Type*) := I → D → D → D → D

def IsMajority (m : Op I D) : Prop :=
  ∀ i a b, m i a a b = a ∧ m i a b a = a ∧ m i b a a = a

def Preserves (m : Op I D) (r : Rel I D) : Prop :=
  ∀ i j a b c x y z, r i a j x → r i b j y → r i c j z → r i (m i a b c) j (m j x y z)

def Symmetric (r : Rel I D) : Prop := ∀ i a j b, r i a j b ↔ r j b i a

def Matches (S : Finset I) (a h : I → D) : Prop := ∀ i ∈ S, h i = a i

def Satisfies (r : Rel I D) (S : Finset I) (h : I → D) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, r i (h i) j (h j)

theorem assemble [DecidableEq I] {m : Op I D} (hm : IsMajority m)
    {F : (I → D) → Prop}
    (closed : ∀ f g h, F f → F g → F h → F (fun i => m i (f i) (g i) (h i)))
    (inhabited : ∃ h, F h) (a : I → D) (S : Finset I)
    (pairs : ∀ i ∈ S, ∀ j ∈ S, ∃ h, F h ∧ h i = a i ∧ h j = a j) :
    ∃ h, F h ∧ Matches S a h := by
  classical
  have solve : ∀ k : Nat, ∀ T : Finset I, T.card = k → T ⊆ S →
      ∃ h, F h ∧ Matches T a h := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro T hk sub
      by_cases empty : T = ∅
      · obtain ⟨h, hh⟩ := inhabited
        exact ⟨h, hh, by simp [Matches, empty]⟩
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      by_cases one : T.erase x = ∅
      · obtain ⟨h, hh, h₁, _⟩ := pairs x (sub hx) x (sub hx)
        refine ⟨h, hh, fun i hi => ?_⟩
        by_cases eq : i = x
        · simpa [eq] using h₁
        · have : i ∈ T.erase x := Finset.mem_erase.mpr ⟨eq, hi⟩
          simp [one] at this
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr one
      obtain ⟨hyx, hyT⟩ := Finset.mem_erase.mp hy
      by_cases two : (T.erase x).erase y = ∅
      · obtain ⟨h, hh, h₁, h₂⟩ := pairs x (sub hx) y (sub hyT)
        refine ⟨h, hh, fun i hi => ?_⟩
        by_cases eqx : i = x
        · simpa [eqx] using h₁
        by_cases eqy : i = y
        · simpa [eqy] using h₂
        have : i ∈ (T.erase x).erase y := Finset.mem_erase.mpr
          ⟨eqy, Finset.mem_erase.mpr ⟨eqx, hi⟩⟩
        simp [two] at this
      obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr two
      obtain ⟨hzy, hz⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzx, hzT⟩ := Finset.mem_erase.mp hz
      have without (i : I) (hi : i ∈ T) : ∃ h, F h ∧ Matches (T.erase i) a h :=
        ih _ (by rw [← hk]; exact Finset.card_erase_lt_of_mem hi) _ rfl
          (fun _ ht => sub (Finset.mem_of_mem_erase ht))
      obtain ⟨f, hf, fx⟩ := without x hx
      obtain ⟨g, hg, gy⟩ := without y hyT
      obtain ⟨h, hh, hz⟩ := without z hzT
      refine ⟨_, closed f g h hf hg hh, fun i hi => ?_⟩
      by_cases hix : i = x
      · subst i
        rw [gy x (Finset.mem_erase.mpr ⟨Ne.symm hyx, hx⟩), hz x (Finset.mem_erase.mpr ⟨Ne.symm hzx, hx⟩)]
        exact (hm x _ _).2.2
      by_cases hiy : i = y
      · subst i
        rw [fx y (Finset.mem_erase.mpr ⟨hyx, hyT⟩), hz y (Finset.mem_erase.mpr ⟨Ne.symm hzy, hyT⟩)]
        exact (hm y _ _).2.1
      rw [fx i (Finset.mem_erase.mpr ⟨hix, hi⟩), gy i (Finset.mem_erase.mpr ⟨hiy, hi⟩)]
      exact (hm i _ _).1
  exact solve S.card S rfl (fun _ h => h)

theorem satisfies_closed {m : Op I D} {r : Rel I D} (pres : Preserves m r)
    {S : Finset I} {f g h : I → D} (hf : Satisfies r S f)
    (hg : Satisfies r S g) (hh : Satisfies r S h) :
    Satisfies r S (fun i => m i (f i) (g i) (h i)) := by
  intro i hi j hj
  exact pres i j _ _ _ _ _ _ (hf i hi j hj) (hg i hi j hj) (hh i hi j hj)

def Active (r : Rel I D) (S : Finset I) (k : I) (c : D) : Prop :=
  r k c k c ∧ ∀ i ∈ S, ∃ a, r k c i a

def Drop (r : Rel I D) (S : Finset I) (k : I) : Rel I D :=
  fun i a j b => r i a j b ∧ ∃ c, Active r S k c ∧ r k c i a ∧ r k c j b

theorem drop_symmetric {r : Rel I D} (sym : Symmetric r) {S : Finset I} {k : I} :
    Symmetric (Drop r S k) := by
  intro i a j b
  constructor
  · rintro ⟨h, c, hc, hi, hj⟩
    exact ⟨(sym i a j b).mp h, c, hc, hj, hi⟩
  · rintro ⟨h, c, hc, hj, hi⟩
    exact ⟨(sym i a j b).mpr h, c, hc, hi, hj⟩

theorem active_preserved {r : Rel I D} {m : Op I D} (pres : Preserves m r)
    {S : Finset I} {k : I} {a b c : D} (ha : Active r S k a)
    (hb : Active r S k b) (hc : Active r S k c) : Active r S k (m k a b c) := by
  refine ⟨pres _ _ _ _ _ _ _ _ ha.1 hb.1 hc.1, fun i hi => ?_⟩
  obtain ⟨x, hx⟩ := ha.2 i hi
  obtain ⟨y, hy⟩ := hb.2 i hi
  obtain ⟨z, hz⟩ := hc.2 i hi
  exact ⟨m i x y z, pres _ _ _ _ _ _ _ _ hx hy hz⟩

theorem drop_preserved {r : Rel I D} {m : Op I D} (pres : Preserves m r)
    {S : Finset I} {k : I} : Preserves m (Drop r S k) := by
  intro i j a b c x y z ha hb hc
  obtain ⟨ha, ua, hUa, ei₁, ej₁⟩ := ha
  obtain ⟨hb, ub, hUb, ei₂, ej₂⟩ := hb
  obtain ⟨hc, uc, hUc, ei₃, ej₃⟩ := hc
  exact ⟨pres _ _ _ _ _ _ _ _ ha hb hc, m k ua ub uc,
    active_preserved pres hUa hUb hUc,
    pres _ _ _ _ _ _ _ _ ei₁ ei₂ ei₃, pres _ _ _ _ _ _ _ _ ej₁ ej₂ ej₃⟩

theorem drop_iff [DecidableEq I] {m : Op I D} (hm : IsMajority m) {r : Rel I D}
    (pres : Preserves m r) (sym : Symmetric r) (S : Finset I) (k : I) (hk : k ∉ S) :
    (∃ h, Satisfies r (insert k S) h) ↔
      (∃ c, Active r S k c) ∧ (∃ h, Satisfies (Drop r S k) S h) := by
  classical
  constructor
  · rintro ⟨h, hh⟩
    have root : k ∈ insert k S := Finset.mem_insert_self _ _
    have act : Active r S k (h k) :=
      ⟨hh _ root _ root, fun i hi => ⟨h i, hh _ root _ (Finset.mem_insert_of_mem hi)⟩⟩
    exact ⟨⟨h k, act⟩, h, fun i hi j hj =>
      ⟨hh i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj), h k,
        act, hh _ root _ (Finset.mem_insert_of_mem hi),
        hh _ root _ (Finset.mem_insert_of_mem hj)⟩⟩
  · rintro ⟨⟨v, hv⟩, ⟨a, ha⟩⟩
    let Star := fun h : I → D => ∃ c, r k c k c ∧ ∀ i ∈ S, r k c i (h i)
    have starOf {c : D} (hc : Active r S k c) (i j : I) (x y : D)
        (hi : i ∈ S → r k c i x) (hj : j ∈ S → r k c j y)
        (same : i = j → x = y) : ∃ h, Star h ∧ h i = x ∧ h j = y := by
      let h : I → D := fun t => if t = i then x else if t = j then y else
        if ht : t ∈ S then Classical.choose (hc.2 t ht) else c
      refine ⟨h, ⟨c, hc.1, fun t ht => ?_⟩, by simp [h], ?_⟩
      · by_cases ti : t = i
        · simpa [h, ti] using hi (ti ▸ ht)
        by_cases tj : t = j
        · have hji : j ≠ i := fun he => ti (tj.trans he)
          simpa [h, tj, hji] using hj (tj ▸ ht)
        simpa [h, ti, tj, ht] using Classical.choose_spec (hc.2 t ht)
      · by_cases eq : i = j
        · simp [h, eq, same eq]
        · simp [h, Ne.symm eq]
    have inhabited : ∃ h, Star h := by
      let h : I → D := fun t => if ht : t ∈ S then Classical.choose (hv.2 t ht) else v
      exact ⟨h, v, hv.1, fun t ht => by
        simpa [h, ht] using Classical.choose_spec (hv.2 t ht)⟩
    have close : ∀ f g h, Star f → Star g → Star h → Star (fun i => m i (f i) (g i) (h i)) := by
      rintro f g h ⟨x, hx₀, hx⟩ ⟨y, hy₀, hy⟩ ⟨z, hz₀, hz⟩
      exact ⟨m k x y z, pres _ _ _ _ _ _ _ _ hx₀ hy₀ hz₀,
        fun i hi => pres _ _ _ _ _ _ _ _ (hx i hi) (hy i hi) (hz i hi)⟩
    have pairs : ∀ i ∈ S, ∀ j ∈ S, ∃ h, Star h ∧ h i = a i ∧ h j = a j := by
      intro i hi j hj
      obtain ⟨_, c, hc, xi, xj⟩ := ha i hi j hj
      exact starOf hc i j _ _ (fun _ => xi) (fun _ => xj) (by rintro rfl; rfl)
    obtain ⟨h, ⟨c, hc₀, hc⟩, agrees⟩ := assemble hm close inhabited a S pairs
    refine ⟨fun i => if i = k then c else a i, fun i hi j hj => ?_⟩
    by_cases ei : i = k
    · subst i
      by_cases ej : j = k
      · subst j
        simpa using hc₀
      · have jS : j ∈ S := (Finset.mem_insert.mp hj).resolve_left ej
        simpa [ej, agrees j jS] using hc j jS
    · have iS : i ∈ S := (Finset.mem_insert.mp hi).resolve_left ei
      by_cases ej : j = k
      · subst j
        simpa [ei, agrees i iS] using (sym k c i (h i)).mp (hc i iS)
      · have jS : j ∈ S := (Finset.mem_insert.mp hj).resolve_left ej
        simpa [ei, ej] using (ha i iS j jS).1

def Pin (r : Rel I D) (allowed : I → D → Prop) : Rel I D :=
  fun i a j b => r i a j b ∧ allowed i a ∧ allowed j b

theorem pin_symm {r : Rel I D} (sym : Symmetric r) (allowed : I → D → Prop) :
    Symmetric (Pin r allowed) := by
  intro i a j b
  exact ⟨fun h => ⟨(sym i a j b).mp h.1, h.2.2, h.2.1⟩,
    fun h => ⟨(sym i a j b).mpr h.1, h.2.2, h.2.1⟩⟩

theorem pin_preserves {m : Op I D} {r : Rel I D} (pres : Preserves m r)
    {allowed : I → D → Prop} (close : ∀ i a b c, allowed i a → allowed i b → allowed i c → allowed i (m i a b c)) :
    Preserves m (Pin r allowed) := by
  intro i j a b c x y z ha hb hc
  exact ⟨pres _ _ _ _ _ _ _ _ ha.1 hb.1 hc.1,
    close _ _ _ _ ha.2.1 hb.2.1 hc.2.1, close _ _ _ _ ha.2.2 hb.2.2 hc.2.2⟩

end PEqualNP.Outside.L_meta_61179_aux.Majority

namespace PEqualNP.Outside.L_meta_61179_aux

open Majority

abbrev Sites (p : Nat) := Fin (p+1)
abbrev Labels (d : Nat) := Fin (d+1)
abbrev MenuIndex (K : Nat) := Fin (2*K+1)

def Menu {q K : Nat} (M : Fin q → MenuIndex K → Bool) (e : Fin q) (z : ℤ) : Prop :=
  ∃ k : MenuIndex K, z = (k.val : ℤ)-K ∧ M e k = true

def Relation {n p d q K : Nat} (G : SimpleGraph (Fin n)) (root : Fin n)
    (tip : Sites p → Fin n) (u v : Fin q → Sites p) (lev : Sites p → Labels d → ℤ)
    (A : Sites p → Labels d → Bool) (M : Fin q → MenuIndex K → Bool) : Majority.Rel (Sites p) (Labels d) :=
  let unary := fun i a => A i a = true ∧ |6*(lev i a)| ≤ (G.dist root (tip i) : ℤ)
  fun i a j b => unary i a ∧ unary j b ∧ (i = j → a = b) ∧
    |6*(lev i a-lev j b)| ≤ (G.dist (tip i) (tip j) : ℤ) ∧
    (∀ e, u e = i → v e = j → Menu M e (lev j b-lev i a)) ∧
    (∀ e, u e = j → v e = i → Menu M e (lev i a-lev j b))

def Good {n p d q K : Nat} (G : SimpleGraph (Fin n)) (root : Fin n)
    (tip : Sites p → Fin n) (u v : Fin q → Sites p) (lev : Sites p → Labels d → ℤ)
    (A : Sites p → Labels d → Bool) (M : Fin q → MenuIndex K → Bool) (a : Sites p → Labels d) : Prop :=
  (∀ i, A i (a i) = true) ∧
  ∃ (H : Fin n → ℤ) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
    H root = 0 ∧ (∀ x, H x % 3 = ((f x).val : ℤ)) ∧
    (∀ x y, G.Adj x y → |H x-H y|=1) ∧ (∀ i, H (tip i)=6*lev i (a i)) ∧
    ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
      Menu M e (lev (v e) (a (v e))-lev (u e) (a (u e)))

theorem relation_symm {n p d q K : Nat} (G : SimpleGraph (Fin n)) (root : Fin n)
    (tip : Sites p → Fin n) (u v : Fin q → Sites p) (lev : Sites p → Labels d → ℤ)
    (A : Sites p → Labels d → Bool) (M : Fin q → MenuIndex K → Bool) :
    Majority.Symmetric (Relation G root tip u v lev A M) := by
  intro i a j b
  have dij : G.dist (tip j) (tip i) = G.dist (tip i) (tip j) := SimpleGraph.dist_comm
  have e : |6*(lev j b - lev i a)| = |6*(lev i a - lev j b)| := by
    rw [show 6*(lev j b-lev i a) = -(6*(lev i a-lev j b)) by ring, abs_neg]
  simp only [Relation, dij, e]
  constructor
  · rintro ⟨ha, hb, s, d, x, y⟩
    exact ⟨hb, ha, fun he => (s he.symm).symm, d, y, x⟩
  · rintro ⟨hb, ha, s, d, y, x⟩
    exact ⟨ha, hb, fun he => (s he.symm).symm, d, x, y⟩

theorem extendIndexed {V S : Type*} [Fintype V] {G : SimpleGraph V}
    (connected : G.Connected) (side : V → Bool) (bip : ∀ x y, G.Adj x y → side x ≠ side y)
    (loc : S → V) (hei : S → ℤ) (locSide : ∀ i, side (loc i) = false)
    (even : ∀ i, hei i % 2 = 0)
    (diff : ∀ i j, |hei i-hei j| ≤ (G.dist (loc i) (loc j) : ℤ)) :
    ∃ H : V → ℤ, (∀ i, H (loc i) = hei i) ∧ ∀ x y, G.Adj x y → |H x-H y|=1 := by
  classical
  let pin : V → Prop := fun x => ∃ i, loc i = x
  let val : V → ℤ := fun x => if hx : pin x then hei (Classical.choose hx) else 0
  have equal (i j : S) (h : loc i = loc j) : hei i = hei j := by
    have d := diff i j
    rw [h, SimpleGraph.dist_self, Nat.cast_zero] at d
    have a := le_abs_self (hei i-hei j)
    have b := neg_le_abs (hei i-hei j)
    omega
  have chosen (i : S) : val (loc i) = hei i := by
    have h : pin (loc i) := ⟨i, rfl⟩
    simp only [val, dite_eq_left h]
    exact equal _ i (Classical.choose_spec h)
  have parity : ∀ x, pin x → (val x - HeightExtension.bitInt (side x)) % 2 = 0 := by
    rintro _ ⟨i,rfl⟩
    simpa [chosen, locSide, HeightExtension.bitInt] using even i
  have bound : ∀ x y, pin x → pin y → val y-val x ≤ (G.dist x y : ℤ) := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    rw [chosen, chosen]
    have d := diff i j
    calc
      hei j-hei i = -(hei i-hei j) := by ring
      _ ≤ _ := (neg_le_abs _).trans d
  obtain ⟨H, hpin, slope⟩ := HeightExtension.extend connected side bip pin val parity bound
  exact ⟨H, fun i => (hpin _ ⟨i,rfl⟩).trans (chosen i), slope⟩

def color (z : ℤ) : Fin 3 := ⟨(z % 3).toNat, by
  have lo := Int.emod_nonneg z (by decide : (3:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 3)
  omega⟩

theorem color_val (z : ℤ) : ((color z).val : ℤ) = z % 3 :=
  Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))

theorem heightBound {n : Nat} {G : SimpleGraph (Fin n)} (conn : G.Connected)
    (H : Fin n → ℤ) (slope : ∀ x y, G.Adj x y → |H x-H y|=1) (x y : Fin n) :
    |H x-H y| ≤ (G.dist x y : ℤ) := by
  have l := HeightExtension.dist_limit conn H slope x y
  have r := HeightExtension.dist_limit conn H slope y x
  rw [show G.dist y x = G.dist x y from SimpleGraph.dist_comm] at r
  exact abs_le.mpr ⟨by omega, r⟩

theorem good_iff {n p d q K : Nat} {G : SimpleGraph (Fin n)} {side : Fin n → Bool}
    {root : Fin n} {tip : Sites p → Fin n} {u v : Fin q → Sites p} {lev : Sites p → Labels d → ℤ}
    (A : Sites p → Labels d → Bool) (M : Fin q → MenuIndex K → Bool)
    (conn : G.Connected) (rootSide : side root = false)
    (bip : ∀ x y, G.Adj x y → side x ≠ side y) (tipSide : ∀ i, side (tip i) = false)
    (a : Sites p → Labels d) :
    Good G root tip u v lev A M a ↔ Satisfies (Relation G root tip u v lev A M) Finset.univ a := by
  classical
  constructor
  · rintro ⟨aa, H, f, mid, hr, _, slope, tips, menus⟩
    intro i _ j _
    have unary (t : Sites p) : |6*lev t (a t)| ≤ (G.dist root (tip t) : ℤ) := by
      have h := heightBound conn H slope root (tip t)
      rw [hr, tips, zero_sub, abs_neg] at h
      exact h
    have d := heightBound conn H slope (tip i) (tip j)
    rw [tips, tips, ← mul_sub] at d
    exact ⟨⟨aa i, unary i⟩, ⟨aa j, unary j⟩, by rintro rfl; rfl, d,
      fun e he hf => by simpa [he,hf] using (menus e).2.2,
      fun e he hf => by simpa [he,hf] using (menus e).2.2⟩
  · intro all
    have h (i j : Sites p) := all i (Finset.mem_univ _) j (Finset.mem_univ _)
    let loc : Option (Sites p) → Fin n := fun i => i.elim root tip
    let hei : Option (Sites p) → ℤ := fun i => i.elim 0 (fun j => 6*lev j (a j))
    have sideLoc (i : Option (Sites p)) : side (loc i) = false := by
      cases i with
      | none => exact rootSide
      | some i => exact tipSide i
    have even (i : Option (Sites p)) : hei i % 2 = 0 := by
      cases i with
      | none => rfl
      | some i => change (6*lev i (a i)) % 2 = 0; omega
    have dist (i j : Option (Sites p)) : |hei i-hei j| ≤ (G.dist (loc i) (loc j) : ℤ) := by
      cases i with
      | none =>
        cases j with
        | none => simp [loc, hei]
        | some j => simpa [loc, hei] using (h j j).1.2
      | some i =>
        cases j with
        | none => simpa [loc, hei, SimpleGraph.dist_comm] using (h i i).1.2
        | some j => simpa [loc, hei, mul_sub] using (h i j).2.2.2.1
    obtain ⟨H, exactHeights, slope⟩ := extendIndexed conn side bip loc hei sideLoc even dist
    have ht (i : Sites p) : H (tip i) = 6*lev i (a i) := exactHeights (some i)
    have colors (i : Sites p) : color (H (tip i)) = 0 := by
      apply Fin.ext
      have eq : ((color (H (tip i))).val : ℤ) = (6*lev i (a i)) % 3 :=
        (color_val _).trans (congrArg (fun z : ℤ => z % 3) (ht i))
      change (color (H (tip i))).val = 0
      omega
    refine ⟨fun i => (h i i).1.1, H, (fun x => color (H x)), (fun _ => (1 : Fin 3)),
      exactHeights none, fun x => (color_val (H x)).symm, slope, ht, fun e => ?_⟩
    refine ⟨?_, ?_, (h (u e) (v e)).2.2.2.2.1 e rfl rfl⟩
    · change (1 : Fin 3) ≠ color (H (tip (u e)))
      rw [colors]
      decide
    · change (1 : Fin 3) ≠ color (H (tip (v e)))
      rw [colors]
      decide

end PEqualNP.Outside.L_meta_61179_aux

namespace PEqualNP.Outside.L_meta_61179_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev BitFn (n : Nat) := (Fin n → Bool) → Bool

structure Bank (n : Nat) where
  gates : List Gate
  mono : Monotone2 ⟨gates,0⟩
  back : ReadsBack n ⟨gates,0⟩

namespace Bank
variable {n : Nat}

def val (B : Bank n) (i : Nat) (x : Fin n → Bool) : Bool :=
  ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).getD i false

def dep (B : Bank n) (i : Nat) : Nat := (⟨B.gates,i⟩ : Circuit).depth n

def Has (B : Bank n) (d : Nat) (f : BitFn n) : Prop :=
  ∃ i < n + B.gates.length, B.dep i ≤ d ∧ ∀ x, B.val i x = f x

def Ext (B D : Bank n) : Prop := ∀ {d f}, B.Has d f → D.Has d f

def Grow (B : Bank n) (cost : Nat) (p : Bank n → Prop) : Prop :=
  ∃ D, B.Ext D ∧ D.gates.length ≤ B.gates.length + cost ∧ p D

def empty (n : Nat) : Bank n := ⟨[],by simp [Monotone2],by simp [ReadsBack]⟩

lemma input (i : Fin n) : (empty n).Has 0 (fun x => x i) := by
  refine ⟨i,i.isLt,?_,?_⟩
  · simp [dep,empty,Circuit.depth,Circuit.depths,List.getD_eq_getElem?_getD,i.isLt]
  · intro x
    simp [val,empty,Circuit.wires,List.getD_eq_getElem?_getD,i.isLt]

lemma Has.raise {B : Bank n} {a b f} (h : B.Has a f) (le : a≤b) : B.Has b f := by
  obtain ⟨i,h,d,e⟩:=h
  exact ⟨i,h,d.trans le,e⟩

lemma Grow.pure (B : Bank n) {p : Bank n → Prop} (h : p B) : B.Grow 0 p :=
  ⟨B,fun h => h,by omega,h⟩

lemma Grow.weaken {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (hab : a ≤ b) (hpq : ∀ D, p D → q D) : B.Grow b q := by
  obtain ⟨D,e,c,t⟩ := h
  exact ⟨D,e,by omega,hpq D t⟩

lemma Grow.bind {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (f : ∀ D, B.Ext D → p D → D.Grow b q) : B.Grow (a+b) q := by
  obtain ⟨D,e,c,t⟩ := h
  obtain ⟨E,e',c',t'⟩ := f D e t
  exact ⟨E,fun h => e' (e h),by omega,t'⟩

private lemma wireLen (gs : List Gate) (x : List Bool) :
    ((⟨gs,0⟩ : Circuit).wires x).length = x.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simp [Circuit.wires,List.foldl_append] at ih ⊢
    omega

private lemma depthLen (gs : List Gate) (n : Nat) :
    ((⟨gs,0⟩ : Circuit).depths n).length = n+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.depths]
  | append_singleton gs g ih =>
    simp [Circuit.depths,List.foldl_append] at ih ⊢
    omega

private lemma gate (B : Bank n) (g : Gate) (d : Nat)
    (ok : g.op ∈ ({GateOp.and, .or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (back : ∀ i ∈ g.inputs, i < n+B.gates.length)
    (bound : (g.inputs.map B.dep).foldr max 0 ≤ d) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => g.op.eval (g.inputs.map fun i => B.val i x))) := by
  let D : Bank n :=
    { gates := B.gates ++ [g]
      mono := by
        intro g' h
        change g' ∈ B.gates ++ [g] at h
        rcases List.mem_append.mp h with h|h
        · exact B.mono g' h
        · simpa using (show g' = g from List.mem_singleton.mp h) ▸ ok
      back := by
        intro j hj w hw
        change j < (B.gates ++ [g]).length at hj
        change w ∈ ((B.gates ++ [g]).getD j _).inputs at hw
        by_cases h : j < B.gates.length
        · rw [List.getD_append _ _ _ _ h] at hw
          exact B.back j h w hw
        · have he : j = B.gates.length := by simp at hj; omega
          subst j
          simp at hw
          exact back w hw }
  have hv (x : Fin n → Bool) :
      ((⟨D.gates,0⟩ : Circuit).wires (List.ofFn x)) =
        ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)) ++
        [g.op.eval (g.inputs.map fun i => B.val i x)] := by
    simp [D,val,Circuit.wires,List.foldl_append]
  have hd : ((⟨D.gates,0⟩ : Circuit).depths n) =
      ((⟨B.gates,0⟩ : Circuit).depths n) ++ [(g.inputs.map B.dep).foldr max 0+1] := by
    simp [D,Circuit.depths,List.foldl_append]
    rfl
  have hl (x : Fin n → Bool) :
      ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).length = n+B.gates.length := by
    simp [wireLen]
  have dh := depthLen B.gates n
  have depthAt (C : Bank n) (i : Nat) : C.dep i = ((⟨C.gates,0⟩ : Circuit).depths n).getD i 0 := rfl
  refine ⟨D,?_,by simp [D],n+B.gates.length,by simp [D],?_,?_⟩
  · intro dz f hf
    obtain ⟨i,hi,dd,he⟩ := hf
    refine ⟨i,by simp [D]; omega,?_,?_⟩
    · rwa [depthAt,hd,List.getD_append _ _ _ _ (by omega)]
    · intro x
      unfold val
      rw [hv,List.getD_append _ _ _ _ (by rw [hl]; exact hi)]
      exact he x
  · rw [depthAt,hd,←dh]
    simpa [List.getD_eq_getElem?_getD] using Nat.succ_le_succ bound
  · intro x
    unfold val
    rw [hv,← hl x]
    simp [val,List.getD_eq_getElem?_getD]

lemma const (B : Bank n) (b : Bool) : B.Grow 1 (fun D => D.Has 1 (fun _ => b)) := by
  cases b with
  | false => simpa [GateOp.eval] using B.gate ⟨.or,[]⟩ 0 (by simp) (by simp) (by simp)
  | true => simpa [GateOp.eval] using B.gate ⟨.and,[]⟩ 0 (by simp) (by simp) (by simp)

lemma meet {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x && g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.and,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma join {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x || g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.or,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma collectList {α : Type} (B : Bank n) (l : List α) (cost : Nat) (P : α → Bank n → Prop)
    (mono : ∀ {B D : Bank n}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i ∈ l, D.Grow cost (P i)) :
    B.Grow (l.length*cost) (fun D => ∀ i ∈ l, P i D) := by
  induction l with
  | nil => simpa using (Grow.pure B (p:=fun D => ∀ i ∈ ([] : List α), P i D) (by simp))
  | cons a l ih =>
    have t := ih (fun D e i hi => emit D e i (by simp [hi]))
    have out := t.bind (b:=cost) (q:=fun E => ∀ i ∈ a::l, P i E) (by
      intro D e haveL
      obtain ⟨E,e',c',ha⟩ := emit D e a (by simp)
      refine ⟨E,e',c',?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact ha
      · exact mono e' i (haveL i h))
    simpa [Nat.succ_mul] using out

def Wire (B : Bank n) (f : BitFn n) : Prop := ∃ d, B.Has d f

theorem Wire.extend {B D : Bank n} {f : BitFn n} (h : B.Wire f) (ext : B.Ext D) : D.Wire f :=
  ⟨h.choose,ext h.choose_spec⟩

theorem literal {B : Bank n} (ext : (Bank.empty n).Ext B) (i : Fin n) :
    B.Wire (fun x => x i) := ⟨0,ext (Bank.input i)⟩

theorem constant (B : Bank n) (b : Bool) : B.Grow 1 (fun D => D.Wire (fun _ => b)) :=
  (B.const b).weaken le_rfl (fun _ h => ⟨1,h⟩)

theorem andWire {B : Bank n} {f g : BitFn n} (hf : B.Wire f) (hg : B.Wire g) :
    B.Grow 1 (fun D => D.Wire (fun x => f x && g x)) := by
  obtain ⟨df,hf⟩ := hf
  obtain ⟨dg,hg⟩ := hg
  let d := max df dg
  have w := Bank.meet (hf.raise (le_max_left df dg)) (hg.raise (le_max_right df dg))
  exact w.weaken le_rfl (fun _ h => ⟨d+1,h⟩)

theorem orWire {B : Bank n} {f g : BitFn n} (hf : B.Wire f) (hg : B.Wire g) :
    B.Grow 1 (fun D => D.Wire (fun x => f x || g x)) := by
  obtain ⟨df,hf⟩ := hf
  obtain ⟨dg,hg⟩ := hg
  let d := max df dg
  have w := Bank.join (hf.raise (le_max_left df dg)) (hg.raise (le_max_right df dg))
  exact w.weaken le_rfl (fun _ h => ⟨d+1,h⟩)

theorem collect {A : Type} [Fintype A] (B : Bank n) (cost : ℕ) (P : A → Bank n → Prop)
    (keep : ∀ {B D : Bank n}, B.Ext D → ∀ i, P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i, D.Grow cost (P i)) :
    B.Grow (Fintype.card A * cost) (fun D => ∀ i, P i D) := by
  classical
  simpa using B.collectList (Finset.univ : Finset A).toList cost P keep (fun D e i _ => emit D e i)

end Bank

end PEqualNP.Outside.L_meta_61179_aux

namespace PEqualNP.Outside.L_meta_61179_aux

namespace Bank

variable {n : ℕ}

private theorem goodAllList (B : Bank n) (l : List (BitFn n)) (w : ∀ f ∈ l, B.Wire f) :
    B.Grow (l.length + 1) (fun D => D.Wire (fun x => l.all fun f => f x)) := by
  induction l with
  | nil => simpa using B.constant true
  | cons f l ih =>
    have rest := ih (fun g hg => w g (List.mem_cons_of_mem _ hg))
    have next := rest.bind (b := 1) (fun _ e hRest =>
      andWire ((w f (List.mem_cons_self)).extend e) hRest)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next

noncomputable def all {A : Type} [Fintype A] (f : A → BitFn n) : BitFn n :=
  fun x => (Finset.univ : Finset A).toList.all (fun i => f i x)

theorem all_true {A : Type} [Fintype A] (f : A → BitFn n) (x : Fin n → Bool) :
    all f x = true ↔ ∀ a, f a x = true := by
  classical
  simp [all,List.all_eq_true]

theorem andAll {A : Type} [Fintype A] (B : Bank n) (f : A → BitFn n)
    (w : ∀ a, B.Wire (f a)) :
    B.Grow (Fintype.card A + 1) (fun D => D.Wire (all f)) := by
  classical
  let source := (Finset.univ : Finset A).toList
  have need (g : BitFn n) (hg : g ∈ source.map f) : B.Wire g := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact w i
  have e : (fun x => (source.map f).all fun g => g x) = all f := by
    funext x
    simp [all,source,List.all_map,Function.comp_def]
  rw [← e]
  simpa [source] using goodAllList B (source.map f) need

end Bank
end PEqualNP.Outside.L_meta_61179_aux

namespace PEqualNP.Outside.L_meta_61179_aux

namespace Bank

variable {n : ℕ}

private theorem anyList (B : Bank n) (l : List (BitFn n)) (w : ∀ f ∈ l, B.Wire f) :
    B.Grow (l.length + 1) (fun D => D.Wire (fun x => l.any fun f => f x)) := by
  induction l with
  | nil => simpa using B.constant false
  | cons f l ih =>
    have rest := ih (fun g hg => w g (List.mem_cons_of_mem _ hg))
    have next := rest.bind (b := 1) (fun _ e hRest =>
      orWire ((w f (List.mem_cons_self)).extend e) hRest)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next

noncomputable def any {A : Type} [Fintype A] (f : A → BitFn n) : BitFn n :=
  fun x => (Finset.univ : Finset A).toList.any (fun i => f i x)

theorem any_true {A : Type} [Fintype A] (f : A → BitFn n) (x : Fin n → Bool) :
    any f x = true ↔ ∃ a, f a x = true := by
  classical
  simp [any,List.any_eq_true]

theorem orAll {A : Type} [Fintype A] (B : Bank n) (f : A → BitFn n)
    (w : ∀ a, B.Wire (f a)) :
    B.Grow (Fintype.card A + 1) (fun D => D.Wire (any f)) := by
  classical
  let source := (Finset.univ : Finset A).toList
  have need (g : BitFn n) (hg : g ∈ source.map f) : B.Wire g := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact w i
  have e : (fun x => (source.map f).any fun g => g x) = any f := by
    funext x
    simp [any,source,List.any_map,Function.comp_def]
  rw [← e]
  simpa [source] using anyList B (source.map f) need

end Bank

end PEqualNP.Outside.L_meta_61179_aux

namespace PEqualNP.Outside.L_meta_61179_aux.WallCircuit

open Majority

variable {N : Nat} {I D : Type} [Fintype I] [Fintype D] [DecidableEq I] [Nonempty D]

abbrev Table (N : Nat) (I D : Type) := I → D → I → D → BitFn N

def Reading (r : Table N I D) (x : Fin N → Bool) : Majority.Rel I D :=
  fun i a j b => r i a j b x = true

noncomputable def neighbor (r : Table N I D) (S : Finset I) (k : I) (c : D) (i : I) : BitFn N :=
  if i ∈ S then Bank.any (fun a : D => r k c i a) else fun _ => true

noncomputable def available (r : Table N I D) (S : Finset I) (k : I) (c : D) : BitFn N :=
  fun x => r k c k c x && Bank.all (neighbor r S k c) x

noncomputable def term (r : Table N I D) (S : Finset I) (k : I) (i : I) (a : D) (j : I) (b c : D) : BitFn N :=
  fun x => (available r S k c x && r k c i a x) && r k c j b x

noncomputable def changeTable (r : Table N I D) (S : Finset I) (k : I) : Table N I D :=
  fun i a j b x => r i a j b x && Bank.any (term r S k i a j b) x

noncomputable def isActive (r : Table N I D) (S : Finset I) (k : I) : BitFn N :=
  Bank.any (available r S k)

noncomputable def solve (r : Table N I D) : List I → BitFn N
  | [] => fun _ => true
  | k :: rest => fun x => isActive r rest.toFinset k x && solve (changeTable r rest.toFinset k) rest x

theorem available_spec (r : Table N I D) (S : Finset I) (k : I) (c : D) (x : Fin N → Bool) :
    available r S k c x = true ↔ Active (Reading r x) S k c := by
  simp only [available, Bool.and_eq_true, Bank.all_true, Active, Reading]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    simpa [neighbor, hi, Bank.any_true] using h i
  · intro h i
    by_cases hi : i ∈ S
    · simpa [neighbor, hi, Bank.any_true] using h i hi
    · simp [neighbor, hi]

theorem change_spec (r : Table N I D) (S : Finset I) (k : I) (x : Fin N → Bool) :
    Reading (changeTable r S k) x = Drop (Reading r x) S k := by
  funext i a j b
  apply propext
  simp only [Reading, changeTable, Bool.and_eq_true, Bank.any_true, term, Drop, ← available_spec]
  constructor
  · rintro ⟨h, c, ⟨ha, hi⟩, hj⟩
    exact ⟨h, c, ha, hi, hj⟩
  · rintro ⟨h, c, ha, hi, hj⟩
    exact ⟨h, c, ⟨ha, hi⟩, hj⟩

theorem solve_spec (r : Table N I D) (l : List I) (nl : l.Nodup) {m : Op I D}
    (hm : IsMajority m) (x : Fin N → Bool) (sym : Majority.Symmetric (Reading r x))
    (closed : Preserves m (Reading r x)) :
    solve r l x = true ↔ ∃ h, Satisfies (Reading r x) l.toFinset h := by
  classical
  induction l generalizing r with
  | nil =>
    constructor
    · intro _
      let f : I → D := fun _ => Classical.choice (inferInstance : Nonempty D)
      exact ⟨f, by simp [Satisfies]⟩
    · intro _
      rfl
  | cons k rest ih =>
    have nk : k ∉ rest.toFinset := by simpa using (List.nodup_cons.mp nl).1
    simp only [solve, Bool.and_eq_true, isActive, Bank.any_true, available_spec,
      List.toFinset_cons]
    rw [ih _ (List.nodup_cons.mp nl).2 (by rw [change_spec]; exact drop_symmetric sym)
      (by rw [change_spec]; exact drop_preserved closed), change_spec]
    exact (drop_iff hm closed sym rest.toFinset k nk).symm

def capacity (a b : Nat) : Nat :=
  b * (a * (b+1) + (a+1) + 1) + (a*b)*(a*b)*(b*2+(b+1)+1) + (b+1)

theorem compileAvailable (B : Bank N) (r : Table N I D) (S : Finset I) (k : I) (c : D)
    (old : ∀ i a j b, B.Wire (r i a j b)) :
    B.Grow (Fintype.card I * (Fintype.card D+1) + (Fintype.card I+1) + 1)
      (fun E => E.Wire (available r S k c)) := by
  classical
  have d := B.collect (A:=I) (Fintype.card D+1) (fun i E => E.Wire (neighbor r S k c i))
    (fun e _ h => h.extend e) (by
      intro E e i
      by_cases h : i ∈ S
      · simpa [neighbor,h] using E.orAll (fun a : D => r k c i a)
          (fun a => (old k c i a).extend e)
      · simpa [neighbor,h] using (E.constant true).weaken
          (show 1 ≤ Fintype.card D+1 by omega) (fun _ x => x))
  obtain ⟨E, e, sz, w⟩ := d
  obtain ⟨F, e₂, sz₂, w₂⟩ := E.andAll (neighbor r S k c) w
  obtain ⟨H, e₃, sz₃, w₃⟩ := Bank.andWire ((old k c k c).extend e |>.extend e₂) w₂
  exact ⟨H, fun h => e₃ (e₂ (e h)), by omega, w₃⟩

theorem compileTerm (B : Bank N) {r : Table N I D} {S : Finset I} {k i j : I} {a b c : D}
    (old : ∀ i a j b, B.Wire (r i a j b)) (ready : B.Wire (available r S k c)) :
    B.Grow 2 (fun E => E.Wire (term r S k i a j b c)) := by
  exact (Bank.andWire ready (old k c i a)).bind (fun _ e w =>
    Bank.andWire w ((old k c j b).extend e))

theorem compileChange (B : Bank N) (r : Table N I D) (S : Finset I) (k i j : I) (a b : D)
    (old : ∀ i a j b, B.Wire (r i a j b)) (ready : ∀ c, B.Wire (available r S k c)) :
    B.Grow (Fintype.card D*2+(Fintype.card D+1)+1)
      (fun E => E.Wire (changeTable r S k i a j b)) := by
  classical
  have bank := B.collect (A:=D) 2 (fun c E => E.Wire (term r S k i a j b c))
    (fun e _ h => h.extend e) (fun E e c =>
      compileTerm E (r:=r) (S:=S) (i:=i) (j:=j) (a:=a) (b:=b) (fun i a j b => (old i a j b).extend e) ((ready c).extend e))
  obtain ⟨E, e, sz, w⟩ := bank
  obtain ⟨F, e₂, sz₂, w₂⟩ := E.orAll (term r S k i a j b) w
  obtain ⟨H, e₃, sz₃, w₃⟩ := Bank.andWire ((old i a j b).extend e |>.extend e₂) w₂
  exact ⟨H, fun h => e₃ (e₂ (e h)), by omega, w₃⟩

theorem compileStep (B : Bank N) (r : Table N I D) (S : Finset I) (k : I)
    (old : ∀ i a j b, B.Wire (r i a j b)) :
    B.Grow (capacity (Fintype.card I) (Fintype.card D))
      (fun E => E.Wire (isActive r S k) ∧ ∀ i a j b, E.Wire (changeTable r S k i a j b)) := by
  classical
  have bank := B.collect (A:=D) (Fintype.card I * (Fintype.card D+1) + (Fintype.card I+1) + 1)
    (fun c E => E.Wire (available r S k c)) (fun e _ w => w.extend e)
    (fun E e c => compileAvailable E r S k c (fun i a j b => (old i a j b).extend e))

  obtain ⟨E, ext, bound, ready⟩ := bank
  have table := E.collect (Fintype.card D*2+(Fintype.card D+1)+1)
    (fun z : (I × D) × (I × D) => fun W => W.Wire (changeTable r S k z.1.1 z.1.2 z.2.1 z.2.2))
    (fun step _ w => w.extend step) (fun W e z =>
      compileChange W r S k z.1.1 z.2.1 z.1.2 z.2.2
        (fun i a j b => (old i a j b).extend ext |>.extend e) (fun c => (ready c).extend e))
  obtain ⟨W, ext₂, bound₂, pair⟩ := table
  obtain ⟨F, ext₃, bound₃, act⟩ := W.orAll (available r S k) (fun c => (ready c).extend ext₂)
  refine ⟨F, fun h => ext₃ (ext₂ (ext h)), ?_, act, fun i a j b => (pair ((i,a),(j,b))).extend ext₃⟩
  simp only [capacity, Fintype.card_prod] at bound₂ ⊢
  omega

theorem compileSolve (B : Bank N) (r : Table N I D) (l : List I)
    (old : ∀ i a j b, B.Wire (r i a j b)) :
    B.Grow (l.length*(capacity (Fintype.card I) (Fintype.card D)+1) + 1)
      (fun E => E.Wire (solve r l)) := by
  classical
  induction l generalizing B r with
  | nil => simpa [solve] using B.constant true
  | cons k tail ih =>
    have first := compileStep B r tail.toFinset k old
    have all := first.bind (fun W ext h =>
      (ih W _ h.2).bind (fun _ ext₂ answer => Bank.andWire (h.1.extend ext₂) answer))
    apply all.weaken _ (fun _ h => h)
    simp only [List.length_cons, Nat.succ_mul]
    omega

end PEqualNP.Outside.L_meta_61179_aux.WallCircuit

namespace PEqualNP.Outside.L_meta_61179_aux.Bags

abbrev BagVal (s : Nat) := Fin s → Fin 3

def Local {s b : Nat} (bag : Fin (b+1) → Finset (Fin s)) (R : Fin (b+1) → BagVal s → Prop) :=
  ∀ j g g', (∀ r ∈ bag j, g r = g' r) → R j g → R j g'

def reduce {s b : Nat} (bag : Fin (b+1) → Finset (Fin s)) (par : Fin (b+1) → Fin (b+1))
    (R : Fin (b+1) → BagVal s → Prop) (h j : Fin (b+1)) (g : BagVal s) : Prop :=
  if j = par h then R j g ∧ ∃ v, R h v ∧ ∀ r ∈ bag h ∩ bag (par h), v r = g r
  else R j g

theorem reduce_local {s b} {bag : Fin (b+1) → Finset (Fin s)} (par : Fin (b+1) → Fin (b+1))
    {R} (loc : Local bag R) (h) : Local bag (reduce bag par R h) := by
  intro j g g' eq hj
  unfold reduce at *
  split at hj <;> rename_i test
  · subst j
    rw [if_pos rfl]
    obtain ⟨hr,v,hv,he⟩ := hj
    exact ⟨loc _ _ _ eq hr,v,hv,fun r hr => (he r hr).trans (eq r (Finset.mem_inter.mp hr).2)⟩
  · rw [if_neg test]
    exact loc _ _ _ eq hj

theorem eliminate_iff {s b k : Nat} (bag : Fin (b+1) → Finset (Fin s))
    (par : Fin (b+1) → Fin (b+1)) (h : Fin (b+1)) (hk : h.val=k+1)
    (earlier : 0<h.val → par h < h)
    (carry : ∀ r, 0<h.val → r∈bag h → (∃ j, j<h ∧ r∈bag j) → r∈bag (par h))
    (R : Fin (b+1) → BagVal s → Prop) (loc : Local bag R) :
    (∃ g, ∀ j : Fin (b+1), j.val ≤ k+1 → R j g) ↔
    (∃ g, ∀ j : Fin (b+1), j.val ≤ k → reduce bag par R h j g) := by
  have hp : 0<h.val := by omega
  have prev : (par h).val < h.val := earlier hp
  constructor
  · rintro ⟨g,ok⟩
    refine ⟨g,fun j hj => ?_⟩
    unfold reduce
    split
    · exact ⟨ok j (by omega),g,ok h (by omega),fun _ _ => rfl⟩
    · exact ok j (by omega)
  · rintro ⟨g,ok⟩
    have ph := ok (par h) (by omega)
    rw [reduce,if_pos rfl] at ph
    obtain ⟨_,v,hv,sep⟩ := ph
    let g' : BagVal s := fun r => if r∈bag h then v r else g r
    refine ⟨g',fun j hj => ?_⟩
    by_cases eq : j=h
    · subst j
      exact loc h v g' (fun r hr => by simp [g',hr]) hv
    · have prior : j.val < h.val := by
        have ne : j.val ≠ h.val := fun e => eq (Fin.ext e)
        omega
      have old := ok j (by omega)
      have good : R j g := by
        unfold reduce at old
        split at old
        · exact old.1
        · exact old
      apply loc j g g' _ good
      intro r hr
      by_cases mem : r∈bag h
      · have shared := carry r hp mem ⟨j,prior,hr⟩
        simpa [g',mem] using (sep r (Finset.mem_inter.mpr ⟨mem,shared⟩)).symm
      · simp [g',mem]

end PEqualNP.Outside.L_meta_61179_aux.Bags

namespace PEqualNP.Outside.L_meta_61179_aux.LocalRows

open Finset

variable {N : ℕ} {S : Type} [Fintype S] [DecidableEq S]

abbrev Val (S : Type) := S → Fin 3
abbrev Row (T : Finset S) := (↑T : Type) → Fin 3
def restrict (T : Finset S) (g : Val S) : Row T := fun r => g r.val
def liftRow (T : Finset S) (a : Row T) : Val S := fun r => if h : r∈T then a ⟨r,h⟩ else 0
def key (T D : Finset S) (a : Row T) : Row (T∩D) :=
  fun r => a ⟨r.val,(Finset.mem_inter.mp r.property).1⟩

theorem card_rows (T : Finset S) : Fintype.card (Row T)=3^T.card := by simp [Row]

theorem lift_on {T : Finset S} {r : S} (hr : r∈T) (a : Row T) :
    liftRow T a r=a ⟨r,hr⟩ := by simp [liftRow,hr]

noncomputable def bin (T D : Finset S) (R : Val S → BitFn N) (s : Row (T∩D)) : BitFn N :=
  Bank.any (fun a : {v : Row T // key T D v=s} => R (liftRow T a.val))

theorem bin_true (T D : Finset S) (R : Val S → BitFn N)
    (locality : ∀ g f : Val S, (∀ r∈T,g r=f r) → R g=R f)
    (g : Val S) (x : Fin N → Bool) :
    bin T D R (restrict (T∩D) g) x=true ↔
      ∃ f : Val S, R f x=true ∧ ∀ r∈T∩D, f r=g r := by
  rw [bin,Bank.any_true]
  constructor
  · rintro ⟨⟨a,agree⟩,win⟩
    refine ⟨liftRow T a,win,fun r hr => ?_⟩
    rw [lift_on (Finset.mem_inter.mp hr).1]
    exact congrFun agree ⟨r,hr⟩
  · rintro ⟨f,win,h⟩
    let a := restrict T f
    have agrees : key T D a=restrict (T∩D) g := funext fun r => h r r.property
    refine ⟨⟨a,agrees⟩,?_⟩
    have eq := locality (liftRow T a) f (fun r hr => lift_on hr a)
    simpa only [eq] using win

theorem collectListCost {A : Type} (B : Bank N) (l : List A) (cost : A → ℕ)
    (P : A → Bank N → Prop)
    (mono : ∀ {B D : Bank N}, B.Ext D → ∀ i, P i B → P i D)
    (emit : ∀ D : Bank N, B.Ext D → ∀ i ∈ l,D.Grow (cost i) (P i)) :
    B.Grow (l.map cost).sum (fun D => ∀ i∈l,P i D) := by
  induction l with
  | nil => simpa using (Bank.Grow.pure B (p:=fun D => ∀ i∈([] : List A),P i D) (by simp))
  | cons a l ih =>
    have t := ih (fun D e i hi => emit D e i (by simp [hi]))
    have out := t.bind (b:=cost a) (q:=fun E => ∀ i ∈ a::l,P i E) (by
      intro D e held
      obtain ⟨F,next,costF,ha⟩ := emit D e a (by simp)
      refine ⟨F,next,costF,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|mem
      · exact ha
      · exact mono next i (held i mem))
    simpa [Nat.add_comm] using out

theorem collectCost {A : Type} [Fintype A] (B : Bank N) (cost : A → ℕ)
    (P : A → Bank N → Prop)
    (mono : ∀ {B D : Bank N}, B.Ext D → ∀ i, P i B → P i D)
    (emit : ∀ D : Bank N, B.Ext D → ∀ i,D.Grow (cost i) (P i)) :
    B.Grow (∑ a,cost a) (fun D => ∀ i,P i D) := by
  classical
  simpa using collectListCost B (Finset.univ : Finset A).toList cost P mono
    (fun D e i _ => emit D e i)

theorem compileBins (T D : Finset S) (R : Val S → BitFn N)
    (B : Bank N) (w : ∀ g,B.Wire (R g)) :
    B.Grow (3^T.card+3^(T∩D).card) (fun F => ∀ s,F.Wire (bin T D R s)) := by
  classical
  let fiber (s : Row (T∩D)) := {a : Row T // key T D a=s}
  have count : (∑ s : Row (T∩D),Fintype.card (fiber s))=Fintype.card (Row T) := by
    rw [←Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (key T D))
  have cost : (∑ s : Row (T∩D),(Fintype.card (fiber s)+1))=3^T.card+3^(T∩D).card := by
    rw [Finset.sum_add_distrib,count,card_rows]; simp [card_rows]
  rw [←cost]
  apply collectCost B (fun s => Fintype.card (fiber s)+1) (fun s F => F.Wire (bin T D R s))
  · exact fun e _ h => h.extend e
  · intro F e s
    exact Bank.orAll F (fun a : fiber s => R (liftRow T a.val)) (fun a => (w _).extend e)

theorem compileLocal (T : Finset S) (R : Val S → BitFn N)
    (loc : ∀ f g, (∀ r∈T,f r=g r) → R f=R g)
    (B : Bank N) (cost : ℕ) (build : ∀ F : Bank N,B.Ext F → ∀ g,F.Grow cost (fun H => H.Wire (R g))) :
    B.Grow (3^T.card*cost) (fun F => ∀ g,F.Wire (R g)) := by
  rw [←card_rows T]
  have h := Bank.collect (A:=Row T) B cost (fun a F => F.Wire (R (liftRow T a)))
    (fun e _ h => h.extend e) (fun F e a => build F e _)
  exact h.weaken le_rfl (fun F wires g => by
    have eq : R (liftRow T (restrict T g))=R g := loc _ _ (fun r hr => lift_on hr _)
    simpa only [eq] using wires (restrict T g))

end PEqualNP.Outside.L_meta_61179_aux.LocalRows

namespace PEqualNP.Outside.L_meta_61179_aux.LocalRows

open Finset
variable {s b N : ℕ}
abbrev Node (b : ℕ) := Fin (b+1)
abbrev Rows (s b N : ℕ) := Node b → Val (Fin s) → BitFn N
def locality (bag : Node b → Finset (Fin s)) (R : Rows s b N) : Prop :=
  ∀ j f g,(∀ r∈bag j,f r=g r) → R j f=R j g
def weight (bag : Node b → Finset (Fin s)) : ℕ := ∑ j,3^(bag j).card
theorem row_le (bag : Node b → Finset (Fin s)) (j : Node b) : 3^(bag j).card ≤ weight bag :=
  Finset.single_le_sum (f:=fun i => 3^(bag i).card) (fun _ _ => Nat.zero_le _) (mem_univ j)

noncomputable def next (bag : Node b → Finset (Fin s)) (par : Node b → Node b)
    (R : Rows s b N) (h j : Node b) (g : Val (Fin s)) : BitFn N :=
  if j=par h then fun x => R j g x && bin (bag h) (bag j) (R h) (restrict (bag h∩bag j) g) x
  else R j g

theorem next_local (bag : Node b → Finset (Fin s)) (par : Node b → Node b)
    (R : Rows s b N) (h : Node b) (loc : locality bag R) : locality bag (next bag par R h) := by
  intro j f g eq
  unfold next
  split_ifs
  · have agree : restrict (bag h∩bag j) f=restrict (bag h∩bag j) g :=
      funext fun r => eq r (Finset.mem_inter.mp r.property).2
    rw [agree,loc j f g eq]
  · exact loc j f g eq

theorem next_spec (bag : Node b → Finset (Fin s)) (par : Node b → Node b)
    (R : Rows s b N) (h j : Node b) (g : Val (Fin s)) (x : Fin N→Bool) (loc : locality bag R) :
    next bag par R h j g x=true ↔ Bags.reduce bag par (fun j g => R j g x=true) h j g := by
  by_cases eq : j=par h
  · subst j
    simp only [next,ite_true,Bool.and_eq_true,Bags.reduce]
    rw [bin_true _ _ _ (loc h)]
  · simp [next,Bags.reduce,eq]

theorem compileNext (bag : Node b → Finset (Fin s)) (par : Node b → Node b)
    (R : Rows s b N) (h : Node b) (loc : locality bag R) (B : Bank N) (old : ∀ j g,B.Wire (R j g)) :
    B.Grow (3*weight bag) (fun F => ∀ j g,F.Wire (next bag par R h j g)) := by
  classical
  let t := par h
  have bins := compileBins (bag h) (bag t) (R h) B (old h)
  have all := bins.bind (b:=3^(bag t).card*1) (q:=fun F => ∀ j g,F.Wire (next bag par R h j g)) (by
    intro E ext wb
    have parent := compileLocal (bag t) (next bag par R h t) (next_local bag par R h loc t) E 1
      (fun D e g => by
        simp only [next,t,ite_true]
        exact Bank.andWire ((old _ _).extend ext |>.extend e) ((wb _).extend e))
    obtain ⟨F,ef,cost,hp⟩ := parent
    refine ⟨F,ef,cost,fun j g => ?_⟩
    by_cases eq : j=t
    · subst j; exact hp g
    · have neq : j≠par h := eq
      simpa only [next,if_neg neq] using ((old j g).extend ext |>.extend ef))
  have small : 3^(bag h∩bag t).card ≤ 3^(bag h).card :=
    Nat.pow_le_pow_right (by decide) (Finset.card_le_card Finset.inter_subset_left)
  exact all.weaken (by have := row_le bag h;have := row_le bag t;omega) (fun _ w => w)

theorem compileTree (bag : Node b → Finset (Fin s)) (par : Node b → Node b)
    (early : ∀ h,0<h.val → par h<h)
    (carry : ∀ h r,0<h.val → r∈bag h → (∃ j,j<h∧r∈bag j) → r∈bag (par h))
    (k : ℕ) (hk : k≤b) (R : Rows s b N) (loc : locality bag R) (B : Bank N) (old : ∀ j g,B.Wire (R j g)) :
    ∃ f : BitFn N, B.Grow (k*(3*weight bag)+(weight bag+1)) (fun F => F.Wire f) ∧
      ∀ x, f x=true ↔ ∃ g,∀ j : Node b,j.val≤k → R j g x=true := by
  classical
  induction k generalizing R B with
  | zero =>
    let T := bag 0
    let f := Bank.any (fun a : Row T => R 0 (liftRow T a))
    have bank := B.orAll (fun a : Row T => R 0 (liftRow T a)) (fun a => old _ _)
    refine ⟨f,bank.weaken (by simpa only [card_rows,Nat.zero_mul,zero_add] using Nat.add_le_add_right (row_le bag 0) 1) (fun _ h => h),?_⟩
    intro x
    rw [show f x=true ↔ _ from Bank.any_true _ _]
    constructor
    · rintro ⟨a,win⟩
      refine ⟨liftRow T a,fun j hj => ?_⟩
      have eq : j=0 := Fin.ext (by simpa using hj)
      rwa [eq]
    · rintro ⟨g,win⟩
      have eq := loc 0 (liftRow T (restrict T g)) g (fun r hr => lift_on hr _)
      exact ⟨restrict T g,eq ▸ win 0 (by simp)⟩
  | succ k ih =>
    let h : Node b := ⟨k+1,by omega⟩
    have first := compileNext bag par R h loc B old
    obtain ⟨D,ext,sz,wires⟩ := first
    obtain ⟨f,second,spec⟩ := ih (by omega) (next bag par R h) (next_local bag par R h loc) D wires
    obtain ⟨F,step,sz₂,w⟩ := second
    refine ⟨f,⟨F,fun a => step (ext a),by rw [Nat.succ_mul];omega,w⟩,?_⟩
    intro x
    rw [spec]
    have ploc : Bags.Local bag (fun j g => R j g x=true) := fun j g g' eq hit => by
      change R j g' x=true
      rwa [←loc j g g' eq]
    have elim := Bags.eliminate_iff bag par h rfl (early h) (carry h) _ ploc
    simpa only [next_spec bag par R h _ _ x loc] using elim.symm

end PEqualNP.Outside.L_meta_61179_aux.LocalRows

namespace PEqualNP.Outside.L_meta_61179_aux.Grouped

open Finset Majority WallCircuit LocalRows
variable {s p j c b N : ℕ}
abbrev Pt (s p : ℕ) := Fin s ⊕ Fin p
abbrev D (j : ℕ) := Fin (j+3)
abbrev Unary (s p j N : ℕ) := Pt s p → D j → BitFn N
abbrev Binary (s p j N : ℕ) := Pt s p → D j → Pt s p → D j → BitFn N
abbrev Fit (s p j : ℕ) := Pt s p → D j → Prop
def label (j : ℕ) (a : Fin 3) : D j := Fin.ofNat (j+3) a.val
structure Layout (s p c b : ℕ) where
  grp : Fin p → Fin c
  place : Fin c → Node b
  bag : Node b → Finset (Fin s)

noncomputable def domain (U : Unary s p j N) (Q : Binary s p j N)
    (g : Val (Fin s)) (x : Fin p) (a : D j) : BitFn N :=
  fun v => U (.inr x) a v && Bank.all (fun r : Fin s => Q (.inr x) a (.inl r) (label j (g r))) v

noncomputable def table (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N)
    (F : Fit s p j) (g : Val (Fin s)) (k : Fin c) : Table N (Fin p) (D j) := by
  classical
  exact fun x a y z => if L.grp x=k ∧ L.grp y=k then
    if F (.inr x) a ∧ F (.inr y) z then
      fun v => domain U Q g x a v && domain U Q g y z v && Q (.inr x) a (.inr y) z v
    else fun _ => false
  else fun _ => true

noncomputable def atSel (U : Unary s p j N) (F : Fit s p j) (g : Val (Fin s)) (r : Fin s) : BitFn N := by
  classical
  exact if F (.inl r) (label j (g r)) then U (.inl r) (label j (g r)) else fun _ => false

noncomputable def rowRaw (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N)
    (F : Fit s p j) (h : Node b) (g : Val (Fin s)) : BitFn N :=
  fun v => Bank.all (fun r : ↥(L.bag h) => atSel U F g r) v &&
    Bank.all (fun x : ↥(L.bag h) × ↥(L.bag h) => Q (.inl x.1.val) (label j (g x.1))
      (.inl x.2.val) (label j (g x.2))) v &&
    Bank.all (fun k : Fin c => if L.place k=h then solve (table L U Q F g k) (List.finRange p)
      else fun _ => true) v

noncomputable def rows (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N)
    (F : Fit s p j) : Rows s b N :=
  fun h g => rowRaw L U Q F h (liftRow (L.bag h) (LocalRows.restrict (L.bag h) g))

theorem rows_local (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N) (F : Fit s p j) :
    locality L.bag (rows L U Q F) := by
  intro h f g same
  have re : LocalRows.restrict (L.bag h) f=LocalRows.restrict (L.bag h) g := funext fun r => same r r.property
  simp only [rows,re]

def AT (U : Unary s p j N) (Q : Binary s p j N) (v : Fin N → Bool) (g : Val (Fin s))
    (x : Fin p) (a : D j) : Prop :=
  U (.inr x) a v=true ∧ ∀ r,Q (.inr x) a (.inl r) (label j (g r)) v=true

theorem domain_true (U : Unary s p j N) (Q : Binary s p j N) (v : Fin N → Bool)
    (g : Val (Fin s)) (x : Fin p) (a : D j) : domain U Q g x a v=true ↔ AT U Q v g x a := by
  simp only [domain,AT,Bool.and_eq_true,Bank.all_true]

def InputRel (U : Unary s p j N) (Q : Binary s p j N) (v : Fin N → Bool) (g : Val (Fin s)) :
    Majority.Rel (Fin p) (D j) := fun x a y z => AT U Q v g x a ∧ AT U Q v g y z ∧ Q (.inr x) a (.inr y) z v=true

theorem table_true (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N) (F : Fit s p j)
    (v : Fin N → Bool) (g : Val (Fin s)) (k : Fin c) (x y : Fin p) (a z : D j) :
    table L U Q F g k x a y z v=true ↔ (L.grp x=k → L.grp y=k →
      F (.inr x) a ∧ F (.inr y) z ∧ InputRel U Q v g x a y z) := by
  classical
  by_cases hx : L.grp x=k <;> by_cases hy : L.grp y=k <;> simp [table,hx,hy]
  split_ifs <;> simp_all [InputRel,domain_true,and_assoc]

theorem group_spec (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N) (F : Fit s p j)
    (v : Fin N → Bool) (g : Val (Fin s)) (k : Fin c)
    (sym : ∀ x a y z, Q x a y z v=true ↔ Q y z x a v=true)
    (m : Op (Fin p) (D j)) (maj : IsMajority m)
    (pres : ∀ x y, L.grp x=L.grp y → ∀ a b c u z f, InputRel U Q v g x a y u →
      InputRel U Q v g x b y z → InputRel U Q v g x c y f → InputRel U Q v g x (m x a b c) y (m y u z f))
    (fit : ∀ x a b c, F (.inr x) a → F (.inr x) b → F (.inr x) c → F (.inr x) (m x a b c)) :
    solve (table L U Q F g k) (List.finRange p) v=true ↔
      ∃ t : Fin p → D j, (∀ x,L.grp x=k → F (.inr x) (t x) ∧ AT U Q v g x (t x)) ∧
        ∀ x y,L.grp x=k → L.grp y=k → Q (.inr x) (t x) (.inr y) (t y) v=true := by
  let r := table L U Q F g k
  have ts (x a y z) : Reading r v x a y z ↔ _ := table_true L U Q F v g k x y a z
  have swap : Majority.Symmetric (Reading r v) := by
    have flip (x a y z) : Reading r v x a y z → Reading r v y z x a := by
      intro h
      apply (ts _ _ _ _).mpr
      intro hy hx
      obtain ⟨fx,fy,ax,ay,q⟩ := (ts _ _ _ _).mp h hx hy
      exact ⟨fy,fx,ay,ax,(sym _ _ _ _).mp q⟩
    exact fun x a y z => ⟨flip x a y z,flip y z x a⟩
  have op : Preserves m (Reading r v) := by
    intro x y a b c u z f ha hb hc
    apply (ts _ _ _ _).mpr
    intro hx hy
    obtain ⟨fa,fu,qa⟩ := (ts _ _ _ _).mp ha hx hy
    obtain ⟨fb,fz,qb⟩ := (ts _ _ _ _).mp hb hx hy
    obtain ⟨fc,ff,qc⟩ := (ts _ _ _ _).mp hc hx hy
    exact ⟨fit x _ _ _ fa fb fc,fit y _ _ _ fu fz ff,pres x y (hx.trans hy.symm) _ _ _ _ _ _ qa qb qc⟩
  rw [solve_spec r _ (List.nodup_finRange _) maj _ swap op]
  simp only [Satisfies,List.mem_toFinset,List.mem_finRange,true_implies]
  constructor
  · rintro ⟨t,ok⟩
    refine ⟨t,fun x hx => ?_,fun x y hx hy => ?_⟩
    · obtain ⟨fx,_,ax,_,_⟩ := (ts _ _ _ _).mp (ok x x) hx hx
      exact ⟨fx,ax⟩
    · exact ((ts _ _ _ _).mp (ok x y) hx hy).2.2.2.2
  · rintro ⟨t,w,q⟩
    exact ⟨t,fun x y => (ts _ _ _ _).mpr fun hx hy =>
      ⟨(w x hx).1,(w y hy).1,(w x hx).2,(w y hy).2,q x y hx hy⟩⟩

end PEqualNP.Outside.L_meta_61179_aux.Grouped

namespace PEqualNP.Outside.L_meta_61179_aux.Grouped
open Finset Majority WallCircuit LocalRows
variable {s p j c b N : ℕ}

def compatible (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N) (F : Fit s p j)
    (v : Fin N→Bool) (g : Val (Fin s)) (t : Fin p→D j) : Prop :=
  (∀ r,U (.inl r) (label j (g r)) v=true ∧ F (.inl r) (label j (g r))) ∧
  (∀ r u,Q (.inl r) (label j (g r)) (.inl u) (label j (g u)) v=true) ∧
  (∀ x,F (.inr x) (t x) ∧ AT U Q v g x (t x)) ∧
  ∀ x y,Q (.inr x) (t x) (.inr y) (t y) v=true

def GroupOK (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N) (F : Fit s p j)
    (v : Fin N→Bool) (g : Val (Fin s)) (k : Fin c) : Prop :=
  ∃ t : Fin p → D j, (∀ x,L.grp x=k → F (.inr x) (t x) ∧ AT U Q v g x (t x)) ∧
    ∀ x y,L.grp x=k → L.grp y=k → Q (.inr x) (t x) (.inr y) (t y) v=true

theorem rowRaw_true (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N) (F : Fit s p j)
    (v : Fin N→Bool) (g : Val (Fin s)) (h : Node b)
    (groups : ∀ k, solve (table L U Q F g k) (List.finRange p) v=true ↔ GroupOK L U Q F v g k) :
    rowRaw L U Q F h g v=true ↔
      (∀ r∈L.bag h,U (.inl r) (label j (g r)) v=true ∧ F (.inl r) (label j (g r))) ∧
      (∀ r∈L.bag h,∀ u∈L.bag h,Q (.inl r) (label j (g r)) (.inl u) (label j (g u)) v=true) ∧
      ∀ k,L.place k=h → GroupOK L U Q F v g k := by
  classical
  have sel (r : Fin s) : atSel U F g r v=true ↔ U (.inl r) (label j (g r)) v=true ∧ F (.inl r) (label j (g r)) := by
    by_cases e : F (.inl r) (label j (g r)) <;> simp [atSel,e]
  simp only [rowRaw,Bool.and_eq_true,Bank.all_true,sel]
  constructor
  · rintro ⟨⟨a,pair⟩,all⟩
    refine ⟨fun r hr => a ⟨r,hr⟩,fun r hr u hu => pair (⟨r,hr⟩,⟨u,hu⟩),?_⟩
    intro k h
    exact (groups k).mp (by simpa [h] using all k)
  · rintro ⟨a,pair,all⟩
    refine ⟨⟨fun r => a r r.property,fun t => pair t.1 t.1.property t.2 t.2.property⟩,fun k => ?_⟩
    by_cases h : L.place k=h
    · simpa [h] using (groups k).mpr (all k h)
    · simp [h]

theorem glue_groups (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N) (F : Fit s p j)
    (v : Fin N→Bool) (g : Val (Fin s))
    (cover : ∀ r,∃ h,r∈L.bag h)
    (cross : ∀ x y,L.grp x≠L.grp y → ∀ a z,Q (.inr x) a (.inr y) z v=true)
    (unseen : ∀ x r,r∉L.bag (L.place (L.grp x)) → ∀ a z,Q (.inr x) a (.inl r) z v=true)
    (apart : ∀ r u,(¬∃ h,r∈L.bag h ∧ u∈L.bag h) → ∀ a z,Q (.inl r) a (.inl u) z v=true)
    (groups : ∀ g k, solve (table L U Q F g k) (List.finRange p) v=true ↔ GroupOK L U Q F v g k) :
    (∀ h,rows L U Q F h g v=true) ↔ ∃ t,compatible L U Q F v g t := by
  classical
  let gAt (h) := liftRow (L.bag h) (LocalRows.restrict (L.bag h) g)
  have on {h r} (hr : r∈L.bag h) : gAt h r=g r := lift_on hr _
  have atEquiv {h x a} (hx : L.place (L.grp x)=h) : AT U Q v (gAt h) x a ↔ AT U Q v g x a := by
    have move (r : Fin s) : Q (.inr x) a (.inl r) (label j (gAt h r)) v=true ↔
        Q (.inr x) a (.inl r) (label j (g r)) v=true := by
      by_cases e : r∈L.bag h
      · rw [on e]
      · exact iff_of_true (unseen x r (by rwa [hx]) _ _) (unseen x r (by rwa [hx]) _ _)
    exact and_congr_right fun _ => forall_congr' move
  have atGroup (h k) (ph : L.place k=h) : GroupOK L U Q F v (gAt h) k ↔ GroupOK L U Q F v g k := by
    unfold GroupOK
    apply exists_congr
    intro t
    apply and_congr_left
    intro _
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    exact and_congr_right fun _ => atEquiv ((congrArg L.place hx).trans ph)
  constructor
  · intro won
    have localWin (h) := (rowRaw_true L U Q F v (gAt h) h (groups _)).mp (won h)
    have parts (k) := (atGroup (L.place k) k rfl).mp ((localWin _).2.2 k rfl)
    choose t pu pq using parts
    refine ⟨fun x => t (L.grp x) x,?_,?_,fun x => pu (L.grp x) x rfl,?_⟩
    · intro r
      obtain ⟨h,hr⟩ := cover r
      simpa only [on hr] using (localWin h).1 r hr
    · intro r u
      by_cases common : ∃ h,r∈L.bag h ∧ u∈L.bag h
      · obtain ⟨h,hr,hu⟩ := common
        simpa only [on hr,on hu] using (localWin h).2.1 r hr u hu
      · exact apart _ _ common _ _
    · intro x y
      by_cases eq : L.grp x=L.grp y
      · simpa only [eq] using pq (L.grp y) x y eq rfl
      · exact cross _ _ eq _ _
  · rintro ⟨t,us,ss,up,xx⟩ h
    apply (rowRaw_true L U Q F v (gAt h) h (groups _)).mpr
    refine ⟨fun r hr => ?_,fun r hr u hu => ?_,fun k ph => (atGroup h k ph).mpr ?_⟩
    · simpa only [on hr] using us r
    · simpa only [on hr,on hu] using ss r u
    · exact ⟨t,fun x _ => up x,fun x y _ _ => xx x y⟩

end PEqualNP.Outside.L_meta_61179_aux.Grouped

namespace PEqualNP.Outside.L_meta_61179_aux.Grouped

open Finset Majority WallCircuit LocalRows
variable {s p j c b N : ℕ}

def entryCost (s : ℕ) := 2*(s+2)+2
def groupCost (s p j : ℕ) :=
  ((p*(j+3))*(p*(j+3)))*entryCost s + (p*(capacity p (j+3)+1)+1)
def bagCost (s p j c : ℕ) :=
  s+(s+1)+(s*s+1)+c*groupCost s p j+(c+1)+2

theorem domainWire (U : Unary s p j N) (Q : Binary s p j N) (g : Val (Fin s)) (x : Fin p) (a : D j)
    (B : Bank N) (wu : ∀ i z,B.Wire (U i z)) (wq : ∀ i z j t,B.Wire (Q i z j t)) :
    B.Grow (s+2) (fun E => E.Wire (domain U Q g x a)) := by
  obtain ⟨E,e,ce,w⟩ := B.andAll (fun r : Fin s => Q (.inr x) a (.inl r) (label j (g r))) (fun r => wq ..)
  obtain ⟨F,step,cf,res⟩ := Bank.andWire ((wu (.inr x) a).extend e) w
  refine ⟨F,fun a => step (e a),?_,?_⟩
  · simp only [Fintype.card_fin] at ce
    omega
  · exact res

theorem tableWire (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N) (F : Fit s p j)
    (g : Val (Fin s)) (k : Fin c) (x y : Fin p) (a z : D j) (B : Bank N)
    (wu : ∀ i u,B.Wire (U i u)) (wq : ∀ i r j t,B.Wire (Q i r j t)) :
    B.Grow (entryCost s) (fun E => E.Wire (table L U Q F g k x a y z)) := by
  classical
  unfold table
  split_ifs
  · obtain ⟨E,e,ce,w⟩ := domainWire U Q g x a B wu wq
    obtain ⟨H,h,ch,v⟩ := domainWire U Q g y z E (fun i t => (wu i t).extend e) (fun i a j b => (wq i a j b).extend e)
    obtain ⟨D,d,cd,pair⟩ := Bank.andWire (w.extend h) v
    obtain ⟨T,t,ct,res⟩ := Bank.andWire pair ((((wq _ _ _ _).extend e).extend h).extend d)
    exact ⟨T,fun w => t (d (h (e w))),by unfold entryCost;omega,res⟩
  all_goals exact (B.constant _).weaken (by unfold entryCost;omega) (fun _ w => w)

theorem groupWire (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N) (F : Fit s p j)
    (g : Val (Fin s)) (k : Fin c) (B : Bank N)
    (wu : ∀ i z,B.Wire (U i z)) (wq : ∀ i z j t,B.Wire (Q i z j t)) :
    B.Grow (groupCost s p j) (fun E => E.Wire (solve (table L U Q F g k) (List.finRange p))) := by
  let r := table L U Q F g k
  let A := (Fin p × D j) × (Fin p × D j)
  have first := B.collect (A:=A) (entryCost s) (fun q E => E.Wire (r q.1.1 q.1.2 q.2.1 q.2.2))
    (fun e _ w => w.extend e) (fun E e q => tableWire L U Q F g k _ _ _ _ E
      (fun i a => (wu i a).extend e) (fun i a j z => (wq i a j z).extend e))
  have both := first.bind (fun E _ wires => compileSolve E r (List.finRange p) (fun x a y z => wires ((x,a),(y,z))))
  simpa only [A,D,groupCost,Fintype.card_prod,Fintype.card_fin,List.length_finRange] using both

theorem rawWire (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N) (F : Fit s p j)
    (h : Node b) (g : Val (Fin s)) (B : Bank N)
    (wu : ∀ i z,B.Wire (U i z)) (wq : ∀ i z j t,B.Wire (Q i z j t)) :
    B.Grow (bagCost s p j c) (fun E => E.Wire (rowRaw L U Q F h g)) := by
  classical
  let T := L.bag h
  have hc : T.card≤s := by simpa using Finset.card_le_univ T
  have single := B.collect (A:=↥T) 1 (fun r E => E.Wire (atSel U F g r)) (fun e _ w => w.extend e)
    (fun E e r => by
      unfold atSel; split_ifs
      · exact (Bank.Grow.pure E ((wu _ _).extend e)).weaken (by decide) (fun _ w => w)
      · exact E.constant false)
  obtain ⟨E,e,ce,ws⟩ := single
  obtain ⟨H,h1,c1,us⟩ := E.andAll (fun r : ↥T => atSel U F g r) ws
  obtain ⟨I,h2,c2,ps⟩ := H.andAll (fun t : ↥T×↥T =>
    Q (.inl t.1.val) (label j (g t.1)) (.inl t.2.val) (label j (g t.2)))
    (fun t => ((wq _ _ _ _).extend e).extend h1)
  let group (k : Fin c) : BitFn N := if L.place k=h then solve (table L U Q F g k) (List.finRange p) else fun _ => true
  have gs := I.collect (A:=Fin c) (groupCost s p j) (fun k E => E.Wire (group k)) (fun e _ w => w.extend e)
    (fun E e2 k => by
      dsimp only [group];split_ifs
      · exact groupWire L U Q F g k E (fun i a => (((wu i a).extend e |>.extend h1).extend h2).extend e2)
          (fun i a j z => (((wq i a j z).extend e |>.extend h1).extend h2).extend e2)
      · exact (E.constant true).weaken (by unfold groupCost;omega) (fun _ w => w))
  obtain ⟨V,h3,c3,wgs⟩ := gs
  obtain ⟨W,h4,c4,win⟩ := V.andAll group wgs
  obtain ⟨Y,h5,c5,part⟩ := Bank.andWire (((us.extend h2).extend h3).extend h4) ((ps.extend h3).extend h4)
  obtain ⟨Z,h6,c6,res⟩ := Bank.andWire part (win.extend h5)
  refine ⟨Z,fun a => h6 (h5 (h4 (h3 (h2 (h1 (e a)))))),?_,res⟩
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,mul_one] at ce c1 c2 c3 c4
  have pairBound := Nat.mul_le_mul hc hc
  unfold bagCost
  omega

theorem allRowsWire (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N) (F : Fit s p j)
    (B : Bank N) (wu : ∀ i z,B.Wire (U i z)) (wq : ∀ i z j t,B.Wire (Q i z j t)) :
    B.Grow (weight L.bag*bagCost s p j c) (fun E => ∀ h g,E.Wire (rows L U Q F h g)) := by
  classical
  rw [weight,Finset.sum_mul]
  apply collectCost B (fun h => 3^(L.bag h).card*bagCost s p j c) (fun h E => ∀ g,E.Wire (rows L U Q F h g))
  · exact fun e _ w g => (w g).extend e
  · intro E e h
    apply compileLocal _ _ (rows_local L U Q F h)
    intro H step g
    exact rawWire L U Q F h _ H (fun i a => ((wu i a).extend e).extend step)
      (fun i a j z => ((wq i a j z).extend e).extend step)

end PEqualNP.Outside.L_meta_61179_aux.Grouped

namespace PEqualNP.Outside.L_meta_61179_aux.Grouped

open Finset Majority WallCircuit LocalRows
variable {s p j c b N : ℕ}
abbrev Pos (s p j : ℕ) := Pt s p × D j
abbrev Query (s p j : ℕ) := Option (Pos s p j × Pos s p j)

def fits (z : Query s p j) (i : Pt s p) (a : D j) : Prop :=
  match z with
  | none => True
  | some ((i₁,a₁),(i₂,a₂)) => (i=i₁ → a=a₁) ∧ (i=i₂ → a=a₂)

def answers (z : Query s p j) (h : Pt s p → D j) : Prop :=
  match z with
  | none => True
  | some ((i,a),(j,b)) => h i=a ∧ h j=b

theorem fits_all (z : Query s p j) (h : Pt s p → D j) : (∀ i,fits z i (h i)) ↔ answers z h := by
  rcases z with _ | ⟨⟨i,a⟩,k,t⟩
  · simp [fits,answers]
  · constructor
    · intro all; exact ⟨(all i).1 rfl,(all k).2 rfl⟩
    · rintro ⟨x,y⟩ u; exact ⟨fun e => e ▸ x,fun e => e ▸ y⟩

theorem fits_major (z : Query s p j) (m : Op (Fin p) (D j)) (maj : IsMajority m)
    (i : Fin p) (a b c : D j) :
    fits z (.inr i) a → fits z (.inr i) b → fits z (.inr i) c → fits z (.inr i) (m i a b c) := by
  rcases z with _ | ⟨⟨k,u⟩,v,t⟩
  · simp [fits]
  · intro ha hb hc
    constructor
    · intro eq; rw [ha.1 eq,hb.1 eq]; exact (maj i u c).1
    · intro eq; rw [ha.2 eq,hb.2 eq]; exact (maj i t c).1

def assignment (g : Val (Fin s)) (t : Fin p→D j) : Pt s p→D j := Sum.elim (label j ∘ g) t

theorem conditions (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N) (z : Query s p j)
    (v : Fin N→Bool) (g : Val (Fin s)) (t : Fin p→D j)
    (sym : ∀ i a j z,Q i a j z v=true ↔ Q j z i a v=true) :
    compatible L U Q (fits z) v g t ↔
      (∀ i,U i (assignment g t i) v=true) ∧ (∀ i j,Q i (assignment g t i) j (assignment g t j) v=true) ∧
      answers z (assignment g t) := by
  constructor
  · rintro ⟨us,ss,up,xx⟩
    refine ⟨fun i => ?_,fun i j => ?_,(fits_all _ _).mp fun i => ?_⟩
    · cases i with
      | inl r => exact (us r).1
      | inr x => exact (up x).2.1
    · cases i with
      | inl r =>
        cases j with
        | inl k => exact ss r k
        | inr y => exact (sym _ _ _ _).mp ((up y).2.2 r)
      | inr x =>
        cases j with
        | inl k => exact (up x).2.2 k
        | inr y => exact xx x y
    · cases i with
      | inl r => exact (us r).2
      | inr x => exact (up x).1
  · rintro ⟨u,pair,fit⟩
    have f := (fits_all _ _).mpr fit
    exact ⟨fun r => ⟨u (.inl r),f (.inl r)⟩,fun r k => pair (.inl r) (.inl k),
      fun x => ⟨f (.inr x),u (.inr x),fun r => pair (.inr x) (.inl r)⟩,fun x y => pair (.inr x) (.inr y)⟩

noncomputable def answerBit (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N)
    (z : Query s p j) : BitFn N := by
  classical
  exact fun v => decide (∃ g,∀ h,rows L U Q (fits z) h g v=true)

theorem answer_iff (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N) (z : Query s p j)
    (v : Fin N→Bool) : answerBit L U Q z v=true ↔ ∃ g,∀ h,rows L U Q (fits z) h g v=true := by
  classical
  simp [answerBit]

def queryCost (s p j c b : ℕ) := bagCost s p j c+3*b+2

theorem queryWire (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N)
    (par : Node b→Node b) (early : ∀ h,0<h.val → par h<h)
    (carry : ∀ h r,0<h.val → r∈L.bag h → (∃ k,k<h∧r∈L.bag k) → r∈L.bag (par h))
    (z : Query s p j) (B : Bank N) (wu : ∀ i a,B.Wire (U i a)) (wq : ∀ i a j t,B.Wire (Q i a j t)) :
    B.Grow (weight L.bag*queryCost s p j c b) (fun E => E.Wire (answerBit L U Q z)) := by
  classical
  obtain ⟨E,ext,ce,start⟩ := allRowsWire L U Q (fits z) B wu wq
  obtain ⟨f,win,spec⟩ := compileTree L.bag par early carry b le_rfl (rows L U Q (fits z))
    (rows_local L U Q (fits z)) E start
  have eq : f=answerBit L U Q z := by
    funext v
    apply Bool.eq_iff_iff.mpr
    rw [spec,answer_iff]
    exact exists_congr fun g => by
      constructor
      · exact fun h k => h k (by have := k.isLt;omega)
      · exact fun h k _ => h k
  obtain ⟨F,step,cf,res⟩ := win
  refine ⟨F,fun a => step (ext a),?_,eq ▸ res⟩
  have positive : 1≤weight L.bag := le_trans (Nat.one_le_pow _ _ (by decide)) (row_le L.bag 0)
  unfold queryCost
  rw [Nat.mul_add,Nat.mul_add]
  have e : weight L.bag*(3*b)=b*(3*weight L.bag) := by ring
  omega

def posCount (s p j : ℕ) := (s+p)*(j+3)
def allCost (s p j c b atom : ℕ) :=
  (posCount s p j + (posCount s p j)^2)*atom+
    ((posCount s p j)^2+1)*queryCost s p j c b

theorem compileAll (L : Layout s p c b) (U : Unary s p j N) (Q : Binary s p j N)
    (par : Node b→Node b) (early : ∀ h,0<h.val → par h<h)
    (carry : ∀ h r,0<h.val → r∈L.bag h → (∃ k,k<h∧r∈L.bag k) → r∈L.bag (par h))
    (B : Bank N) (atom : ℕ)
    (un : ∀ E : Bank N,B.Ext E → ∀ i a,E.Grow atom (fun F => F.Wire (U i a)))
    (bi : ∀ E : Bank N,B.Ext E → ∀ i a j t,E.Grow atom (fun F => F.Wire (Q i a j t))) :
    B.Grow (weight L.bag*allCost s p j c b atom) (fun E => ∀ z,E.Wire (answerBit L U Q z)) := by
  classical
  let A := Pos s p j
  have ua := B.collect (A:=A) atom (fun z E => E.Wire (U z.1 z.2)) (fun e _ w => w.extend e)
    (fun E e z => un E e z.1 z.2)
  obtain ⟨E,ext,cu,wu⟩ := ua
  have ba := E.collect (A:=A×A) atom (fun z E => E.Wire (Q z.1.1 z.1.2 z.2.1 z.2.2))
    (fun e _ w => w.extend e) (fun H e z => bi H (fun a => e (ext a)) ..)
  obtain ⟨H,step,cb,wq⟩ := ba
  have all := H.collect (A:=Query s p j) (weight L.bag*queryCost s p j c b)
    (fun z V => V.Wire (answerBit L U Q z)) (fun e _ w => w.extend e)
    (fun V ev z => queryWire L U Q par early carry z V (fun i a => ((wu (i,a)).extend step).extend ev)
      (fun i a j t => (wq ((i,a),(j,t))).extend ev))
  obtain ⟨V,last,cv,win⟩ := all
  refine ⟨V,fun a => last (step (ext a)),?_,win⟩
  have card : Fintype.card A=posCount s p j := by simp [A,Pos,Pt,D,posCount]
  have cq : Fintype.card (Query s p j)=(posCount s p j)^2+1 := by
    change Fintype.card (Option (A×A))=_
    simp [card,pow_two]
  rw [card] at cu
  rw [Fintype.card_prod,card] at cb
  rw [cq] at cv
  have positive : 1≤weight L.bag := le_trans (Nat.one_le_pow _ _ (by decide)) (row_le L.bag 0)
  have scale : (posCount s p j + (posCount s p j)^2)*atom ≤
      weight L.bag*((posCount s p j + (posCount s p j)^2)*atom) := Nat.le_mul_of_pos_left _ positive
  unfold allCost
  rw [Nat.mul_add]
  have firstCost : posCount s p j*atom+(posCount s p j*posCount s p j)*atom ≤
      weight L.bag*((posCount s p j + (posCount s p j)^2)*atom) :=
    le_trans (le_of_eq (by ring)) scale
  have rearr : weight L.bag*(((posCount s p j)^2+1)*queryCost s p j c b)=
      ((posCount s p j)^2+1)*(weight L.bag*queryCost s p j c b) := by ring
  rw [rearr]
  omega

end PEqualNP.Outside.L_meta_61179_aux.Grouped

namespace PEqualNP.Outside.L_meta_61179_aux.Packed
open Finset
open WallCircuit
abbrev InputNum (t b q D K : Nat) := (t+b)*(D+3)+q*(2*K+1)+2

def addrA {t b q D K : Nat} (i : Fin t ⊕ Fin b) (j : Fin (D+3)) : Fin (InputNum t b q D K) :=
  Fin.castAdd 2 (Fin.castAdd (q*(2*K+1)) (finProdFinEquiv (finSumFinEquiv i,j)))

def addrM {t b q D K : Nat} (e : Fin q) (k : Fin (2*K+1)) : Fin (InputNum t b q D K) :=
  Fin.castAdd 2 (Fin.natAdd ((t+b)*(D+3)) (finProdFinEquiv (e,k)))

def packGrid {a n : Nat} (F : Fin a → Fin n → Bool) (p : Fin (a*n)) : Bool :=
  F (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

def pack {t b q D K : Nat} (A : (Fin t ⊕ Fin b) → Fin (D+3) → Bool)
    (M : Fin q → Fin (2*K+1) → Bool) : Fin (InputNum t b q D K) → Bool :=
  Fin.append (Fin.append (packGrid (fun i => A (finSumFinEquiv.symm i))) (packGrid M))
    (fun i : Fin 2 => decide (i.val = 1))

theorem pack_A {t b q D K : Nat} (A : (Fin t ⊕ Fin b) → Fin (D+3) → Bool)
    (M : Fin q → Fin (2*K+1) → Bool) (i : Fin t ⊕ Fin b) (j : Fin (D+3)) :
    pack A M (addrA i j) = A i j := by simp [pack,addrA,packGrid]

theorem pack_M {t b q D K : Nat} (A : (Fin t ⊕ Fin b) → Fin (D+3) → Bool)
    (M : Fin q → Fin (2*K+1) → Bool) (e : Fin q) (k : Fin (2*K+1)) :
    pack A M (addrM e k) = M e k := by simp [pack,addrM,packGrid]

private lemma packGrid_list {a n : Nat} (F : Fin a → Fin n → Bool) :
    List.ofFn (packGrid F) = (List.ofFn fun i => List.ofFn (F i)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  congr 1
  funext i
  congr 1
  funext j
  have addr : packGrid F (finProdFinEquiv (i,j)) = F i j := by simp [packGrid]
  convert addr using 2
  exact Fin.ext (by simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm])

theorem pack_list {t b q D K : Nat} (A : (Fin t ⊕ Fin b) → Fin (D+3) → Bool)
    (M : Fin q → Fin (2*K+1) → Bool) :
    List.ofFn (pack A M) = (List.ofFn (fun i : Fin t => List.ofFn (A (.inl i)))).flatten ++
      (List.ofFn (fun i : Fin b => List.ofFn (A (.inr i)))).flatten ++
      (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false,true] := by
  have slots : (fun i : Fin (t+b) => List.ofFn (A (finSumFinEquiv.symm i))) =
      Fin.append (fun i : Fin t => List.ofFn (A (.inl i))) (fun i : Fin b => List.ofFn (A (.inr i))) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  have ends : List.ofFn (fun i : Fin 2 => decide (i.val = 1)) = [false,true] := by decide
  simp only [pack,List.ofFn_fin_append,packGrid_list,slots,ends,List.flatten_append,List.append_assoc]
theorem pack_points (A : (Fin s ⊕ Fin p) → Fin (d+3) → Bool)
    (M : Fin q → Fin (2*K+1) → Bool) :
    let points := (List.finRange s).map (Sum.inl : Fin s → Fin s ⊕ Fin p) ++
      (List.finRange p).map (Sum.inr : Fin p → Fin s ⊕ Fin p)
    List.ofFn (pack A M) = (points.map (fun i => List.ofFn (A i))).flatten ++
      (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false,true] := by
  simp only [pack_list,List.map_append,List.flatten_append,List.finRange,List.map_ofFn,
    Function.comp_def,List.append_assoc]

noncomputable def menuPiece {s p d q K : Nat} (e : Fin q) (z : ℤ) (k : MenuIndex K) :
    BitFn (InputNum s p q d K) :=
  if z = (k.val : ℤ)-K then fun x => x (addrM e k) else fun _ => false

noncomputable def wallCheck {s p d q K : Nat} (u v : Fin q → (Fin s ⊕ Fin p))
    (i j : (Fin s ⊕ Fin p)) (z : ℤ) (t : Fin q × Bool) : BitFn (InputNum s p q d K) :=
  if t.2 then
    if u t.1 = j ∧ v t.1 = i then Bank.any (menuPiece t.1 (-z)) else fun _ => true
  else
    if u t.1 = i ∧ v t.1 = j then Bank.any (menuPiece t.1 z) else fun _ => true

theorem menu_piece_spec {s p d q K : Nat} (A : (Fin s ⊕ Fin p) → (Fin (d+3)) → Bool) (M : Fin q → MenuIndex K → Bool)
    (e : Fin q) (z : ℤ) :
    Bank.any (menuPiece e z) (pack A M) = true ↔ Menu M e z := by
  simp only [Bank.any_true, Menu]
  apply exists_congr
  intro k
  by_cases eq : z = (k.val : ℤ)-K <;> simp [menuPiece, eq, pack_M]

theorem walls_spec {s p d q K : Nat} (A : (Fin s ⊕ Fin p) → (Fin (d+3)) → Bool) (M : Fin q → MenuIndex K → Bool)
    (u v : Fin q → (Fin s ⊕ Fin p)) (i j : (Fin s ⊕ Fin p)) (z : ℤ) :
    Bank.all (wallCheck u v i j z) (pack A M) = true ↔
      (∀ e, u e = i → v e = j → Menu M e z) ∧
      (∀ e, u e = j → v e = i → Menu M e (-z)) := by
  simp only [Bank.all_true]
  constructor
  · intro all
    exact ⟨fun e hu hv => (menu_piece_spec A M e z).mp (by simpa [wallCheck,hu,hv] using all (e,false)),
      fun e hu hv => (menu_piece_spec A M e (-z)).mp (by simpa [wallCheck,hu,hv] using all (e,true))⟩
  · rintro ⟨f,g⟩ ⟨e,b⟩
    cases b
    · by_cases hf : u e = i ∧ v e = j
      · simpa [wallCheck,hf] using (menu_piece_spec A M e z).mpr (f e hf.1 hf.2)
      · simp [wallCheck,hf]
    · by_cases hg : u e = j ∧ v e = i
      · simpa [wallCheck,hg] using (menu_piece_spec A M e (-z)).mpr (g e hg.1 hg.2)
      · simp [wallCheck,hg]

theorem compileMenu {s p d q K : Nat} (B : Bank (InputNum s p q d K)) (e : Fin q) (z : ℤ)
    (inputs : (Bank.empty (InputNum s p q d K)).Ext B) (zero : B.Wire (fun _ => false)) :
    B.Grow ((2*K+1)+1) (fun F => F.Wire (Bank.any (menuPiece e z))) := by
  refine (B.orAll (menuPiece e z) (fun k => ?_)).weaken (by simp [MenuIndex]) (fun _ w => w)
  by_cases zz : z = (k.val : ℤ)-K
  · simpa [menuPiece,zz] using Bank.literal inputs (addrM e k)
  · simpa [menuPiece,zz] using zero

theorem compileLine {s p d q K : Nat} (B : Bank (InputNum s p q d K)) (u v : Fin q → (Fin s ⊕ Fin p))
    (i j : (Fin s ⊕ Fin p)) (z : ℤ) (t : Fin q × Bool)
    (inputs : (Bank.empty (InputNum s p q d K)).Ext B) (zero : B.Wire (fun _ => false))
    (one : B.Wire (fun _ => true)) :
    B.Grow ((2*K+1)+1) (fun F => F.Wire (wallCheck u v i j z t)) := by
  rcases t with ⟨e,b⟩
  cases b
  · by_cases hf : u e = i ∧ v e = j
    · simpa [wallCheck,hf] using compileMenu B e z inputs zero
    · simpa [wallCheck,hf] using (Bank.Grow.pure B one).weaken (Nat.zero_le _) (fun _ w => w)
  · by_cases hg : u e = j ∧ v e = i
    · simpa [wallCheck,hg] using compileMenu B e (-z) inputs zero
    · simpa [wallCheck,hg] using (Bank.Grow.pure B one).weaken (Nat.zero_le _) (fun _ w => w)


abbrev AtomBudget (s p d q K : Nat) := (32*(s+p+d+q+K+3))^3

variable {n s p d q K : Nat}
abbrev Pt (s p : Nat) := Fin s ⊕ Fin p
abbrev Lab (d : Nat) := Fin (d+3)

noncomputable def unary (G : SimpleGraph (Fin n)) (root : Fin n)
    (tip : Pt s p → Fin n) (lev : Pt s p → Lab d → ℤ) (i : Pt s p) (a : Lab d) :
    BitFn (InputNum s p q d K) := by
  classical
  exact if |6*lev i a| ≤ (G.dist root (tip i) : ℤ) then fun x => x (addrA i a) else fun _ => false

noncomputable def pair (G : SimpleGraph (Fin n)) (E : SimpleGraph (Pt s p))
    (tip : Pt s p → Fin n) (u v : Fin q → Pt s p) (lev : Pt s p → Lab d → ℤ)
    (i j : Pt s p) (a z : Lab d) : BitFn (InputNum s p q d K) := by
  classical
  exact if ((E.Adj i j → |6*(lev i a-lev j z)| ≤ (G.dist (tip i) (tip j) : ℤ)) ∧ (i=j → a=z))
    then Bank.all (wallCheck u v i j (lev j z-lev i a)) else fun _ => false

theorem unary_spec (G : SimpleGraph (Fin n)) (root : Fin n) (tip : Pt s p → Fin n)
    (lev : Pt s p → Lab d → ℤ) (A : Pt s p → Lab d → Bool) (M : Fin q → MenuIndex K → Bool)
    (i : Pt s p) (a : Lab d) : unary G root tip lev i a (pack A M)=true ↔
    A i a=true ∧ |6*lev i a| ≤ (G.dist root (tip i) : ℤ) := by
  classical
  by_cases h : |6*lev i a| ≤ (G.dist root (tip i) : ℤ) <;> simp only [unary,h,↓reduceIte,pack_A,and_true,and_false,Bool.false_eq_true]

theorem pair_spec (G : SimpleGraph (Fin n)) (E : SimpleGraph (Pt s p)) (tip : Pt s p → Fin n)
    (u v : Fin q → Pt s p) (lev : Pt s p → Lab d → ℤ) (A : Pt s p → Lab d → Bool)
    (M : Fin q → MenuIndex K → Bool) (i j : Pt s p) (a z : Lab d) :
    pair G E tip u v lev i j a z (pack A M)=true ↔
      (E.Adj i j → |6*(lev i a-lev j z)| ≤ (G.dist (tip i) (tip j) : ℤ)) ∧ (i=j → a=z) ∧
      (∀ e, u e=i → v e=j → Menu M e (lev j z-lev i a)) ∧
      (∀ e, u e=j → v e=i → Menu M e (lev i a-lev j z)) := by
  classical
  unfold pair
  split <;> rename_i h
  · rw [walls_spec, neg_sub]
    exact ⟨fun l => ⟨h.1,h.2,l⟩, fun l => l.2.2⟩
  · simp only [Bool.false_eq_true,false_iff]
    exact fun l => h ⟨l.1,l.2.1⟩

theorem compileUnary (B : Bank (InputNum s p q d K)) (G : SimpleGraph (Fin n)) (root : Fin n)
    (tip : Pt s p → Fin n) (lev : Pt s p → Lab d → ℤ) (i : Pt s p) (a : Lab d)
    (inputs : (Bank.empty _).Ext B) (zero : B.Wire (fun _ => false)) :
    B.Grow (AtomBudget s p d q K) (fun F => F.Wire (unary G root tip lev i a)) := by
  classical
  unfold unary
  split
  · exact (Bank.Grow.pure B (Bank.literal inputs _)).weaken (Nat.zero_le _) (fun _ w => w)
  · exact (Bank.Grow.pure B zero).weaken (Nat.zero_le _) (fun _ w => w)

theorem compilePair (B : Bank (InputNum s p q d K)) (G : SimpleGraph (Fin n))
    (E : SimpleGraph (Pt s p)) (tip : Pt s p → Fin n) (u v : Fin q → Pt s p)
    (lev : Pt s p → Lab d → ℤ) (i j : Pt s p) (a z : Lab d) (inputs : (Bank.empty _).Ext B)
    (zero : B.Wire (fun _ => false)) (one : B.Wire (fun _ => true)) :
    B.Grow (AtomBudget s p d q K) (fun F => F.Wire (pair G E tip u v lev i j a z)) := by
  classical
  unfold pair
  split
  · let w := wallCheck (d:=d) (K:=K) u v i j (lev j z-lev i a)
    have allLines := B.collect (A:=Fin q × Bool) ((2*K+1)+1) (fun t B => B.Wire (w t))
      (fun e _ h => h.extend e) (fun F e t =>
        compileLine F u v i j (lev j z-lev i a) t (fun h => e (inputs h)) (zero.extend e) (one.extend e))
    obtain ⟨F,ex,co,lines⟩ := allLines
    obtain ⟨D,ex',co',goal⟩ := F.andAll w lines
    refine ⟨D,fun h => ex' (ex h),?_,goal⟩
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at co co'
    let m := 32*(s+p+d+q+K+3)
    have hm : 2 ≤ m := by dsimp [m]; omega
    have hc : q*2*((2*K+1)+1) ≤ m*m := Nat.mul_le_mul (by dsimp [m]; omega) (by dsimp [m]; omega)
    have extra : q*2+1 ≤ m := by dsimp [m]; omega
    have total : m*m+m ≤ m^3 := by nlinarith [Nat.mul_le_mul_left (m*m) hm, Nat.mul_le_mul_left m hm]
    change _ ≤ _ + m^3
    omega
  · exact (Bank.Grow.pure B zero).weaken (Nat.zero_le _) (fun _ w => w)

end PEqualNP.Outside.L_meta_61179_aux.Packed

namespace PEqualNP.Outside.L_meta_61179_aux.Geometry
open Packed
variable {n s p d q K : Nat}

def join (d : Nat) (g : Fin s → Fin 3) (t : Fin p → Lab d) : Pt s p → Lab d :=
  Sum.elim (fun r => Fin.ofNat (d+3) (g r).val) t

def Good (G : SimpleGraph (Fin n)) (root : Fin n) (tip : Pt s p → Fin n)
    (u v : Fin q → Pt s p) (lev : Pt s p → Lab d → ℤ) (A : Pt s p → Lab d → Bool)
    (M : Fin q → MenuIndex K → Bool) (h : Pt s p → Lab d) : Prop :=
  (∀ i, A i (h i)=true) ∧ (∀ r, (h (.inl r)).val < 3) ∧
  ∃ H : Fin n → ℤ, H root=0 ∧ (∀ x y, G.Adj x y → |H x-H y|=1) ∧
    (∀ i, H (tip i)=6*lev i (h i)) ∧
    ∀ e, Menu M e (lev (v e) (h (v e))-lev (u e) (h (u e)))

theorem exists_iff (G : SimpleGraph (Fin n)) (E : SimpleGraph (Pt s p)) (root : Fin n)
    (side : Fin n → Bool) (tip : Pt s p → Fin n) (u v : Fin q → Pt s p)
    (lev : Pt s p → Lab d → ℤ) (A : Pt s p → Lab d → Bool) (M : Fin q → MenuIndex K → Bool)
    (conn : G.Connected) (rs : side root=false)
    (bip : ∀ x y, G.Adj x y → side x≠side y) (ts : ∀ i, side (tip i)=false)
    (closure : ∀ h : Pt s p → Lab d,
      (∀ i j, E.Adj i j → |6*(lev i (h i)-lev j (h j))| ≤ (G.dist (tip i) (tip j) : ℤ)) →
        ∀ i j, |6*(lev i (h i)-lev j (h j))| ≤ (G.dist (tip i) (tip j) : ℤ))
    (Answers : (Pt s p → Lab d) → Prop) :
    (∃ g t, let h := join d g t
            (∀ i, unary G root tip lev i (h i) (pack A M)=true) ∧
            (∀ i j, pair G E tip u v lev i j (h i) (h j) (pack A M)=true) ∧ Answers h) ↔
      ∃ h, Good G root tip u v lev A M h ∧ Answers h := by
  classical
  constructor
  · rintro ⟨g,t,hu,hp,ans⟩
    let h := join d g t
    have uu i := (unary_spec G root tip lev A M i (h i)).mp (hu i)
    have pp i j := (pair_spec G E tip u v lev A M i j (h i) (h j)).mp (hp i j)
    have all := closure h (fun i j => (pp i j).1)
    let loc : Option (Pt s p) → Fin n := fun i => i.elim root tip
    let hei : Option (Pt s p) → ℤ := fun i => i.elim 0 (fun j => 6*lev j (h j))
    have sideLoc (i : Option (Pt s p)) : side (loc i)=false := by
      cases i with
      | none => exact rs
      | some i => exact ts i
    have even (i : Option (Pt s p)) : hei i % 2=0 := by
      cases i with
      | none => rfl
      | some i => change (6*lev i (h i)) % 2=0; omega
    have dist (i j : Option (Pt s p)) : |hei i-hei j| ≤ (G.dist (loc i) (loc j) : ℤ) := by
      cases i with
      | none =>
        cases j with
        | none => simp [loc,hei]
        | some j => simpa [loc,hei] using (uu j).2
      | some i =>
        cases j with
        | none => simpa [loc,hei,SimpleGraph.dist_comm] using (uu i).2
        | some j => simpa [loc,hei,mul_sub] using all i j
    obtain ⟨H,values,slope⟩ := extendIndexed conn side bip loc hei sideLoc even dist
    refine ⟨h,⟨fun i => (uu i).1,?_,H,values none,slope,fun i => values (some i),
      fun e => (pp (u e) (v e)).2.2.1 e rfl rfl⟩,ans⟩
    intro r
    change (g r).val % (d+3)<3
    have hr := (g r).isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hr
  · rintro ⟨h,⟨ha,small,H,hr,slope,ht,menu⟩,ans⟩
    let g (r : Fin s) : Fin 3 := ⟨(h (.inl r)).val,small r⟩
    let t (x : Fin p) := h (.inr x)
    have he : join d g t = h := by
      funext i
      cases i with
      | inl r =>
        apply Fin.ext
        change (h (.inl r)).val % (d+3) = _
        exact Nat.mod_eq_of_lt (h (.inl r)).isLt
      | inr x => rfl
    refine ⟨g,t,?_⟩
    dsimp only
    rw [he]
    refine ⟨?_,?_,ans⟩
    · intro i
      apply (unary_spec G root tip lev A M i (h i)).mpr
      have b := heightBound conn H slope root (tip i)
      rw [hr,ht,zero_sub,abs_neg] at b
      exact ⟨ha i,b⟩
    · intro i j
      apply (pair_spec G E tip u v lev A M i j (h i) (h j)).mpr
      have b := heightBound conn H slope (tip i) (tip j)
      rw [ht,ht,← mul_sub] at b
      exact ⟨fun _ => b,fun e => congrArg h e,fun e h₁ h₂ => by simpa [h₁,h₂] using menu e,
        fun e h₁ h₂ => by simpa [h₁,h₂] using menu e⟩

end PEqualNP.Outside.L_meta_61179_aux.Geometry

namespace PEqualNP.Outside.L_meta_61179_aux.Grouped

open WallCircuit
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7000 in
theorem budget (n s p d c q K b : ℕ) :
    allCost s p d c b (Packed.AtomBudget s p d q K)+2 ≤ (32*(n+s+p+d+c+q+K+b+3))^16 := by
  let T := n+s+p+d+c+q+K+b+3
  have ht : 0<T := by unfold T;omega
  have hs : s≤T := by unfold T;omega
  have hp : p≤T := by unfold T;omega
  have hd : d+3≤T := by unfold T;omega
  have hc : c≤T := by unfold T;omega
  have hb : b≤T := by unfold T;omega
  have ps : s+p≤T := by unfold T;omega
  have ak : s+p+d+q+K+3≤T := by unfold T;omega
  have atom : Packed.AtomBudget s p d q K ≤ (32*T)^3 := by
    unfold Packed.AtomBudget
    gcongr
  have pos : posCount s p d≤T*T := Nat.mul_le_mul ps hd
  have cap : capacity p (d+3)≤capacity T T := by unfold capacity;gcongr
  let bigEntry := 2*(T+2)+2
  let bigGroup := ((T*T)*(T*T))*bigEntry + (T*(capacity T T+1)+1)
  let bigBag := T+(T+1)+(T*T+1)+T*bigGroup+(T+1)+2
  have entry : entryCost s≤bigEntry := by dsimp [entryCost,bigEntry];omega
  have grp : groupCost s p d≤bigGroup := by dsimp [groupCost,bigGroup];gcongr
  have bag : bagCost s p d c≤bigBag := by dsimp [bagCost,bigBag];gcongr
  have qry : queryCost s p d c b≤bigBag+3*T+2 := by dsimp [queryCost];gcongr
  calc
    _ ≤ ((T*T+(T*T)^2)*(32*T)^3 + ((T*T)^2+1)*(bigBag+3*T+2))+2 := by unfold allCost;gcongr
    _ ≤ (32*T)^16 := by
      dsimp only [bigBag,bigGroup,bigEntry,capacity]
      obtain ⟨x,eq⟩ : ∃ x : ℕ,T=x+1 := ⟨T-1,by omega⟩
      rw [eq]
      ring_nf
      omega

end PEqualNP.Outside.L_meta_61179_aux.Grouped

namespace PEqualNP.Outside.L_meta_61179_aux.Grouped
open LocalRows
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
variable {n s p c b d q K : ℕ}

theorem makeCircuit (L : Layout s p c b) (G : SimpleGraph (Fin n)) (root : Fin n)
    (tip : Pt s p→Fin n) (lev : Pt s p→D d→ℤ) (E : SimpleGraph (Pt s p)) (u v : Fin q→Pt s p)
    (par : Node b→Node b) (early : ∀ h,0<h.val → par h<h)
    (carry : ∀ h r,0<h.val → r∈L.bag h → (∃ k,k<h∧r∈L.bag k) → r∈L.bag (par h)) :
    let N := Packed.InputNum s p q d K
    let U : Unary s p d N := Packed.unary G root tip lev
    let Q : Binary s p d N := fun i a j z => Packed.pair G E tip u v lev i j a z
    ∃ (C : Circuit) (index : Query s p d→ℕ), Monotone2 C ∧ ReadsBack N C ∧
      C.size ≤ weight L.bag*(32*(n+s+p+d+c+q+K+b+3))^16 ∧
      C.output=index none ∧ (∀ z,index z<N+C.size) ∧
      ∀ z w,(C.wires (List.ofFn w)).getD (index z) false=answerBit L U Q z w := by
  classical
  intro N U Q
  let base := Bank.empty N
  obtain ⟨B,eb,cb,wz⟩ := base.constant false
  obtain ⟨H,eh,ch,wo⟩ := B.constant true
  have start : base.Ext H := fun h => eh (eb h)
  obtain ⟨T,last,ct,wins⟩ := compileAll L U Q par early carry H (Packed.AtomBudget s p d q K)
    (fun F e i a => Packed.compileUnary F G root tip lev i a (fun h => e (start h)) ((wz.extend eh).extend e))
    (fun F e i a j z => Packed.compilePair F G E tip u v lev i j a z (fun h => e (start h))
      ((wz.extend eh).extend e) (wo.extend e))
  have outputs (z : Query s p d) : ∃ i<N+T.gates.length,∀ w,T.val i w=answerBit L U Q z w := by
    obtain ⟨_,i,hi,_,w⟩ := wins z
    exact ⟨i,hi,w⟩
  choose index bounds values using outputs
  let C : Circuit := ⟨T.gates,index none⟩
  refine ⟨C,index,T.mono,T.back,?_,rfl,bounds,values⟩
  have baseZero : base.gates.length=0 := rfl
  have one : 1≤weight L.bag := le_trans (Nat.one_le_pow _ _ (by decide)) (row_le L.bag 0)
  change T.gates.length≤_
  calc
    _ ≤ weight L.bag*(allCost s p d c b (Packed.AtomBudget s p d q K)+2) := by
      rw [Nat.mul_add];omega
    _ ≤ _ := Nat.mul_le_mul_left _ (budget n s p d c q K b)

end PEqualNP.Outside.L_meta_61179_aux.Grouped

namespace PEqualNP.Outside.L_meta_61179_aux.Grouped
open Majority WallCircuit LocalRows
variable {n s p d c b q K : Nat}

def touching (E : SimpleGraph (Pt s p)) (u v : Fin q → Pt s p) (i j : Pt s p) :=
  E.Adj i j ∨ ∃ e, (u e=i ∧ v e=j) ∨ (u e=j ∧ v e=i)

def geoDist (G : SimpleGraph (Fin n)) (tip : Pt s p → Fin n) (lev : Pt s p → D d → ℤ)
    (i j : Pt s p) (a z : D d) := |6*(lev i a-lev j z)| ≤ (G.dist (tip i) (tip j) : ℤ)

def testUnary (G : SimpleGraph (Fin n)) (root : Fin n) (tip : Pt s p → Fin n)
    (lev : Pt s p → D d → ℤ) (A : Pt s p → D d → Bool) (i : Pt s p) (a : D d) :=
  A i a=true ∧ |6*lev i a| ≤ (G.dist root (tip i) : ℤ)

def testPair (G : SimpleGraph (Fin n)) (E : SimpleGraph (Pt s p)) (tip : Pt s p → Fin n)
    (u v : Fin q → Pt s p) (lev : Pt s p → D d → ℤ) (M : Fin q → MenuIndex K → Bool)
    (i j : Pt s p) (a z : D d) :=
  (E.Adj i j → geoDist G tip lev i j a z) ∧ (i=j → a=z) ∧
  (∀ e, u e=i → v e=j → Menu M e (lev j z-lev i a)) ∧
  (∀ e, u e=j → v e=i → Menu M e (lev i a-lev j z))

def atPoint (P : Pt s p → D d → Prop) (Q : Pt s p → Pt s p → D d → D d → Prop)
    (g : Fin s → Fin 3) (x : Fin p) (a : D d) :=
  P (.inr x) a ∧ ∀ r,Q (.inr x) (.inl r) a (label d (g r))

def pointTable (P : Pt s p → D d → Prop) (Q : Pt s p → Pt s p → D d → D d → Prop)
    (g : Fin s → Fin 3) (x y : Fin p) (a z : D d) :=
  atPoint P Q g x a ∧ atPoint P Q g y z ∧ Q (.inr x) (.inr y) a z

theorem answer_good (G : SimpleGraph (Fin n)) (E : SimpleGraph (Pt s p)) (root : Fin n)
    (side : Fin n → Bool) (tip : Pt s p → Fin n) (u v : Fin q → Pt s p)
    (lev : Pt s p → D d → ℤ) (L : Layout s p c b)
    (A : Pt s p → D d → Bool) (M : Fin q → MenuIndex K → Bool)
    (conn : G.Connected) (rs : side root=false)
    (bip : ∀ x y,G.Adj x y → side x≠side y) (ts : ∀ i,side (tip i)=false)
    (closure : ∀ h : Pt s p → D d, (∀ i j,E.Adj i j → geoDist G tip lev i j (h i) (h j)) →
      ∀ i j,geoDist G tip lev i j (h i) (h j))
    (pins : ∀ x y,touching E u v (.inr x) (.inr y) → L.grp x=L.grp y)
    (mixed : ∀ x r,touching E u v (.inr x) (.inl r) → r∈L.bag (L.place (L.grp x)))
    (sels : ∀ r t,touching E u v (.inl r) (.inl t) → ∃ h,r∈L.bag h ∧ t∈L.bag h)
    (cover : ∀ r,∃ h,r∈L.bag h)
    (major : ∀ g : Fin s → Fin 3, ∃ m : Op (Fin p) (D d), IsMajority m ∧
      ∀ x y,L.grp x=L.grp y → ∀ a l t z f h,
        let tab := pointTable (testUnary G root tip lev A) (testPair G E tip u v lev M) g
        tab x y a z → tab x y l f → tab x y t h → tab x y (m x a l t) (m y z f h))
    (query : Query s p d) :
    answerBit L (Packed.unary G root tip lev)
      (fun i a j z => Packed.pair G E tip u v lev i j a z) query (Packed.pack A M)=true ↔
    ∃ h, Geometry.Good G root tip u v lev A M h ∧ answers query h := by
  classical
  let U : Unary s p d (Packed.InputNum s p q d K) := Packed.unary G root tip lev
  let Q : Binary s p d (Packed.InputNum s p q d K) := fun i a j z => Packed.pair G E tip u v lev i j a z
  let val := Packed.pack A M
  have ps i a j z : Q i a j z val=true ↔ testPair G E tip u v lev M i j a z :=
    Packed.pair_spec G E tip u v lev A M i j a z
  have us i a : U i a val=true ↔ testUnary G root tip lev A i a :=
    Packed.unary_spec G root tip lev A M i a
  have flip (i a j z) (h : Q i a j z val=true) : Q j z i a val=true := by
    obtain ⟨dist,eq,forward,rev⟩ := (ps i a j z).mp h
    apply (ps j z i a).mpr
    refine ⟨fun hj => ?_,fun e => (eq e.symm).symm,rev,forward⟩
    have bound := dist hj.symm
    unfold geoDist at bound ⊢
    simpa only [abs_mul,abs_sub_comm (lev j z) (lev i a),SimpleGraph.dist_comm (G:=G) (u:=tip j) (v:=tip i)] using bound
  have sym i a j z := Iff.intro (flip i a j z) (flip j z i a)
  have absent (i j : Pt s p) (ne : i≠j) (off : ¬touching E u v i j) (a z : D d) :
      Q i a j z val=true := (ps _ _ _ _).mpr
    ⟨fun e => False.elim (off (Or.inl e)),fun e => False.elim (ne e),
     fun e hi hj => False.elim (off (Or.inr ⟨e,Or.inl ⟨hi,hj⟩⟩)),
     fun e hj hi => False.elim (off (Or.inr ⟨e,Or.inr ⟨hj,hi⟩⟩))⟩
  have rel g x a y z : InputRel U Q val g x a y z ↔
      pointTable (testUnary G root tip lev A) (testPair G E tip u v lev M) g x y a z := by
    simp only [InputRel,AT,pointTable,atPoint,ps,us]
  have win g k : solve (table L U Q (fits query) g k) (List.finRange p) val=true ↔
      GroupOK L U Q (fits query) val g k := by
    obtain ⟨m,hm,closed⟩ := major g
    apply group_spec L U Q (fits query) val g k sym m hm _ (fits_major query m hm)
    intro x y eq a l t z f h az lf th
    exact (rel _ _ _ _ _).mpr (closed x y eq a l t z f h ((rel ..).mp az) ((rel ..).mp lf) ((rel ..).mp th))
  have rowsOK g := glue_groups L U Q (fits query) val g cover
    (fun x y h => absent (.inr x) (.inr y) (by rintro ⟨⟩;exact h rfl) (fun e => h (pins x y e)))
    (fun x r h => absent (.inr x) (.inl r) (by intro e;cases e) (fun e => h (mixed x r e)))
    (fun r t h => absent (.inl r) (.inl t) (by
      intro eq
      have same := Sum.inl.inj eq
      obtain ⟨k,mem⟩ := cover r
      exact h ⟨k,mem,same ▸ mem⟩) (fun e => h (sels r t e)))
    win
  change answerBit L U Q query val=true ↔ _
  rw [answer_iff]
  refine Iff.trans (exists_congr fun g => (rowsOK g).trans (exists_congr fun t =>
    conditions L U Q query val g t sym)) ?_
  exact Geometry.exists_iff G E root side tip u v lev A M conn rs bip ts closure (answers query)

end PEqualNP.Outside.L_meta_61179_aux.Grouped

open PEqualNP.Outside.L_meta_61179_aux in
theorem PEqualNP.Outside.L_meta_61179 : (letI : ∀ X : Prop, Decidable X := Classical.propDecidable
∀ n s p d c q K b : Nat, let S := Fin s
  let X := Fin p
  let P := Sum S X
  let J := Fin (d+3)
  let B := Fin (b+1)
  let W := Fin (2*K+1)
  let sel : S → P := Sum.inl
  let pin : X → P := Sum.inr
  let idx := fun (a : Fin 3) => (Fin.ofNat (d+3) a.val : J)
  ∀ (G : SimpleGraph (Fin n)) (root : Fin n) (side : Fin n → Bool) (tip : P → Fin n)
    (lev : P → J → Int) (E : SimpleGraph P) (u v : Fin q → P) (grp : X → Fin c)
    (place : Fin c → B) (bag : B → Finset S) (par : B → B),
    G.Connected → side root = false → (∀ i j, G.Adj i j → side i ≠ side j) →
    (∀ i, side (tip i) = false) →
    let distOK := fun i j a z => |6*(lev i a-lev j z)| ≤ (G.dist (tip i) (tip j) : Int)
    (∀ h : P → J, (∀ i j, E.Adj i j → distOK i j (h i) (h j)) →
      ∀ i j, distOK i j (h i) (h j)) →
    let touch := fun i j => E.Adj i j ∨ ∃ e, (u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)
    (∀ x y, touch (pin x) (pin y) → grp x = grp y) →
    (∀ x r, touch (pin x) (sel r) → r ∈ bag (place (grp x))) →
    (∀ r t, touch (sel r) (sel t) → ∃ h, r ∈ bag h ∧ t ∈ bag h) →
    (∀ r, ∃ h, r ∈ bag h) → (∀ h, 0 < h.val → par h < h) →
    (∀ h r, 0 < h.val → r ∈ bag h → (∃ j, j < h ∧ r ∈ bag j) → r ∈ bag (par h)) →
    let points := (List.finRange s).map sel ++ (List.finRange p).map pin
    let inputs := (s+p)*(d+3)+q*(2*K+1)+2
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : P → J → P → J → Nat),
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.size ≤ (∑ h : B, 3^(bag h).card)*(32*(n+s+p+d+c+q+K+b+3))^16 ∧
      C.output < inputs+C.size ∧ (∀ i a j z, out i a j z < inputs+C.size) ∧
      ∀ (A : P → J → Bool) (M : Fin q → W → Bool),
        let bits := (points.map (fun i => List.ofFn (A i))).flatten ++
          (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false,true]
        let unary := fun i a => A i a = true ∧ |6*lev i a| ≤ (G.dist root (tip i) : Int)
        let menu := fun e (z : Int) => ∃ l : W, z = (l.val : Int)-K ∧ M e l = true
        let pair := fun i j a z => (E.Adj i j → distOK i j a z) ∧ (i = j → a = z) ∧
          (∀ e, u e = i → v e = j → menu e (lev j z-lev i a)) ∧
          (∀ e, u e = j → v e = i → menu e (lev i a-lev j z))
        let dom := fun (g : S → Fin 3) x a => unary (pin x) a ∧
          ∀ r, pair (pin x) (sel r) a (idx (g r))
        let tab := fun g x y a z => dom g x a ∧ dom g y z ∧ pair (pin x) (pin y) a z
        (∀ g, ∃ m : X → J → J → J → J,
          (∀ x a z, m x a a z = a ∧ m x a z a = a ∧ m x z a a = a) ∧
          ∀ x y, grp x = grp y → ∀ a l t z f h, tab g x y a z → tab g x y l f →
            tab g x y t h → tab g x y (m x a l t) (m y z f h)) →
        let good := fun h : P → J => (∀ i, A i (h i) = true) ∧ (∀ r, (h (sel r)).val < 3) ∧
          ∃ H : Fin n → Int, H root = 0 ∧ (∀ x y, G.Adj x y → |H x-H y|=1) ∧
            (∀ i, H (tip i) = 6*lev i (h i)) ∧
            ∀ e, menu e (lev (v e) (h (v e))-lev (u e) (h (u e)))
        let val := fun l => (C.wires bits).getD l false = true
        (val C.output ↔ ∃ h, good h) ∧
          (∀ i a j z, val (out i a j z) ↔ ∃ h, good h ∧ h i = a ∧ h j = z)) := by
  intro n s p d c q K b S X P J B W sel pin idx G root side tip lev E u v grp place bag par
    conn rs bip ts distOK closure touch pins mixed sels cover early carry points inputs
  classical
  let L : Grouped.Layout s p c b := ⟨grp,place,bag⟩
  obtain ⟨C,index,mono,back,size,output,bound,eval⟩ :=
    Grouped.makeCircuit (K:=K) L G root tip lev E u v par early carry
  let tap (i : P) (a : J) (j : P) (z : J) := index (some ((i,a),(j,z)))
  refine ⟨C,tap,mono,back,size,by rw [output];exact bound none,fun i a j z => bound (some ((i,a),(j,z))),?_⟩
  intro A M bits unary menu pair dom tab major good val
  have enc : List.ofFn (Packed.pack A M)=bits := Packed.pack_points A M
  have wins (z : Grouped.Query s p d) : val (index z) ↔ ∃ h,good h ∧ Grouped.answers z h := by
    have ev := eval z (Packed.pack A M)
    rw [enc] at ev
    change (C.wires bits).getD (index z) false=true ↔ _
    rw [ev]
    exact Grouped.answer_good G E root side tip u v lev L A M conn rs bip ts closure
      pins mixed sels cover major z
  refine ⟨?_,fun i a j z => wins (some ((i,a),(j,z)))⟩
  rw [output]
  simpa only [Grouped.answers,and_true] using wins none
