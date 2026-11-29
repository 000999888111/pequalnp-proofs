import Mathlib
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_59379
open Finset
open scoped Classical

noncomputable section

def dg (m d : Nat) : Nat := (Finset.range d).sum (fun j =>
  m / (2^(j+1)) * 2^j + (m % (2^(j+1)) - 2^j))

lemma dg_mono (m : Nat) {d e : Nat} (h : d ≤ e) : dg m d ≤ dg m e :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma term_zero {m j : Nat} (h : m ≤ 2^j) :
    m / (2^(j+1)) * 2^j + (m % (2^(j+1)) - 2^j) = 0 := by
  have hp : 0 < 2^j := pow_pos (by norm_num) j
  have e : 2^(j+1) = 2^j * 2 := pow_succ 2 j
  have lt : m < 2^(j+1) := by omega
  rw [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
  omega

lemma term_pos {m j : Nat} (h : 2^j < m) :
    1 ≤ m / (2^(j+1)) * 2^j + (m % (2^(j+1)) - 2^j) := by
  have hp : 0 < 2^j := pow_pos (by norm_num) j
  by_cases hm : m < 2^(j+1)
  · rw [Nat.mod_eq_of_lt hm]
    omega
  · have q : 1 ≤ m / 2^(j+1) :=
      (Nat.one_le_div_iff (pow_pos (by norm_num) _)).mpr (not_lt.mp hm)
    have : 1 ≤ m / 2^(j+1) * 2^j := Nat.mul_pos q hp
    omega

lemma dg_high (m : Nat) {d e : Nat} (h : m ≤ 2^d) (he : d ≤ e) : dg m e = dg m d := by
  induction e, he using Nat.le_induction with
  | base => rfl
  | succ e he ih =>
    have : m ≤ 2^e := h.trans (Nat.pow_le_pow_right (by norm_num) he)
    unfold dg at ih ⊢
    rw [Finset.sum_range_succ, ih, term_zero this, Nat.add_zero]

lemma dg_le_cap (m d : Nat) : dg m d ≤ dg m m := by
  rcases le_total d m with h | h
  · exact dg_mono m h
  · exact (dg_high m (Nat.lt_two_pow_self).le h).le

lemma dg_ge {m d : Nat} (h : d ≤ dg m m) : d ≤ dg m d := by
  by_cases all : ∀ j < d, 2^j < m
  · have : (Finset.range d).sum (fun _ => 1) ≤ dg m d :=
      Finset.sum_le_sum (fun j hj => term_pos (all j (Finset.mem_range.mp hj)))
    simpa using this
  · push Not at all
    obtain ⟨j, hj, hm⟩ := all
    have hm' : m ≤ 2^d := hm.trans (Nat.pow_le_pow_right (by norm_num) hj.le)
    have : dg m m ≤ dg m d := by
      rcases le_total m d with h' | h'
      · exact dg_mono m h'
      · exact (dg_high m hm' h').le
    exact h.trans this

lemma dg_one_pos {m : Nat} (h : 2 ≤ m) : 1 ≤ dg m 1 := by
  have := term_pos (m := m) (j := 0) (by simp; omega)
  simpa [dg] using this

lemma cap_pos {m : Nat} (h : 2 ≤ m) : 1 ≤ dg m m :=
  (dg_one_pos h).trans (dg_mono m (by omega))

lemma cap_one : dg 1 1 = 0 := by decide

section Graph

variable {n c : Nat}

abbrev W (n : Nat) := Finset (Fin n)
def bit (i : Fin n) (x : W n) : Bool := decide (i ∈ x)
def neg (i : Fin n) (x : W n) : Bool := !(bit i x)
def same (e : Fin n × Fin n) (x : W n) : Bool := bit e.1 x == bit e.2 x
def rawF (E : Finset (Fin n × Fin n)) : Finset (W n → Bool) :=
  {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
def needF (E : Finset (Fin n × Fin n)) : Finset (W n → Bool) :=
  Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
def keepsF (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c) (A : Finset (W n)) : Prop :=
  ∀ (S : W n) (p : Nat),
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack ((rawF E ∪ S.image neg).toList).length C ∧
      C.output < ((rawF E ∪ S.image neg).toList).length+C.size ∧ C.size ≤ p ∧
      ∀ f ∈ needF E, ∃ j < ((rawF E ∪ S.image neg).toList).length+C.size,
        ∀ x ∈ A, (C.wires (((rawF E ∪ S.image neg).toList).map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
def comp (color : Fin n → Fin c) (j : Fin c) : W n :=
  Finset.univ.filter (fun i : Fin n => color i = j)
def nrm (color : Fin n → Fin c) (x : W n) : W n :=
  x.filter (fun i => ¬ comp color (color i) ⊆ x)
def flips (color : Fin n → Fin c) (A : Finset (W n)) : Prop :=
  ∀ j, ∃ x ∈ A, Disjoint x (comp color j) ∧ x ∪ comp color j ∈ A
def sep (E : Finset (Fin n × Fin n)) (A : Finset (W n)) : Prop :=
  (∀ f ∈ needF E, ∀ g ∈ needF E, f ≠ g → ∃ x ∈ A, f x ≠ g x) ∧
  (∀ f ∈ needF E, ∀ g ∈ rawF E, ∃ x ∈ A, f x ≠ g x)

@[simp] lemma mem_comp (color : Fin n → Fin c) (j : Fin c) (i : Fin n) :
    i ∈ comp color j ↔ color i = j := by simp [comp]

lemma key (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (onto : Function.Surjective color) (sorted : ∀ e ∈ E, e.1 < e.2)
    (part : ∀ V : Finset (Fin n), (∀ e∈E, e.1∈V ↔ e.2∈V) ↔
      ∀ i k, color i=color k → (i∈V ↔ k∈V))
    (A : Finset (W n)) :
    keepsF E color A ↔ flips color A ∧ sep E A := by
  have h := PEqualNP.GraphSampleDistance.criterion n c E color onto sorted part
  dsimp only at h
  have h := h A (fun _ => 1) 0 (fun _ _ => Nat.one_pos)
  let val := fun (f : (Fin n → Bool) → Bool) (u : W n) => f (fun i => decide (i∈u))
  let target : Finset ((Fin n → Bool) → Bool) := Finset.univ.image (fun i x => !(x i)) ∪
    E.image (fun e x => !(x e.1) && !(x e.2)) ∪ E.image (fun e x => x e.1 && !(x e.2)) ∪
    E.image (fun e x => !(x e.1) && x e.2)
  let raw : Finset ((Fin n → Bool) → Bool) :=
    {fun _ => false,fun _ => true} ∪ Finset.univ.image (fun i x => x i) ∪
    E.image (fun e x => x e.1 == x e.2) ∪ E.image (fun e x => xor (x e.1) (x e.2))
  have valinj : Function.Injective val := by
    intro f g e
    funext x
    have := congrFun e (Finset.univ.filter (fun i => x i = true))
    simpa [val] using this
  have hneed : needF E = target.image val := by
    simp only [needF, target, val, Finset.image_union, Finset.image_image, Function.comp_def]
    unfold neg bit
    congr!
  have hraw : rawF E = raw.image val := by
    have e1 : (same : Fin n × Fin n → W n → Bool) = fun e u => decide (e.1∈u ↔ e.2∈u) := by
      funext e u
      by_cases a : e.1∈u <;> by_cases b : e.2∈u <;> simp [same, bit, a, b]
    have e2 : (fun (e : Fin n × Fin n) (u : W n) => !(same e u)) =
        fun e u => xor (decide (e.1∈u)) (decide (e.2∈u)) := by
      funext e u
      by_cases a : e.1∈u <;> by_cases b : e.2∈u <;> simp [same, bit, a, b]
    unfold rawF
    rw [e2]
    unfold same bit
    simp only [raw, val, Finset.image_union, Finset.image_insert, Finset.image_singleton,
      Finset.image_image, Function.comp_def]
  have hbank : ∀ S : W n, rawF E ∪ S.image neg =
      (({fun _ : W n => false,fun _ : W n => true} : Finset (W n → Bool)) ∪
      Finset.univ.image (fun i u => decide (i∈u)) ∪ E.image (fun e u => decide (e.1∈u ↔ e.2∈u)) ∪
      E.image (fun e u => !(decide (e.1∈u ↔ e.2∈u))) ∪ S.image (fun i u => decide (i∉u))) := by
    intro S
    have e1 : (same : Fin n × Fin n → W n → Bool) = fun e u => decide (e.1∈u ↔ e.2∈u) := by
      funext e u
      by_cases a : e.1∈u <;> by_cases b : e.2∈u <;> simp [same, bit, a, b]
    have e3 : (neg : Fin n → W n → Bool) = fun i u => decide (i∉u) := by
      funext i u
      by_cases a : i∈u <;> simp [neg, bit, a]
    unfold rawF
    rw [e1, e3]
    unfold bit
    congr!
  have hk : keepsF E color A ↔ (∀ lost : W n → Nat, A.sum lost ≤ 0 → ∀ (S : W n) (p : Nat),
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack ((rawF E ∪ S.image neg).toList).length C ∧
        C.output < ((rawF E ∪ S.image neg).toList).length+C.size ∧ C.size ≤ p ∧ ∀ f∈needF E,
          ∃ j<((rawF E ∪ S.image neg).toList).length+C.size, ∀ u∈A.filter (fun u => lost u < 1),
            (C.wires (((rawF E ∪ S.image neg).toList).map (fun g => g u))).getD j false=f u) ↔
      (∀ j, ∃ i∈S, color i=j) ∧ n+3*E.card-S.card ≤ p) := by
    have same_set : ∀ lost : W n → Nat, A.sum lost ≤ 0 → A.filter (fun u => lost u < 1) = A := by
      intro lost hl
      apply Finset.filter_true_of_mem
      intro u hu
      have : lost u ≤ 0 := (Finset.single_le_sum (f := lost) (fun _ _ => Nat.zero_le _) hu).trans hl
      omega
    constructor
    · intro k lost hl S p
      rw [same_set lost hl]
      exact k S p
    · intro k S p
      have := k (fun _ => 0) (by simp) S p
      rwa [same_set (fun _ => 0) (by simp)] at this
  have h' : keepsF E color A ↔
      (∀ j, (0 < (A.filter (fun u => Disjoint u (comp color j) ∧ u∪comp color j∈A)).sum
        (fun _ => min 1 1))) ∧
      (∀ f∈target, ∀ g∈target, f≠g → 0 < (A.filter (fun u => val f u ≠ val g u)).sum (fun _ => 1)) ∧
      ∀ f∈target, ∀ g∈raw, 0 < (A.filter (fun u => val f u ≠ val g u)).sum (fun _ => 1) := by
    rw [hk]
    simp only [hbank, hneed]
    unfold comp
    convert h using 8
  rw [h']
  have pos : ∀ s : Finset (W n), (0 < s.sum (fun _ => 1)) ↔ s.Nonempty := by
    intro s
    simp [Finset.card_pos]
  simp only [min_self, pos, Finset.filter_nonempty_iff]
  unfold flips sep
  rw [hneed, hraw]
  simp only [Finset.forall_mem_image]
  constructor
  · rintro ⟨a, b, d⟩
    exact ⟨a, fun f hf g hg ne => b f hf g hg (fun e => ne (by rw [e])), d⟩
  · rintro ⟨a, b, d⟩
    exact ⟨a, fun f hf g hg ne => b hf hg (fun e => ne (valinj e)), d⟩

def vl (f : W n → Bool) (x : W n) : Int := ((f x).toNat : Int)
def dl (color : Fin n → Fin c) (f : W n → Bool) (j : Fin c) : Int :=
  vl f (comp color j) - vl f ∅
def Reg (color : Fin n → Fin c) (f : W n → Bool) : Prop :=
  ∀ x j, Disjoint x (comp color j) → vl f (x ∪ comp color j) = vl f x + dl color f j

lemma reg_local (color : Fin n → Fin c) (f : W n → Bool) (k : Fin c)
    (h : ∀ x y : W n, (∀ i, color i = k → (i ∈ x ↔ i ∈ y)) → f x = f y) : Reg color f := by
  intro x j dis
  unfold dl vl
  by_cases e : k = j
  · subst e
    have a : f (x ∪ comp color k) = f (comp color k) := by
      apply h
      intro i hi
      simp [hi]
    have b : f x = f ∅ := by
      apply h
      intro i hi
      have : i ∉ x := fun m => Finset.disjoint_left.mp dis m (by simpa using hi)
      simp [this]
    rw [a, b]
    omega
  · have a : f (x ∪ comp color j) = f x := by
      apply h
      intro i hi
      simp [hi, e]
    have b : f (comp color j) = f ∅ := by
      apply h
      intro i hi
      simp [hi, e]
    rw [a, b]
    omega

lemma reg_const (color : Fin n → Fin c) (b : Bool) : Reg color (fun _ => b) := by
  intro x j _
  simp [dl, vl]

lemma regs (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (part : ∀ V : Finset (Fin n), (∀ e∈E, e.1∈V ↔ e.2∈V) ↔
      ∀ i k, color i=color k → (i∈V ↔ k∈V)) :
    ∀ f, f ∈ rawF E ∨ f ∈ needF E → Reg color f := by
  have col : ∀ e ∈ E, color e.2 = color e.1 := by
    intro e he
    have := (part (comp color (color e.1))).mpr (fun i k hik => by simp [hik]) e he
    simpa using this
  have one : ∀ (i : Fin n) (g : Bool → Bool), Reg color (fun x => g (bit i x)) := by
    intro i g
    apply reg_local color _ (color i)
    intro x y hxy
    simp only [bit, hxy i rfl]
  have two : ∀ e ∈ E, ∀ (g : Bool → Bool → Bool),
      Reg color (fun x => g (bit e.1 x) (bit e.2 x)) := by
    intro e he g
    apply reg_local color _ (color e.1)
    intro x y hxy
    simp only [bit, hxy e.1 rfl, hxy e.2 (col e he)]
  intro f hf
  rcases hf with hf | hf
  · simp only [rawF, mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and] at hf
    rcases hf with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact reg_const color _
    · exact reg_const color _
    · exact one i id
    · exact two e he (fun a b => a == b)
    · exact two e he (fun a b => !(a == b))
  · simp only [needF, mem_union, mem_image, mem_univ, true_and] at hf
    rcases hf with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact one i (fun a => !a)
    · exact two e he (fun a b => !a && !b)
    · exact two e he (fun a b => a && !b)
    · exact two e he (fun a b => !a && b)

lemma comp_disj (color : Fin n → Fin c) {i j : Fin c} (h : i ≠ j) :
    Disjoint (comp color i) (comp color j) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rw [mem_comp] at ha hb
  exact h (ha.symm.trans hb)

lemma vl_union (color : Fin n → Fin c) (f : W n → Bool) (hf : Reg color f) (z : W n)
    (J : Finset (Fin c)) (hJ : ∀ j ∈ J, Disjoint z (comp color j)) :
    vl f (z ∪ J.biUnion (comp color)) = vl f z + ∑ j ∈ J, dl color f j := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    have d : Disjoint (z ∪ J.biUnion (comp color)) (comp color a) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_biUnion_left]
      exact ⟨hJ a (mem_insert_self _ _), fun j hj => comp_disj color (fun e => ha (e ▸ hj))⟩
    have e : z ∪ (insert a J).biUnion (comp color) =
        (z ∪ J.biUnion (comp color)) ∪ comp color a := by
      rw [Finset.biUnion_insert]
      ac_rfl
    rw [e, hf _ _ d, ih (fun j hj => hJ j (mem_insert_of_mem hj)), Finset.sum_insert ha]
    ring

lemma norm_split (color : Fin n → Fin c) (x : W n) :
    ∃ J : Finset (Fin c), (∀ j ∈ J, Disjoint (nrm color x) (comp color j)) ∧
      x = nrm color x ∪ J.biUnion (comp color) := by
  refine ⟨univ.filter (fun j => comp color j ⊆ x), ?_, ?_⟩
  · intro j hj
    rw [Finset.disjoint_left]
    intro i hi hc
    rw [mem_comp] at hc
    rw [nrm, mem_filter, hc] at hi
    exact hi.2 (mem_filter.mp hj).2
  · ext i
    simp only [nrm, mem_union, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · intro hi
      by_cases h : comp color (color i) ⊆ x
      · exact Or.inr ⟨color i, h, by simp⟩
      · exact Or.inl ⟨hi, h⟩
    · rintro (h | ⟨j, hj, hi⟩)
      · exact h.1
      · exact hj hi

def Adm (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c) (P : Finset (W n)) : Prop :=
  P.image (nrm color) = P ∧
    (∀ j, ∃ z ∈ P, Disjoint z (comp color j)) ∧
    ∀ f ∈ needF E, ∀ g : W n → Bool, (g ∈ rawF E ∨ (g ∈ needF E ∧ f ≠ g)) →
      dl color f = dl color g → ∃ z ∈ P, f z ≠ g z

lemma toNat_ne {a b : Bool} (h : a ≠ b) : ((a.toNat : Nat) : Int) ≠ (b.toNat : Int) := by
  cases a <;> cases b <;> simp_all

lemma ne_of_vl {f g : W n → Bool} {x : W n} (h : vl f x ≠ vl g x) : f x ≠ g x :=
  fun e => h (by simp only [vl, e])

lemma sep_of (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (part : ∀ V : Finset (Fin n), (∀ e∈E, e.1∈V ↔ e.2∈V) ↔
      ∀ i k, color i=color k → (i∈V ↔ k∈V))
    (A : Finset (W n)) (adm : Adm E color (A.image (nrm color)))
    (fl : flips color A) : sep E A := by
  have main : ∀ f ∈ needF E, ∀ g : W n → Bool, (g ∈ rawF E ∨ (g ∈ needF E ∧ f ≠ g)) →
      ∃ x ∈ A, f x ≠ g x := by
    intro f hf g hg
    have rf : Reg color f := regs E color part f (Or.inr hf)
    have rg : Reg color g := regs E color part g (hg.imp id And.left)
    by_cases hd : dl color f = dl color g
    · obtain ⟨z, hz, ne⟩ := adm.2.2 f hf g hg hd
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      refine ⟨x, hx, ?_⟩
      obtain ⟨J, hJ, ex⟩ := norm_split color x
      have a := vl_union color f rf _ J hJ
      have b := vl_union color g rg _ J hJ
      rw [← ex] at a b
      rw [hd] at a
      apply ne_of_vl
      have := toNat_ne ne
      change vl f (nrm color x) ≠ vl g (nrm color x) at this
      omega
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hd
      obtain ⟨x, hx, dis, hu⟩ := fl j
      by_cases h1 : f x = g x
      · refine ⟨_, hu, ne_of_vl ?_⟩
        rw [rf x j dis, rg x j dis]
        have : vl f x = vl g x := by simp only [vl, h1]
        omega
      · exact ⟨x, hx, h1⟩
  exact ⟨fun f hf g hg ne => main f hf g (Or.inr ⟨hg, ne⟩), fun f hf g hg => main f hf g (Or.inl hg)⟩

lemma forest (color : Fin n → Fin c) (onto : Function.Surjective color) (S : Finset (W n))
    (hS : S.Nonempty) (D : Finset (Fin c))
    (hD : ∀ j ∈ D, ∃ x ∈ S, Disjoint x (comp color j) ∧ x ∪ comp color j ∈ S) :
    D.card + 1 ≤ S.card := by
  induction S using Finset.strongInduction generalizing D with
  | _ S ih =>
    rcases D.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
    · simpa using hS.card_pos
    obtain ⟨x, hx, dx, ux⟩ := hD d hd
    obtain ⟨i, hi⟩ := onto d
    have ic : i ∈ comp color d := by simpa using hi
    have nd : ¬ Disjoint (x ∪ comp color d) (comp color d) := by
      rw [Finset.not_disjoint_iff]
      exact ⟨i, mem_union_right _ ic, ic⟩
    let S0 := S.filter (fun y => Disjoint y (comp color d))
    let S1 := S.filter (fun y => ¬ Disjoint y (comp color d))
    have n0 : S0.Nonempty := ⟨x, mem_filter.mpr ⟨hx, dx⟩⟩
    have n1 : S1.Nonempty := ⟨_, mem_filter.mpr ⟨ux, nd⟩⟩
    have p0 : S0 ⊂ S := Finset.filter_ssubset.mpr ⟨_, ux, nd⟩
    have p1 : S1 ⊂ S := Finset.filter_ssubset.mpr ⟨x, hx, not_not_intro dx⟩
    let has := fun (T : Finset (W n)) (j : Fin c) =>
      ∃ y ∈ T, Disjoint y (comp color j) ∧ y ∪ comp color j ∈ T
    have h0 := ih S0 p0 n0 ((D.erase d).filter (has S0)) (fun j hj => (mem_filter.mp hj).2)
    have h1 := ih S1 p1 n1 ((D.erase d).filter (has S1)) (fun j hj => (mem_filter.mp hj).2)
    have cover : D.erase d ⊆ (D.erase d).filter (has S0) ∪ (D.erase d).filter (has S1) := by
      intro j hj
      have jd : j ≠ d := (mem_erase.mp hj).1
      obtain ⟨y, hy, dy, uy⟩ := hD j (mem_erase.mp hj).2
      have iff : Disjoint (y ∪ comp color j) (comp color d) ↔ Disjoint y (comp color d) := by
        rw [Finset.disjoint_union_left]
        exact and_iff_left (comp_disj color jd)
      rw [mem_union, mem_filter, mem_filter]
      by_cases h : Disjoint y (comp color d)
      · exact Or.inl ⟨hj, y, mem_filter.mpr ⟨hy, h⟩, dy, mem_filter.mpr ⟨uy, iff.mpr h⟩⟩
      · exact Or.inr ⟨hj, y, mem_filter.mpr ⟨hy, h⟩, dy,
          mem_filter.mpr ⟨uy, fun a => h (iff.mp a)⟩⟩
    have le := (card_le_card cover).trans (card_union_le _ _)
    have split : S0.card + S1.card = S.card :=
      Finset.card_filter_add_card_filter_not _
    have de := Finset.card_erase_add_one hd
    omega

lemma norm_union (color : Fin n → Fin c) (x : W n) (j : Fin c) (dis : Disjoint x (comp color j)) :
    nrm color (x ∪ comp color j) = nrm color x := by
  ext i
  simp only [nrm, mem_filter, mem_union]
  by_cases h : color i = j
  · have ic : i ∈ comp color j := by simpa using h
    have nx : i ∉ x := fun m => Finset.disjoint_left.mp dis m ic
    rw [h]
    simp [nx, ic]
  · have ni : i ∉ comp color j := by simpa using h
    have : comp color (color i) ⊆ x ∪ comp color j ↔ comp color (color i) ⊆ x := by
      constructor
      · intro s a ha
        rcases mem_union.mp (s ha) with m | m
        · exact m
        · exact absurd m (Finset.disjoint_left.mp (comp_disj color h) ha)
      · exact fun s => s.trans subset_union_left
    rw [this]
    simp [ni]

end Graph

lemma sufficiency {n c b : Nat} (menu : Nat → Prop)
    (cond : ∀ l : Nat, l ≤ c → ∀ m : Fin l → Nat, (∀ h, 2 ≤ m h ∧ menu (m h)) →
      min c (∑ h : Fin l, dg (m h) (m h)) ≤ b + ∑ h : Fin l, (m h - 1))
    (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (onto : Function.Surjective color) (sorted : ∀ e∈E, e.1<e.2)
    (part : ∀ V : Finset (Fin n), (∀ e∈E, e.1∈V ↔ e.2∈V) ↔
      ∀ i k, color i=color k → (i∈V ↔ k∈V))
    (P : Finset (W n)) (M : W n → Nat) (hM : ∀ z ∈ P, 0 < M z ∧ menu (M z))
    (adm : Adm E color P)
    (hall : ∀ T : Finset (Fin c), T.card ≤ P.sum (fun z => dg (M z)
      ((T.filter (fun j => Disjoint z (comp color j))).card))) :
    ∃ w : W n → Nat,
      (univ.filter (fun x : W n => 0 < w x)).image (nrm color) = P ∧
      keepsF E color (univ.filter (fun x : W n => 0 < w x)) ∧
      (∀ z ∈ P, M z ≤ (univ.filter (fun x : W n => nrm color x = z)).sum w) ∧
      (∑ x, w x) ≤ P.sum M + b := by
  let nb := fun j : Fin c => P.filter (fun z => Disjoint z (comp color j))
  let t : Fin c → Finset ((W n × Nat) ⊕ Nat) := fun j =>
    ((nb j).biUnion (fun z => (range (M z - 1)).image (Prod.mk z))).disjSum (range b)
  have hallt : ∀ T : Finset (Fin c), T.card ≤ (T.biUnion t).card := by
    intro T
    rcases T.eq_empty_or_nonempty with rfl | ⟨j0, hj0⟩
    · simp
    let N := T.biUnion nb
    have eq : T.biUnion t =
        (N.biUnion (fun z => (range (M z - 1)).image (Prod.mk z))).disjSum (range b) := by
      ext s
      rcases s with s | s
      · simp only [t, N, mem_biUnion, inl_mem_disjSum]
        constructor
        · rintro ⟨j, hj, z, hz, h⟩
          exact ⟨z, ⟨j, hj, hz⟩, h⟩
        · rintro ⟨z, ⟨j, hj, hz⟩, h⟩
          exact ⟨j, hj, z, hz, h⟩
      · simp only [t, mem_biUnion, inr_mem_disjSum]
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨j0, hj0, h⟩⟩
    have count : (N.biUnion (fun z => (range (M z - 1)).image (Prod.mk z))).card =
        ∑ z ∈ N, (M z - 1) := by
      rw [card_biUnion]
      · apply sum_congr rfl
        intro z _
        rw [card_image_of_injective _ (Prod.mk_right_injective z), card_range]
      · intro a _ d _ ne
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        obtain ⟨_, _, e1⟩ := mem_image.mp h1
        obtain ⟨_, _, e2⟩ := mem_image.mp h2
        exact ne (congrArg Prod.fst (e1.trans e2.symm))
    rw [eq, card_disjSum, count, card_range]
    have NP : N ⊆ P := by
      intro z hz
      obtain ⟨j, _, h⟩ := mem_biUnion.mp hz
      exact (mem_filter.mp h).1
    let N2 := N.filter (fun z => 2 ≤ M z)
    have big : T.card ≤ ∑ z ∈ N2, dg (M z) (M z) := by
      have s1 : P.sum (fun z => dg (M z) ((T.filter (fun j => Disjoint z (comp color j))).card)) =
          N.sum (fun z => dg (M z) ((T.filter (fun j => Disjoint z (comp color j))).card)) := by
        symm
        apply sum_subset NP
        intro z hz hn
        have : T.filter (fun j => Disjoint z (comp color j)) = ∅ := by
          rw [filter_eq_empty_iff]
          intro j hj d
          exact hn (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hz, d⟩⟩)
        rw [this]
        simp [dg]
      have s2 : ∑ z ∈ N2, dg (M z) (M z) = ∑ z ∈ N, dg (M z) (M z) := by
        apply sum_filter_of_ne
        intro z hz ne
        have p := (hM z (NP hz)).1
        by_contra h
        have e : M z = 1 := by omega
        exact ne (by rw [e]; exact cap_one)
      rw [s2]
      exact (hall T).trans (s1.le.trans (sum_le_sum (fun z _ => dg_le_cap _ _)))
    have : ∃ Q ⊆ N2, Q.card ≤ T.card ∧ T.card ≤ ∑ z ∈ Q, dg (M z) (M z) := by
      by_cases h : N2.card ≤ T.card
      · exact ⟨N2, Subset.rfl, h, big⟩
      · obtain ⟨Q, hQ, card⟩ := exists_subset_card_eq (le_of_not_ge h)
        refine ⟨Q, hQ, card.le, ?_⟩
        have : ∑ _z ∈ Q, 1 ≤ ∑ z ∈ Q, dg (M z) (M z) :=
          sum_le_sum (fun z hz => cap_pos (mem_filter.mp (hQ hz)).2)
        simpa [card] using this
    obtain ⟨Q, hQ, qc, qs⟩ := this
    have Tc : T.card ≤ c := (card_le_univ T).trans (by simp)
    have reind : ∀ F : W n → Nat, ∑ h : Fin Q.card, F (Q.equivFin.symm h).val = ∑ z ∈ Q, F z := by
      intro F
      rw [Equiv.sum_comp Q.equivFin.symm (fun q : Q => F q.val)]
      exact sum_coe_sort Q F
    have := cond Q.card (qc.trans Tc) (fun h => M (Q.equivFin.symm h).val) (fun h => by
      have mem := hQ (Q.equivFin.symm h).property
      obtain ⟨a, d⟩ := mem_filter.mp mem
      exact ⟨d, (hM _ (NP a)).2⟩)
    rw [reind (fun z => dg (M z) (M z)), reind (fun z => M z - 1)] at this
    have mono : ∑ z ∈ Q, (M z - 1) ≤ ∑ z ∈ N, (M z - 1) :=
      sum_le_sum_of_subset (hQ.trans (filter_subset _ _))
    have := le_min Tc qs
    omega
  obtain ⟨f, finj, fmem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hallt
  have own : ∀ j, ∃ z ∈ P, Disjoint z (comp color j) ∧
      ∀ s, f j = Sum.inl s → s.1 = z ∧ s.2 < M z - 1 := by
    intro j
    have m := fmem j
    rcases h : f j with s | s
    · rw [h] at m
      simp only [t, inl_mem_disjSum, mem_biUnion, mem_image] at m
      obtain ⟨z, hz, k, hk, e⟩ := m
      refine ⟨z, (mem_filter.mp hz).1, (mem_filter.mp hz).2, ?_⟩
      intro s' hs
      cases hs
      subst e
      exact ⟨rfl, mem_range.mp hk⟩
    · obtain ⟨z, hz, d⟩ := adm.2.1 j
      exact ⟨z, hz, d, fun s' hs => by cases hs⟩
  choose o oP od oslot using own
  have normz : ∀ z ∈ P, nrm color z = z := by
    intro z hz
    rw [← adm.1] at hz
    obtain ⟨y, _, rfl⟩ := mem_image.mp hz
    unfold nrm
    apply filter_true_of_mem
    intro i hi s
    obtain ⟨hy, ns⟩ := mem_filter.mp hi
    exact ns (s.trans (filter_subset _ _))
  let owned := fun z : W n => univ.filter (fun j : Fin c => o j = z)
  let S := fun z : W n => insert z ((owned z).image (fun j => z ∪ comp color j))
  have normS : ∀ z ∈ P, ∀ x ∈ S z, nrm color x = z := by
    intro z hz x hx
    rcases mem_insert.mp hx with rfl | h
    · exact normz _ hz
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      have e : o j = z := (mem_filter.mp hj).2
      rw [norm_union color z j (e ▸ od j), normz z hz]
  let w : W n → Nat := fun x =>
    if nrm color x ∈ P ∧ x ∈ S (nrm color x) then
      (if x = nrm color x then 1 + (M x - (S x).card) else 1)
    else 0
  have wpos : ∀ x, 0 < w x ↔ nrm color x ∈ P ∧ x ∈ S (nrm color x) := by
    intro x
    simp only [w]
    split
    · rename_i h
      refine iff_of_true ?_ h
      split <;> omega
    · rename_i h
      exact iff_of_false (lt_irrefl 0) h
  have inA : ∀ z ∈ P, ∀ x ∈ S z, x ∈ univ.filter (fun x : W n => 0 < w x) := by
    intro z hz x hx
    rw [mem_filter, wpos, normS z hz x hx]
    exact ⟨mem_univ _, hz, hx⟩
  have img : (univ.filter (fun x : W n => 0 < w x)).image (nrm color) = P := by
    ext z
    rw [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ((wpos x).mp (mem_filter.mp hx).2).1
    · intro hz
      exact ⟨z, inA z hz z (mem_insert_self _ _), normz z hz⟩
  have fl : flips color (univ.filter (fun x : W n => 0 < w x)) := by
    intro j
    refine ⟨o j, inA _ (oP j) _ (mem_insert_self _ _), od j, inA _ (oP j) _ ?_⟩
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, rfl⟩))
  have fibre : ∀ z ∈ P, (univ.filter (fun x : W n => nrm color x = z)).sum w =
      (S z).card + (M z - (S z).card) := by
    intro z hz
    have e1 : (univ.filter (fun x : W n => nrm color x = z)).sum w = (S z).sum w := by
      symm
      apply sum_subset
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, normS z hz x hx⟩
      · intro x hx hn
        have e : nrm color x = z := (mem_filter.mp hx).2
        by_contra h
        have := (wpos x).mp (Nat.pos_of_ne_zero h)
        rw [e] at this
        exact hn this.2
    have e2 : ∀ x ∈ S z, w x = 1 + (if x = z then M z - (S z).card else 0) := by
      intro x hx
      have e := normS z hz x hx
      simp only [w, e]
      rw [if_pos ⟨hz, hx⟩]
      by_cases h : x = z
      · subst h
        simp
      · simp [h]
    rw [e1, sum_congr rfl e2, sum_add_distrib, sum_ite_eq', if_pos (show z ∈ S z from mem_insert_self _ _)]
    simp
  let extra := univ.filter (fun j : Fin c => ∃ s, f j = Sum.inr s)
  have extra_le : extra.card ≤ b := by
    have : extra.image f ⊆ (range b).image Sum.inr := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      obtain ⟨s, hs⟩ := (mem_filter.mp hj).2
      have m := fmem j
      rw [hs] at m ⊢
      simp only [t, inr_mem_disjSum] at m
      exact mem_image_of_mem _ m
    have := card_le_card this
    rw [card_image_of_injective _ finj, card_image_of_injective _ Sum.inr_injective,
      card_range] at this
    exact this
  have cost : ∀ z ∈ P, (S z).card + (M z - (S z).card) ≤
      M z + (extra.filter (fun j => o j = z)).card := by
    intro z hz
    have pm := (hM z hz).1
    have sc : (S z).card ≤ (owned z).card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
    have paid : ((owned z).filter (fun j => ¬ ∃ s, f j = Sum.inr s)).card ≤ M z - 1 := by
      have : ((owned z).filter (fun j => ¬ ∃ s, f j = Sum.inr s)).image f ⊆
          (range (M z - 1)).image (fun k => Sum.inl (z, k)) := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
        obtain ⟨ho, nr⟩ := mem_filter.mp hj
        have e : o j = z := (mem_filter.mp ho).2
        rcases h : f j with s | s
        · have := oslot j s h
          rw [e] at this
          refine mem_image.mpr ⟨s.2, mem_range.mpr this.2, ?_⟩
          rw [← this.1]
        · exact absurd ⟨s, h⟩ nr
      have := (card_le_card this).trans card_image_le
      rwa [card_image_of_injective _ finj, card_range] at this
    have split := card_filter_add_card_filter_not (s := owned z) (fun j => ∃ s, f j = Sum.inr s)
    have eq : (owned z).filter (fun j => ∃ s, f j = Sum.inr s) =
        extra.filter (fun j => o j = z) := by
      ext j
      simp [owned, extra, and_comm]
    rw [eq] at split
    omega
  refine ⟨w, img, ?_, ?_, ?_⟩
  · rw [key E color onto sorted part]
    exact ⟨fl, sep_of E color part _ (by rw [img]; exact adm) fl⟩
  · intro z hz
    rw [fibre z hz]
    omega
  · have tot : ∑ x, w x = ∑ z ∈ P, (univ.filter (fun x : W n => nrm color x = z)).sum w := by
      symm
      rw [sum_fiberwise_eq_sum_filter]
      apply sum_filter_of_ne
      intro x _ ne
      exact ((wpos x).mp (Nat.pos_of_ne_zero ne)).1
    rw [tot]
    have s1 := sum_le_sum (s := P) (fun z hz => (fibre z hz).le.trans (cost z hz))
    rw [sum_add_distrib] at s1
    have eM : ∑ z ∈ P, M z = P.sum M := rfl
    rw [eM] at s1
    have s2 : ∑ z ∈ P, (extra.filter (fun j => o j = z)).card ≤ extra.card := by
      rw [← card_eq_sum_card_fiberwise (fun j _ => oP j)]
    omega

lemma groups {ι α : Type} [DecidableEq ι] [DecidableEq α] (cap : ι → Nat) (s : Finset ι) :
    ∀ U : Finset α, ∃ G : ι → Finset α,
      (∀ h ∈ s, G h ⊆ U ∧ (G h).card ≤ cap h) ∧
      (∀ h ∈ s, ∀ k ∈ s, h ≠ k → Disjoint (G h) (G k)) ∧
      (s.biUnion G).card = min U.card (∑ h ∈ s, cap h) := by
  induction s using Finset.induction_on with
  | empty => intro U; exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    intro U
    obtain ⟨V, hV, Vc⟩ := exists_subset_card_eq (min_le_left U.card (cap a))
    obtain ⟨G, g1, g2, g3⟩ := ih (U \ V)
    have ne : ∀ h ∈ s, h ≠ a := fun h hh e => ha (e ▸ hh)
    have off : ∀ h ∈ s, Disjoint V (G h) := fun h hh =>
      disjoint_sdiff.mono_right (g1 h hh).1
    have at_a : Function.update G a V a = V := Function.update_self _ _ _
    have at_s : ∀ h ∈ s, Function.update G a V h = G h := fun h hh =>
      Function.update_of_ne (ne h hh) _ _
    refine ⟨Function.update G a V, ?_, ?_, ?_⟩
    · intro h hh
      rcases mem_insert.mp hh with rfl | hh
      · rw [at_a]
        exact ⟨hV, Vc.le.trans (min_le_right _ _)⟩
      · rw [at_s h hh]
        exact ⟨(g1 h hh).1.trans sdiff_subset, (g1 h hh).2⟩
    · intro h hh k hk hk'
      rcases mem_insert.mp hh with e | hh <;> rcases mem_insert.mp hk with e' | hk
      · exact absurd (e.trans e'.symm) hk'
      · rw [e, at_a, at_s k hk]
        exact off k hk
      · rw [e', at_a, at_s h hh]
        exact (off h hh).symm
      · rw [at_s h hh, at_s k hk]
        exact g2 h hh k hk hk'
    · have e : (insert a s).biUnion (Function.update G a V) = V ∪ s.biUnion G := by
        rw [biUnion_insert, at_a]
        congr 1
        ext x
        simp only [mem_biUnion]
        exact exists_congr (fun h => and_congr_right (fun hh => by rw [at_s h hh]))
      have d : Disjoint V (s.biUnion G) := (disjoint_biUnion_right _ _ _).mpr off
      rw [e, card_union_of_disjoint d, g3, card_sdiff_of_subset hV, sum_insert ha, Vc]
      have := card_le_card hV
      omega

section Matching

variable (c : Nat)

def lo (k : Fin c) : Fin (2*c) := ⟨2*k.val, by omega⟩
def hi (k : Fin c) : Fin (2*c) := ⟨2*k.val+1, by omega⟩
def col (i : Fin (2*c)) : Fin c := ⟨i.val/2, by omega⟩
def Ed : Finset (Fin (2*c) × Fin (2*c)) := univ.image (fun k => (lo c k, hi c k))
def row (B F : Finset (Fin c)) : W (2*c) :=
  univ.filter (fun i => col c i ∉ F ∧ (i.val % 2 = 0 ↔ col c i ∈ B))

variable {c}

lemma col_lo (k : Fin c) : col c (lo c k) = k := by
  ext
  simp only [col, lo]
  omega

lemma col_hi (k : Fin c) : col c (hi c k) = k := by
  ext
  simp only [col, hi]
  omega

lemma ends (i : Fin (2*c)) : i = lo c (col c i) ∨ i = hi c (col c i) := by
  simp only [Fin.ext_iff, lo, hi, col]
  omega

lemma mem_lo (B F : Finset (Fin c)) (k : Fin c) : lo c k ∈ row c B F ↔ k ∉ F ∧ k ∈ B := by
  have e : (lo c k).val % 2 = 0 := by simp [lo]
  simp only [row, mem_filter, mem_univ, true_and, col_lo, e, true_iff]

lemma mem_hi (B F : Finset (Fin c)) (k : Fin c) : hi c k ∈ row c B F ↔ k ∉ F ∧ k ∉ B := by
  have e : ¬ (hi c k).val % 2 = 0 := by simp only [hi]; omega
  simp only [row, mem_filter, mem_univ, true_and, col_hi, e, false_iff]

lemma row_free (B F : Finset (Fin c)) (j : Fin c) :
    Disjoint (row c B F) (comp (col c) j) ↔ j ∈ F := by
  rw [Finset.disjoint_left]
  constructor
  · intro h
    by_contra n
    by_cases b : j ∈ B
    · exact h ((mem_lo B F j).mpr ⟨n, b⟩) (by simp [col_lo])
    · exact h ((mem_hi B F j).mpr ⟨n, b⟩) (by simp [col_hi])
  · intro h i hr hc
    rw [mem_comp] at hc
    simp only [row, mem_filter, mem_univ, true_and] at hr
    exact hr.1 (hc ▸ h)

lemma row_norm (B F : Finset (Fin c)) : nrm (col c) (row c B F) = row c B F := by
  unfold nrm
  apply filter_true_of_mem
  intro i _ s
  have a := (mem_lo B F _).mp (s (show lo c (col c i) ∈ comp (col c) (col c i) by simp [col_lo]))
  have b := (mem_hi B F _).mp (s (show hi c (col c i) ∈ comp (col c) (col c i) by simp [col_hi]))
  exact b.2 a.2

lemma onto_col : Function.Surjective (col c) := fun k => ⟨lo c k, col_lo k⟩

lemma sorted_Ed : ∀ e ∈ Ed c, e.1 < e.2 := by
  intro e he
  obtain ⟨k, _, rfl⟩ := mem_image.mp he
  simp [lo, hi, Fin.lt_def]

lemma part_Ed : ∀ V : Finset (Fin (2*c)), (∀ e∈Ed c, e.1∈V ↔ e.2∈V) ↔
    ∀ i k, col c i=col c k → (i∈V ↔ k∈V) := by
  intro V
  constructor
  · intro h i k e
    have pair : ∀ a : Fin c, lo c a ∈ V ↔ hi c a ∈ V := fun a =>
      h (lo c a, hi c a) (mem_image_of_mem _ (mem_univ a))
    have tl : ∀ x : Fin (2*c), x ∈ V ↔ lo c (col c x) ∈ V := by
      intro x
      rcases ends x with h' | h'
      · exact iff_of_eq (congrArg (· ∈ V) h')
      · exact (iff_of_eq (congrArg (· ∈ V) h')).trans (pair _).symm
    rw [tl i, tl k, e]
  · intro h e he
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    exact h _ _ (by rw [col_lo, col_hi])

lemma dl_neg (i : Fin (2*c)) :
    dl (col c) (neg i) = fun j => if col c i = j then -1 else 0 := by
  funext j
  by_cases h : col c i = j <;> simp [dl, vl, neg, bit, h]

lemma dl_nn (k : Fin c) :
    dl (col c) (fun x => neg (lo c k) x && neg (hi c k) x) = fun j => if k = j then -1 else 0 := by
  funext j
  by_cases h : k = j <;> simp [dl, vl, neg, bit, col_lo, col_hi, h]

lemma dl_pn (k : Fin c) :
    dl (col c) (fun x => bit (lo c k) x && neg (hi c k) x) = fun _ => 0 := by
  funext j
  by_cases h : k = j <;> simp [dl, vl, neg, bit, col_lo, col_hi, h]

lemma dl_np (k : Fin c) :
    dl (col c) (fun x => neg (lo c k) x && bit (hi c k) x) = fun _ => 0 := by
  funext j
  by_cases h : k = j <;> simp [dl, vl, neg, bit, col_lo, col_hi, h]

lemma dl_bit (i : Fin (2*c)) :
    dl (col c) (bit i) = fun j => if col c i = j then 1 else 0 := by
  funext j
  by_cases h : col c i = j <;> simp [dl, vl, bit, h]

lemma mixed_sep (P : Finset (W (2*c))) (hP : ∀ B : Finset (Fin c), row c B ∅ ∈ P) :
    ∀ f ∈ needF (Ed c), ∀ g : W (2*c) → Bool,
      (g ∈ rawF (Ed c) ∨ (g ∈ needF (Ed c) ∧ f ≠ g)) →
      dl (col c) f = dl (col c) g → ∃ z ∈ P, f z ≠ g z := by
  intro f hf g hg hd
  have use : ∀ B : Finset (Fin c), f (row c B ∅) ≠ g (row c B ∅) → ∃ z ∈ P, f z ≠ g z :=
    fun B h => ⟨_, hP B, h⟩
  have blo : ∀ (B : Finset (Fin c)) k, bit (lo c k) (row c B ∅) = decide (k ∈ B) := by
    intro B k
    simp [bit, mem_lo]
  have bhi : ∀ (B : Finset (Fin c)) k, bit (hi c k) (row c B ∅) = !decide (k ∈ B) := by
    intro B k
    simp [bit, mem_hi]
  have nlo : ∀ (B : Finset (Fin c)) k, neg (lo c k) (row c B ∅) = !decide (k ∈ B) := by
    intro B k
    rw [neg, blo]
  have nhi : ∀ (B : Finset (Fin c)) k, neg (hi c k) (row c B ∅) = decide (k ∈ B) := by
    intro B k
    rw [neg, bhi, Bool.not_not]
  have needc : ∀ h : W (2*c) → Bool, h ∈ needF (Ed c) →
      (∃ i, h = neg i) ∨ (∃ k, h = fun x => neg (lo c k) x && neg (hi c k) x) ∨
      (∃ k, h = fun x => bit (lo c k) x && neg (hi c k) x) ∨
      (∃ k, h = fun x => neg (lo c k) x && bit (hi c k) x) := by
    intro h hh
    simp only [needF, Ed, image_image, mem_union, mem_image, mem_univ, true_and,
      Function.comp_def] at hh
    rcases hh with ((⟨i, e⟩ | ⟨k, e⟩) | ⟨k, e⟩) | ⟨k, e⟩
    · exact Or.inl ⟨i, e.symm⟩
    · exact Or.inr (Or.inl ⟨k, e.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k, e.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k, e.symm⟩))
  have rawc : ∀ h : W (2*c) → Bool, h ∈ rawF (Ed c) →
      (∃ v : Bool, h = fun _ => v) ∨ (∃ i, h = bit i) ∨
      (∃ v : Bool, ∀ B : Finset (Fin c), h (row c B ∅) = v) ∧ dl (col c) h = fun _ => 0 := by
    intro h hh
    simp only [rawF, Ed, image_image, mem_union, mem_insert, mem_singleton, mem_image, mem_univ,
      true_and, Function.comp_def] at hh
    rcases hh with (((e | e) | ⟨i, e⟩) | ⟨k, e⟩) | ⟨k, e⟩
    · exact Or.inl ⟨_, e⟩
    · exact Or.inl ⟨_, e⟩
    · exact Or.inr (Or.inl ⟨i, e.symm⟩)
    · refine Or.inr (Or.inr ⟨⟨false, fun B => ?_⟩, ?_⟩)
      · rw [← e]
        simp [same, blo, bhi]
      · rw [← e]
        funext j
        by_cases h : k = j <;> simp [dl, vl, same, bit, col_lo, col_hi, h]
    · refine Or.inr (Or.inr ⟨⟨true, fun B => ?_⟩, ?_⟩)
      · rw [← e]
        simp [same, blo, bhi]
      · rw [← e]
        funext j
        by_cases h : k = j <;> simp [dl, vl, same, bit, col_lo, col_hi, h]
  have negrow : ∀ i : Fin (2*c), ∃ v : Bool,
      ∀ B : Finset (Fin c), decide (col c i ∈ B) = v → neg i (row c B ∅) = true := by
    intro i
    rcases ends i with h | h
    · refine ⟨false, fun B hB => ?_⟩
      rw [congrArg (fun a => neg a (row c B ∅)) h, nlo, hB]
      rfl
    · refine ⟨true, fun B hB => ?_⟩
      rw [congrArg (fun a => neg a (row c B ∅)) h, nhi, hB]
  have pick : ∀ (k : Fin c) (v : Bool), ∃ B : Finset (Fin c), decide (k ∈ B) = v := by
    intro k v
    cases v
    · exact ⟨∅, by simp⟩
    · exact ⟨univ, by simp⟩
  have negnn : ∀ (i : Fin (2*c)) (k : Fin c), ∃ B : Finset (Fin c),
      neg i (row c B ∅) ≠ (neg (lo c k) (row c B ∅) && neg (hi c k) (row c B ∅)) := by
    intro i k
    obtain ⟨v, hv⟩ := negrow i
    obtain ⟨B, hB⟩ := pick (col c i) v
    refine ⟨B, ?_⟩
    rw [hv B hB, nlo, nhi]
    cases decide (k ∈ B) <;> simp
  have colne : ∀ (a d : Fin c), (fun j => if a = j then (-1 : Int) else 0) =
      (fun j => if d = j then -1 else 0) → d = a := by
    intro a d h
    have := congrFun h a
    by_contra n
    simp [n] at this
  have nz : ∀ a : Fin c, (fun j => if a = j then (-1 : Int) else 0) ≠ fun _ => 0 := by
    intro a h
    have := congrFun h a
    simp at this
  have np1 : ∀ a d : Fin c, (fun j => if a = j then (-1 : Int) else 0) ≠
      fun j => if d = j then 1 else 0 := by
    intro a d h
    have := congrFun h a
    by_cases e : d = a <;> simp [e] at this
  have flat : ∀ k : Fin c, (∀ B, f (row c B ∅) = decide (k ∈ B)) →
      ∀ v : Bool, (∀ B, g (row c B ∅) = v) → ∃ z ∈ P, f z ≠ g z := by
    intro k fk v gv
    obtain ⟨B, hB⟩ := pick k (!v)
    apply use B
    rw [fk, gv, hB]
    cases v <;> simp
  have flat' : ∀ k : Fin c, (∀ B, f (row c B ∅) = !decide (k ∈ B)) →
      ∀ v : Bool, (∀ B, g (row c B ∅) = v) → ∃ z ∈ P, f z ≠ g z := by
    intro k fk v gv
    obtain ⟨B, hB⟩ := pick k v
    apply use B
    rw [fk, gv, hB]
    cases v <;> simp
  have two : ∀ a d : Fin c, a ≠ d → ∀ u v : Bool, ∃ B : Finset (Fin c),
      decide (a ∈ B) = u ∧ decide (d ∈ B) = v := by
    intro a d ne u v
    refine ⟨(if u then {a} else ∅) ∪ (if v then {d} else ∅), ?_, ?_⟩ <;>
      cases u <;> cases v <;> simp [ne, ne.symm]
  rcases needc f hf with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [dl_neg] at hd
    rcases hg with hr | ⟨hn, ne⟩
    · rcases rawc g hr with ⟨v, rfl⟩ | ⟨a, rfl⟩ | ⟨_, z⟩
      · exact absurd (hd.trans (show dl (col c) (fun _ => v) = fun _ => 0 by
          funext j; simp [dl, vl])) (nz _)
      · rw [dl_bit] at hd
        exact absurd hd (np1 _ _)
      · exact absurd (hd.trans z) (nz _)
    · rcases needc g hn with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
      · rw [dl_neg] at hd
        have e := colne _ _ hd
        have ia : i ≠ a := fun h => ne (by rw [h])
        have ei := ends i
        have ea := ends a
        rw [e] at ea
        apply use ∅
        rcases ei with ei | ei <;> rcases ea with ea | ea
        · exact absurd (ei.trans ea.symm) ia
        · rw [congrArg (fun t => neg t (row c ∅ ∅)) ei, congrArg (fun t => neg t (row c ∅ ∅)) ea,
            nlo, nhi]
          simp
        · rw [congrArg (fun t => neg t (row c ∅ ∅)) ei, congrArg (fun t => neg t (row c ∅ ∅)) ea,
            nlo, nhi]
          simp
        · exact absurd (ei.trans ea.symm) ia
      · obtain ⟨B, h⟩ := negnn i a
        exact use B h
      · rw [dl_pn] at hd
        exact absurd hd (nz _)
      · rw [dl_np] at hd
        exact absurd hd (nz _)
  · rw [dl_nn] at hd
    rcases hg with hr | ⟨hn, ne⟩
    · rcases rawc g hr with ⟨v, rfl⟩ | ⟨a, rfl⟩ | ⟨_, z⟩
      · exact absurd (hd.trans (show dl (col c) (fun _ => v) = fun _ => 0 by
          funext j; simp [dl, vl])) (nz _)
      · rw [dl_bit] at hd
        exact absurd hd (np1 _ _)
      · exact absurd (hd.trans z) (nz _)
    · rcases needc g hn with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
      · obtain ⟨B, h⟩ := negnn a k
        exact use B h.symm
      · rw [dl_nn] at hd
        have e := colne _ _ hd
        exact absurd (by rw [e]) ne
      · rw [dl_pn] at hd
        exact absurd hd (nz _)
      · rw [dl_np] at hd
        exact absurd hd (nz _)
  · have fk : ∀ B : Finset (Fin c),
        (bit (lo c k) (row c B ∅) && neg (hi c k) (row c B ∅)) = decide (k ∈ B) := by
      intro B
      rw [blo, nhi, Bool.and_self]
    rw [dl_pn] at hd
    rcases hg with hr | ⟨hn, ne⟩
    · rcases rawc g hr with ⟨v, rfl⟩ | ⟨a, rfl⟩ | ⟨⟨v, gv⟩, _⟩
      · exact flat k fk v (fun _ => rfl)
      · rw [dl_bit] at hd
        have := congrFun hd (col c a)
        simp at this
      · exact flat k fk v gv
    · rcases needc g hn with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
      · rw [dl_neg] at hd
        exact absurd hd.symm (nz _)
      · rw [dl_nn] at hd
        exact absurd hd.symm (nz _)
      · have ka : k ≠ a := fun h => ne (by rw [h])
        obtain ⟨B, h1, h2⟩ := two k a ka true false
        apply use B
        beta_reduce
        rw [fk, blo, nhi, h1, h2]
        simp
      · by_cases ka : k = a
        · apply use ∅
          beta_reduce
          rw [fk, nlo, bhi, ← ka]
          simp
        · obtain ⟨B, h1, h2⟩ := two k a ka true true
          apply use B
          beta_reduce
          rw [fk, nlo, bhi, h1, h2]
          simp
  · have fk : ∀ B : Finset (Fin c),
        (neg (lo c k) (row c B ∅) && bit (hi c k) (row c B ∅)) = !decide (k ∈ B) := by
      intro B
      rw [nlo, bhi, Bool.and_self]
    rw [dl_np] at hd
    rcases hg with hr | ⟨hn, ne⟩
    · rcases rawc g hr with ⟨v, rfl⟩ | ⟨a, rfl⟩ | ⟨⟨v, gv⟩, _⟩
      · exact flat' k fk v (fun _ => rfl)
      · rw [dl_bit] at hd
        have := congrFun hd (col c a)
        simp at this
      · exact flat' k fk v gv
    · rcases needc g hn with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
      · rw [dl_neg] at hd
        exact absurd hd.symm (nz _)
      · rw [dl_nn] at hd
        exact absurd hd.symm (nz _)
      · by_cases ka : k = a
        · apply use ∅
          beta_reduce
          rw [fk, blo, nhi, ← ka]
          simp
        · obtain ⟨B, h1, h2⟩ := two k a ka false false
          apply use B
          beta_reduce
          rw [fk, blo, nhi, h1, h2]
          simp
      · have ka : k ≠ a := fun h => ne (by rw [h])
        obtain ⟨B, h1, h2⟩ := two k a ka true false
        apply use B
        beta_reduce
        rw [fk, nlo, bhi, h1, h2]
        simp

end Matching

lemma necessity {c b : Nat} (menu : Nat → Prop)
    (g : ∀ (P : Finset (W (2*c))) (M : W (2*c) → Nat),
      (∀ z ∈ P, 0 < M z ∧ menu (M z)) → Adm (Ed c) (col c) P →
      (∀ T : Finset (Fin c), T.card ≤ P.sum (fun z => dg (M z)
        ((T.filter (fun j => Disjoint z (comp (col c) j))).card))) →
      ∃ w : W (2*c) → Nat,
        (univ.filter (fun x : W (2*c) => 0 < w x)).image (nrm (col c)) = P ∧
        keepsF (Ed c) (col c) (univ.filter (fun x : W (2*c) => 0 < w x)) ∧
        (∀ z ∈ P, M z ≤ (univ.filter (fun x : W (2*c) => nrm (col c) x = z)).sum w) ∧
        (∑ x, w x) ≤ P.sum M + b)
    (l : Nat) (m : Fin l → Nat) (hm : ∀ h, 2 ≤ m h ∧ menu (m h)) :
    min c (∑ h : Fin l, dg (m h) (m h)) ≤ b + ∑ h : Fin l, (m h - 1) := by
  rcases Nat.eq_zero_or_pos l with rfl | lpos
  · simp
  let h0 : Fin l := ⟨0, lpos⟩
  let m0 := m h0
  obtain ⟨G, g1, g2, g3⟩ := groups (α := Fin c) (fun h => dg (m h) (m h)) univ univ
  rw [card_univ, Fintype.card_fin] at g3
  let T := (univ : Finset (Fin l)).biUnion G
  let H := univ.filter (fun h : Fin l => (G h).Nonempty)
  let zr := fun h : Fin l => row c univ (G h)
  let zs := fun j : Fin c => row c univ {j}
  let P0 := (univ : Finset (Finset (Fin c))).image (fun B => row c B ∅)
  let P1 := H.image zr
  let P2 := (univ \ T).image zs
  let P := P0 ∪ P1 ∪ P2
  let M : W (2*c) → Nat := fun z => if h : ∃ h ∈ H, zr h = z then m h.choose else m0
  have free_eq : ∀ B F B' F', row c B F = row c B' F' → F = F' := by
    intro B F B' F' e
    ext j
    rw [← row_free B F j, ← row_free B' F' j, e]
  have inj : Set.InjOn zr H := by
    intro a ha d hd e
    have eG : G a = G d := free_eq _ _ _ _ e
    by_contra ne
    have dis := g2 a (mem_univ _) d (mem_univ _) ne
    rw [← eG, disjoint_self] at dis
    exact (mem_filter.mp ha).2.ne_empty dis
  have Mr : ∀ h ∈ H, M (zr h) = m h := by
    intro h hh
    have ex : ∃ k ∈ H, zr k = zr h := ⟨h, hh, rfl⟩
    simp only [M, dif_pos ex]
    rw [inj ex.choose_spec.1 hh ex.choose_spec.2]
  have GT : ∀ h, G h ⊆ T := fun h => subset_biUnion_of_mem G (mem_univ h)
  have Ms : ∀ j ∉ T, M (zs j) = m0 := by
    intro j hj
    have : ¬ ∃ h ∈ H, zr h = zs j := by
      rintro ⟨h, _, e⟩
      have eG : G h = {j} := free_eq _ _ _ _ e
      exact hj (GT h (by rw [eG]; exact mem_singleton_self _))
    simp only [M, dif_neg this]
  have Mp : ∀ z, 2 ≤ M z ∧ menu (M z) := by
    intro z
    simp only [M]
    split
    · exact hm _
    · exact hm _
  have inP0 : ∀ B, row c B ∅ ∈ P := fun B =>
    mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have rows : ∀ z ∈ P, ∃ B F, z = row c B F := by
    intro z hz
    simp only [P, mem_union] at hz
    rcases hz with (h | h) | h
    all_goals
      obtain ⟨a, _, rfl⟩ := mem_image.mp h
      exact ⟨_, _, rfl⟩
  have normP : ∀ z ∈ P, nrm (col c) z = z := by
    intro z hz
    obtain ⟨B, F, rfl⟩ := rows z hz
    exact row_norm B F
  have adm : Adm (Ed c) (col c) P := by
    refine ⟨?_, ?_, mixed_sep P inP0⟩
    · conv_rhs => rw [← image_id (s := P)]
      exact image_congr (fun z hz => normP z hz)
    · intro j
      by_cases hj : j ∈ T
      · obtain ⟨h, _, hG⟩ := mem_biUnion.mp hj
        refine ⟨zr h, ?_, (row_free _ _ _).mpr hG⟩
        exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _
          (mem_filter.mpr ⟨mem_univ _, j, hG⟩)))
      · refine ⟨zs j, ?_, (row_free _ _ _).mpr (mem_singleton_self _)⟩
        exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _, hj⟩))
  have filt : ∀ (X : Finset (Fin c)) B F,
      X.filter (fun j => Disjoint (row c B F) (comp (col c) j)) = X ∩ F := by
    intro X B F
    ext j
    rw [mem_filter, mem_inter, row_free]
  have disjH : ∀ h ∈ H, ∀ k ∈ H, h ≠ k → Disjoint (G h) (G k) :=
    fun h _ k _ ne => g2 h (mem_univ _) k (mem_univ _) ne
  have TH : T = H.biUnion G := by
    ext j
    simp only [T, H, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨h, hj⟩ => ⟨h, ⟨j, hj⟩, hj⟩, fun ⟨h, _, hj⟩ => ⟨h, hj⟩⟩
  have hall : ∀ X : Finset (Fin c), X.card ≤ P.sum (fun z => dg (M z)
      ((X.filter (fun j => Disjoint z (comp (col c) j))).card)) := by
    intro X
    let F := fun z => dg (M z) ((X.filter (fun j => Disjoint z (comp (col c) j))).card)
    change X.card ≤ P.sum F
    have sub : P1 ∪ (X \ T).image zs ⊆ P := by
      apply union_subset
      · exact subset_union_right.trans subset_union_left
      · exact (image_subset_image (sdiff_subset_sdiff (subset_univ _) Subset.rfl)).trans
          subset_union_right
    have dis : Disjoint P1 ((X \ T).image zs) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      obtain ⟨h, _, e1⟩ := mem_image.mp h1
      obtain ⟨j, hj, e2⟩ := mem_image.mp h2
      have eG : G h = {j} := free_eq _ _ _ _ (e1.trans e2.symm)
      exact (mem_sdiff.mp hj).2 (GT h (by rw [eG]; exact mem_singleton_self _))
    have s1 : (X ∩ T).card ≤ P1.sum F := by
      rw [sum_image inj]
      have split : (X ∩ T).card = ∑ h ∈ H, (X ∩ G h).card := by
        rw [TH, inter_biUnion, card_biUnion]
        intro a ha d hd ne
        exact (disjH a ha d hd ne).mono inter_subset_right inter_subset_right
      rw [split]
      apply sum_le_sum
      intro h hh
      change _ ≤ dg (M (zr h)) ((X.filter (fun j => Disjoint (zr h) (comp (col c) j))).card)
      rw [Mr h hh, filt]
      exact dg_ge ((card_le_card inter_subset_right).trans (g1 h (mem_univ _)).2)
    have s2 : (X \ T).card ≤ ((X \ T).image zs).sum F := by
      have zi : Set.InjOn zs (X \ T : Finset (Fin c)) := by
        intro a _ d _ e
        exact singleton_injective (free_eq _ _ _ _ e)
      rw [sum_image zi, card_eq_sum_ones]
      apply sum_le_sum
      intro j hj
      change _ ≤ dg (M (zs j)) ((X.filter (fun k => Disjoint (zs j) (comp (col c) k))).card)
      rw [Ms j (mem_sdiff.mp hj).2, filt]
      have : X ∩ {j} = {j} := by
        rw [inter_singleton_of_mem (mem_sdiff.mp hj).1]
      rw [this, card_singleton]
      exact dg_one_pos (hm h0).1
    have := sum_le_sum_of_subset (f := F) sub
    rw [sum_union dis] at this
    have := card_inter_add_card_sdiff X T
    have eF : ∑ x ∈ P, F x = P.sum F := rfl
    have e1 : ∑ x ∈ P1, F x = P1.sum F := rfl
    have e2 : ∑ x ∈ (X \ T).image zs, F x = ((X \ T).image zs).sum F := rfl
    omega
  obtain ⟨w, img, keep, fib, tot⟩ := g P M
    (fun z _ => ⟨lt_of_lt_of_le (by norm_num) (Mp z).1, (Mp z).2⟩) adm hall
  have fl := ((key (Ed c) (col c) onto_col sorted_Ed part_Ed _).mp keep).1
  let A := univ.filter (fun x : W (2*c) => 0 < w x)
  let fb := fun z => (univ.filter (fun x : W (2*c) => nrm (col c) x = z)).sum w
  have P1P : P1 ⊆ P := subset_union_right.trans subset_union_left
  have pay : ∑ h ∈ H, (fb (zr h) - m h) ≤ b := by
    have e : ∑ h ∈ H, (fb (zr h) - m h) = ∑ z ∈ P1, (fb z - M z) := by
      rw [sum_image inj]
      exact sum_congr rfl (fun h hh => by rw [Mr h hh])
    have le : ∑ z ∈ P1, (fb z - M z) ≤ ∑ z ∈ P, (fb z - M z) := sum_le_sum_of_subset P1P
    have add : ∑ z ∈ P, (fb z - M z) + ∑ z ∈ P, M z = ∑ z ∈ P, fb z := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun z hz => Nat.sub_add_cancel (fib z hz))
    have all : ∑ z ∈ P, fb z ≤ ∑ x, w x := by
      simp only [fb]
      rw [sum_fiberwise_eq_sum_filter]
      exact sum_le_sum_of_subset (filter_subset _ _)
    have eM : ∑ z ∈ P, M z = P.sum M := rfl
    omega
  have each : ∀ h ∈ H, (G h).card ≤ (m h - 1) + (fb (zr h) - m h) := by
    intro h hh
    let S := A.filter (fun x => nrm (col c) x = zr h)
    have inS : ∀ j ∈ G h, ∃ x ∈ S, Disjoint x (comp (col c) j) ∧ x ∪ comp (col c) j ∈ S := by
      intro j hj
      obtain ⟨x, hx, dx, ux⟩ := fl j
      have zP : nrm (col c) x ∈ P := by
        rw [← img]
        exact mem_image_of_mem _ hx
      have zfree : Disjoint (nrm (col c) x) (comp (col c) j) :=
        dx.mono_left (filter_subset _ _)
      have jT : j ∈ T := GT h hj
      have zr' : nrm (col c) x = zr h := by
        simp only [P, mem_union] at zP
        rcases zP with (p | p) | p
        · obtain ⟨B, _, e⟩ := mem_image.mp p
          rw [← e, row_free] at zfree
          simp at zfree
        · obtain ⟨k, hk, e⟩ := mem_image.mp p
          rw [← e] at zfree ⊢
          have jk : j ∈ G k := (row_free _ _ _).mp zfree
          by_cases ne : k = h
          · rw [ne]
          · exact absurd hj (Finset.disjoint_left.mp (disjH k hk h hh ne) jk)
        · obtain ⟨a, ha, e⟩ := mem_image.mp p
          rw [← e, row_free, mem_singleton] at zfree
          exact absurd (zfree ▸ jT) (mem_sdiff.mp ha).2
      refine ⟨x, mem_filter.mpr ⟨hx, zr'⟩, dx, mem_filter.mpr ⟨ux, ?_⟩⟩
      rw [norm_union (col c) x j dx, zr']
    have ne : S.Nonempty := by
      have : zr h ∈ A.image (nrm (col c)) := by
        rw [img]
        exact P1P (mem_image_of_mem _ hh)
      obtain ⟨x, hx, e⟩ := mem_image.mp this
      exact ⟨x, mem_filter.mpr ⟨hx, e⟩⟩
    have fr := forest (col c) onto_col S ne (G h) inS
    have sc : S.card ≤ fb (zr h) := by
      have a : ∑ _x ∈ S, 1 ≤ S.sum w :=
        sum_le_sum (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2)
      have d : S.sum w ≤ fb (zr h) :=
        sum_le_sum_of_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
      rw [← card_eq_sum_ones] at a
      exact a.trans d
    have := (hm h).1
    omega
  have Tcard : T.card ≤ ∑ h ∈ H, (G h).card := by
    rw [TH]
    exact card_biUnion_le
  have s := sum_le_sum each
  rw [sum_add_distrib] at s
  have mono : ∑ h ∈ H, (m h - 1) ≤ ∑ h : Fin l, (m h - 1) := sum_le_sum_of_subset (subset_univ _)
  change T.card = _ at g3
  omega

end

end PEqualNP.Outside.L_meta_59379

open PEqualNP.Outside.L_meta_59379 in
theorem PEqualNP.Outside.L_meta_59379 : ∀ (c b : Nat) (menu : Nat → Prop),
  let digits := fun (m d : Nat) => (Finset.range d).sum (fun j =>
  m / (2^(j+1)) * 2^j + (m % (2^(j+1)) - 2^j))
  let Ecap := fun m : Nat => digits m m
  let guarantee : Prop :=
    ∀ (n : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
      (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
      (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
        ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
      letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      let W := Finset (Fin n)
      let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W) => !(bit i x)
      let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
      let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
        E.image same ∪ E.image (fun e x => !(same e x))
      let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
        E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
      let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
        let L := (raw ∪ S.image neg).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
            ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
      let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
      let norm := fun x : W => x.filter (fun i => ¬ comp (color i) ⊆ x)
      let delta := fun (f : W → Bool) (j : Fin c) =>
        ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int)
      let admissible := fun P : Finset W => P.image norm = P ∧
        (∀ j, ∃ z ∈ P, Disjoint z (comp j)) ∧
        ∀ f ∈ need, ∀ g : W → Bool, (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) →
          delta f = delta g → ∃ z ∈ P, f z ≠ g z
      ∀ (P : Finset W) (M : W → Nat),
        (∀ z ∈ P, 0 < M z ∧ menu (M z)) → admissible P →
        (∀ T : Finset (Fin c), T.card ≤ P.sum (fun z => digits (M z)
          ((T.filter (fun j => Disjoint z (comp j))).card))) →
        ∃ w : W → Nat,
          let A := Finset.univ.filter (fun x : W => 0 < w x)
          A.image norm = P ∧ keeps A ∧
          (∀ z ∈ P, M z ≤ (Finset.univ.filter (fun x : W => norm x = z)).sum w) ∧
          (∑ x, w x) ≤ P.sum M + b
  guarantee ↔ ∀ l : Nat, l ≤ c → ∀ m : Fin l → Nat,
    (∀ h, 2 ≤ m h ∧ menu (m h)) →
    min c (∑ h : Fin l, Ecap (m h)) ≤ b + ∑ h : Fin l, (m h - 1) := by
  classical
  intro c b menu digits Ecap guarantee
  constructor
  · intro g l _ m hm
    refine necessity (c := c) (b := b) menu ?_ l m hm
    intro P M hM adm hall
    have h := g (2*c) (Ed c) (col c) sorted_Ed onto_col part_Ed
    dsimp only at h
    have ed : digits = dg := rfl
    delta Adm at adm
    delta dl at adm
    delta vl nrm needF rawF at adm
    delta comp same neg at adm
    delta bit at adm
    delta comp at hall
    delta keepsF
    delta nrm needF rawF
    delta comp same neg
    delta bit
    have h := h P M hM (by convert adm using 40) (by
      intro T
      convert hall T using 40
      all_goals
        change dg _ _ = dg _ _
        congr!)
    convert h using 40
  · intro cond n E color sorted onto part
    dsimp only
    intro P M hM adm hall
    have ed : digits = dg := rfl
    have h := sufficiency (b := b) menu cond E color onto sorted part P M hM (by
      delta Adm
      delta dl
      delta vl nrm needF rawF
      delta comp same neg
      delta bit
      convert adm using 40) (by
      intro T
      delta comp
      convert hall T using 40
      all_goals
        change dg _ _ = dg _ _
        congr!)
    unfold keepsF at h
    delta nrm needF rawF at h
    delta comp same neg at h
    delta bit at h
    convert h using 40
