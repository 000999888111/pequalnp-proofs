import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115844
abbrev E (v : ℕ) := Fin (v * (v - 1) / 2)
abbrev Config (v : ℕ) := E v → Bool

def support {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun i => x i = true
def point {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ s)

theorem cnt {n : ℕ} (x : Fin n → Bool) : (List.ofFn x).count true = (support x).card :=
  List.count_ofFn x true

@[simp] theorem suppPoint {n : ℕ} (s : Finset (Fin n)) : support (point s) = s := by
  ext i
  simp [point, support]

theorem nextLayer (b : ℕ) : (b+1).choose 2 = b.choose 2 + b := by
  rw [Nat.choose_succ_succ b 1, Nat.choose_one_right, Nat.add_comm]

theorem edgeSpan {a b v : ℕ} (hab : a < b) (hbv : b < v) :
    b.choose 2 + a < v.choose 2 := by
  have h := Nat.choose_le_choose 2 (show b + 1 ≤ v by omega)
  rw [nextLayer] at h
  omega

def edge {v : ℕ} (a b : Fin v) (h : a < b) : E v :=
  ⟨b.val.choose 2 + a.val, by rw [← Nat.choose_two_right]; exact edgeSpan h b.isLt⟩

theorem edgeInj {v : ℕ} {a b c d : Fin v} {hab : a < b} {hcd : c < d}
    (h : edge a b hab = edge c d hcd) : a = c ∧ b = d := by
  have eqv : b.val.choose 2 + a.val = d.val.choose 2 + c.val := congrArg Fin.val h
  have hbd : b.val = d.val := by
    rcases lt_trichotomy b.val d.val with lt | e | gt
    · have := edgeSpan (a := a.val) (b := b.val) (v := d.val) hab lt
      omega
    · exact e
    · have := edgeSpan (a := c.val) (b := d.val) (v := b.val) hcd gt
      omega
  rw [hbd] at eqv
  exact ⟨Fin.ext (by omega), Fin.ext hbd⟩

def Shape {v : ℕ} (s : Finset (E v)) : Prop :=
  ∃ (i j k : Fin v) (h : i < j) (g : j < k), s = {edge i j h, edge i k (lt_trans h g), edge j k g}

def lit {n : ℕ} (i : Fin n) : Finset (Fin n → Bool) := Finset.univ.filter fun x => x i = true
def threshold {n : ℕ} (j : Fin n) : Finset (Fin n → Bool) := Finset.univ.filter fun x => j.val + 1 ≤ (List.ofFn x).count true
def Gen {n : ℕ} (y : Fin n → Bool) (S : Finset (Fin n → Bool)) : Prop :=
  (∃ i, y i = true ∧ S = lit i) ∨ (∃ j, j.val + 1 ≤ (List.ofFn y).count true ∧ S = threshold j)

def Slice (v : ℕ) (A : Finset (Config v)) : Prop :=
  ∀ x : Fin (v * (v - 1) / 2) → Bool, x ∈ A ↔
    (3 < (List.ofFn x).count true ∨
      ((List.ofFn x).count true = 3 ∧
        ∃ i j k : Fin v, i < j ∧ j < k ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = j.val * (j.val - 1) / 2 + i.val → x e = true) ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + i.val → x e = true) ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + j.val → x e = true)))

theorem shapeOf {v : ℕ} {A : Finset (Config v)} (hp : Slice v A) {y : Config v}
    (hy : y ∈ A) (w : (List.ofFn y).count true = 3) : Shape (support y) := by
  have mem := (hp y).mp hy
  rcases mem with big | ⟨_, i, j, k, hij, hjk, h₁, h₂, h₃⟩
  · omega
  let a := edge i j hij
  let b := edge i k (lt_trans hij hjk)
  let c := edge j k hjk
  have ha : y a = true := h₁ a (by simp [a, edge, Nat.choose_two_right])
  have hb : y b = true := h₂ b (by simp [b, edge, Nat.choose_two_right])
  have hc : y c = true := h₃ c (by simp [c, edge, Nat.choose_two_right])
  have hab : a ≠ b := fun e => (ne_of_lt hjk) (edgeInj e).2
  have hac : a ≠ c := fun e => (ne_of_lt hij) (edgeInj e).1
  have hbc : b ≠ c := fun e => (ne_of_lt hij) (edgeInj e).1
  have sc : ({a,b,c} : Finset (E v)).card = 3 := by simp [hab,hac,hbc]
  have sub : ({a,b,c} : Finset (E v)) ⊆ support y := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [support, ha, hb, hc]
  refine ⟨i,j,k,hij,hjk,(Finset.eq_of_subset_of_card_le sub ?_).symm⟩
  rw [← cnt, w, sc]

set_option maxHeartbeats 1200000 in
theorem twoEdges {v : ℕ} {s t : Finset (E v)} (hs : Shape s) (ht : Shape t)
    {a b : E v} (hne : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) (hc : a ∈ t) (hd : b ∈ t) : s = t := by
  obtain ⟨i,j,k,hij,hjk,rfl⟩ := hs
  obtain ⟨p,q,r,hpq,hqr,rfl⟩ := ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  have triples : i = p ∧ j = q ∧ k = r := by
    rcases ha with h₁ | h₁ | h₁ <;> rcases hb with h₂ | h₂ | h₂ <;>
      rcases hc with h₃ | h₃ | h₃ <;> rcases hd with h₄ | h₄ | h₄ <;>
      obtain ⟨e₁,e₂⟩ := edgeInj (h₁.symm.trans h₃) <;>
      obtain ⟨e₃,e₄⟩ := edgeInj (h₂.symm.trans h₄) <;>
      first | exact ⟨by omega, by omega, by omega⟩ | grind
  obtain ⟨rfl,rfl,rfl⟩ := triples
  rfl

theorem extendTwo {v : ℕ} {A : Finset (Config v)} (hp : Slice v A) (hn : 4 ≤ v * (v-1)/2)
    (p : Finset (E v)) (hc : p.card ≤ 2) :
    ∃ w : Config v, p ⊆ support w ∧ (List.ofFn w).count true = 3 ∧ w ∉ A := by
  have hu : (Finset.univ : Finset (E v)).card = v*(v-1)/2 := by simp [E]
  obtain ⟨s, hps, _, hs⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ p) hc (show 2 ≤ (Finset.univ : Finset (E v)).card by omega)
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (show s.card < (Finset.univ : Finset (E v)).card by omega)
  have hsx : (insert x s).card = 3 := by simp [hx, hs]
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (insert x s).card < (Finset.univ : Finset (E v)).card by omega)
  have hys : y ∉ s := fun h => hy (Finset.mem_insert_of_mem h)
  have hsy : (insert y s).card = 3 := by simp [hys, hs]
  have hcx : (List.ofFn (point (insert x s))).count true = 3 := by rw [cnt,suppPoint,hsx]
  have hcy : (List.ofFn (point (insert y s))).count true = 3 := by rw [cnt,suppPoint,hsy]
  by_cases mx : point (insert x s) ∈ A
  · refine ⟨point (insert y s), by simpa only [suppPoint] using hps.trans (Finset.subset_insert y s), hcy, ?_⟩
    intro my
    have su := shapeOf hp mx hcx
    have sv := shapeOf hp my hcy
    rw [suppPoint] at su sv
    obtain ⟨a,b,hab,habset⟩ := Finset.card_eq_two.mp hs
    have ha : a ∈ s := by simp [habset]
    have hb : b ∈ s := by simp [habset]
    have eqs := twoEdges su sv hab (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
    have yy : y ∈ insert y s := Finset.mem_insert_self y s
    rw [← eqs] at yy
    exact hy yy
  · exact ⟨point (insert x s), by simpa only [suppPoint] using hps.trans (Finset.subset_insert x s), hcx, mx⟩

theorem request {n : ℕ} {y : Fin n → Bool} {S : Finset (Fin n → Bool)}
    (weight : (List.ofFn y).count true = 3) (g : Gen y S) :
    ∃ p : Finset (Fin n), p.card ≤ 1 ∧
      (∀ w, p ⊆ support w → (List.ofFn w).count true = 3 → w ∈ S) ∧
      (p.Nonempty → ∃ a, p = {a} ∧ S = lit a) := by
  rcases g with ⟨i, _, rfl⟩ | ⟨j, hj, rfl⟩
  · refine ⟨{i}, by simp, ?_, fun _ => ⟨i,rfl,rfl⟩⟩
    intro w hw _
    have hi := hw (Finset.mem_singleton_self i)
    simpa [support,lit] using hi
  · refine ⟨∅, by simp, ?_, by simp⟩
    intro w _ h
    simp only [threshold, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

end PEqualNP.Outside.L_meta_115844

open PEqualNP.Outside.L_meta_115844 in
theorem PEqualNP.Outside.L_meta_115844 : (∀ v : ℕ, 4 ≤ v → ∀ A : Finset (Fin (v * (v - 1) / 2) → Bool),
  (∀ x : Fin (v * (v - 1) / 2) → Bool, x ∈ A ↔
    (3 < (List.ofFn x).count true ∨
      ((List.ofFn x).count true = 3 ∧
        ∃ i j k : Fin v, i < j ∧ j < k ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = j.val * (j.val - 1) / 2 + i.val → x e = true) ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + i.val → x e = true) ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + j.val → x e = true)))) →
  ∀ y ∈ A, (List.ofFn y).count true = 3 →
    ∀ S T : Finset (Fin (v * (v - 1) / 2) → Bool),
      ((∃ i : Fin (v * (v - 1) / 2), y i = true ∧ S = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x i = true) ∨
       (∃ j : Fin (v * (v - 1) / 2), j.val + 1 ≤ (List.ofFn y).count true ∧
         S = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => j.val + 1 ≤ (List.ofFn x).count true)) →
      ((∃ i : Fin (v * (v - 1) / 2), y i = true ∧ T = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x i = true) ∨
       (∃ j : Fin (v * (v - 1) / 2), j.val + 1 ≤ (List.ofFn y).count true ∧
         T = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => j.val + 1 ≤ (List.ofFn x).count true)) →
      ((S \ A) ∩ (T \ A)).Nonempty) := by
  intro v hv A hyp y _ hw S T g₁ g₂
  have slice : Slice v A := hyp
  obtain ⟨p, cp, obtainS, _⟩ := request hw (show Gen y S from g₁)
  obtain ⟨q, cq, obtainT, _⟩ := request hw (show Gen y T from g₂)
  have hu : (p ∪ q).card ≤ 2 := by
    have := Finset.card_union_le p q
    omega
  have h4 : (4 : ℕ).choose 2 ≤ v.choose 2 := Nat.choose_le_choose 2 hv
  have h6 : 6 ≤ v * (v-1)/2 := by simpa only [Nat.choose_two_right] using h4
  obtain ⟨w, includes, wt, outside⟩ := extendTwo slice (by omega) (p ∪ q) hu
  refine ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨obtainS w (Finset.union_subset_left includes) wt, outside⟩,
    Finset.mem_sdiff.mpr ⟨obtainT w (Finset.union_subset_right includes) wt, outside⟩⟩⟩
