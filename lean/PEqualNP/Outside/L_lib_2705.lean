import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2705_aux

def path0 : Nat → Fin 3
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 0
  | 7 => 1 | 8 => 0 | 9 => 1 | 10 => 0 | 11 => 1 | _ => 0

def path1 : Nat → Fin 3
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 0
  | 7 => 1 | 8 => 0 | 9 => 1 | 10 => 0 | 11 => 1 | _ => 0

def path2 : Nat → Fin 3
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 0
  | 7 => 1 | 8 => 2 | 9 => 0 | 10 => 1 | 11 => 2 | _ => 0

def choosePath (z : Int) : Nat → Fin 3 :=
  if z = 0 then path0 else if z = 1 then path1 else path2

lemma path0_ok : path0 0 = 0 ∧ path0 12 = 0 ∧ (∀ i < 12, path0 i ≠ path0 (i+1)) ∧
    (∑ i ∈ Finset.range 12, if ((path0 i).val+1) % 3 = (path0 (i+1)).val then (1 : Int) else -1) = 0 := by
  decide

lemma path1_ok : path1 0 = 0 ∧ path1 12 = 0 ∧ (∀ i < 12, path1 i ≠ path1 (i+1)) ∧
    (∑ i ∈ Finset.range 12, if ((path1 i).val+1) % 3 = (path1 (i+1)).val then (1 : Int) else -1) = 6 := by
  decide

lemma path2_ok : path2 0 = 0 ∧ path2 12 = 0 ∧ (∀ i < 12, path2 i ≠ path2 (i+1)) ∧
    (∑ i ∈ Finset.range 12, if ((path2 i).val+1) % 3 = (path2 (i+1)).val then (1 : Int) else -1) = 12 := by
  decide

lemma choosePath_ok (z : Int) (hz : z = 0 ∨ z = 1 ∨ z = 2) :
    choosePath z 0 = 0 ∧ choosePath z 12 = 0 ∧ (∀ i < 12, choosePath z i ≠ choosePath z (i+1)) ∧
    (∑ i ∈ Finset.range 12, if ((choosePath z i).val+1) % 3 = (choosePath z (i+1)).val then (1 : Int) else -1) =
      6 * z := by
  rcases hz with rfl | rfl | rfl
  · simpa [choosePath] using path0_ok
  · simpa [choosePath] using path1_ok
  · simpa [choosePath] using path2_ok

lemma card_J (n : Nat) :
    Fintype.card ((Fin n × Bool) × (Fin n × Bool) × (Fin n × Bool)) = 8 * n ^ 3 := by
  simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

abbrev Clause (n : Nat) := (Fin n × Bool) × (Fin n × Bool) × (Fin n × Bool)

def kSize (n : Nat) : Nat := 3 + n + 8 * (8 * n ^ 3)
def qSize (n : Nat) : Nat := 13 * (8 * n ^ 3)

def sV (n : Nat) : Fin (kSize n) := ⟨0, by dsimp [kSize]; omega⟩
def mV (n : Nat) : Fin (kSize n) := ⟨1, by dsimp [kSize]; omega⟩
def tV (n : Nat) : Fin (kSize n) := ⟨2, by dsimp [kSize]; omega⟩

def portV (n : Nat) (i : Fin n) : Fin (kSize n) :=
  ⟨3 + i.val, by dsimp [kSize]; have := i.isLt; omega⟩

def cvV (n : Nat) (c : Fin (8 * n ^ 3)) (r : Fin 8) : Fin (kSize n) :=
  ⟨3 + n + 8 * c.val + r.val, by dsimp [kSize]; have := c.isLt; have := r.isLt; omega⟩

def edgeU {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3)) (e : Fin (qSize n)) : Fin (kSize n) :=
  let c : Fin (8 * n ^ 3) := ⟨e.val / 13, by dsimp [qSize] at e; have := e.isLt; omega⟩
  let j := eJ.symm c
  match e.val % 13 with
  | 0 => sV n
  | 1 => cvV n c 0
  | 2 => cvV n c 1
  | 3 => cvV n c 2
  | 4 => cvV n c 7
  | 5 => sV n
  | 6 => cvV n c 6
  | 7 => portV n j.1.1
  | 8 => if j.1.2 then portV n j.1.1 else cvV n c 3
  | 9 => portV n j.2.1.1
  | 10 => if j.2.1.2 then portV n j.2.1.1 else cvV n c 4
  | 11 => portV n j.2.2.1
  | _ => if j.2.2.2 then portV n j.2.2.1 else cvV n c 5

def edgeV {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3)) (e : Fin (qSize n)) : Fin (kSize n) :=
  let c : Fin (8 * n ^ 3) := ⟨e.val / 13, by dsimp [qSize] at e; have := e.isLt; omega⟩
  let j := eJ.symm c
  match e.val % 13 with
  | 0 => cvV n c 0
  | 1 => cvV n c 1
  | 2 => cvV n c 2
  | 3 => cvV n c 7
  | 4 => tV n
  | 5 => cvV n c 6
  | 6 => cvV n c 7
  | 7 => if j.1.2 then cvV n c 0 else cvV n c 3
  | 8 => cvV n c 0
  | 9 => if j.2.1.2 then cvV n c 1 else cvV n c 4
  | 10 => cvV n c 1
  | 11 => if j.2.2.2 then cvV n c 2 else cvV n c 5
  | _ => cvV n c 2

def baseE {n : Nat} (e : Fin (qSize n)) : Bool := decide (e.val % 13 < 5)

def tagE {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3)) (e : Fin (qSize n)) : Option (Clause n) :=
  if e.val % 13 = 6 then
    some (eJ.symm ⟨e.val / 13, by dsimp [qSize] at e; have := e.isLt; omega⟩)
  else none

def hDownCV {n : Nat} (labels : Fin n → Bool) (j : Clause n) (r : Nat) : Int :=
  match r with
  | 0 => if labels j.1.1 ≠ j.1.2 then 1 else 0
  | 1 => if labels j.2.1.1 ≠ j.2.1.2 then 1 else 0
  | 2 => if labels j.2.2.1 ≠ j.2.2.2 then 1 else 0
  | 3 => if labels j.1.1 then 0 else 1
  | 4 => if labels j.2.1.1 then 0 else 1
  | 5 => if labels j.2.2.1 then 0 else 1
  | 6 => 1
  | _ => 0

def hUpCV {n : Nat} (release : Clause n → Bool) (labels : Fin n → Bool) (j : Clause n) (r : Nat) : Int :=
  match r with
  | 0 => if labels j.1.1 ≠ j.1.2 then 1 else 0
  | 1 => if labels j.2.1.1 ≠ j.2.1.2 then 1 else if labels j.1.1 ≠ j.1.2 then 2 else 0
  | 2 => if labels j.2.2.1 ≠ j.2.2.2 then 1 else if labels j.1.1 ≠ j.1.2 ∨ labels j.2.1.1 ≠ j.2.1.2 then 2 else 0
  | 3 => if labels j.1.1 then 0 else 1
  | 4 => if labels j.2.1.1 then 0 else 1
  | 5 => if labels j.2.2.1 then 0 else 1
  | 6 => 1
  | _ => if release j then 1 else 2

lemma hDownCV_range {n : Nat} (labels : Fin n → Bool) (j : Clause n) (r : Nat) :
    hDownCV labels j r = 0 ∨ hDownCV labels j r = 1 ∨ hDownCV labels j r = 2 := by
  unfold hDownCV
  split <;> (try split_ifs) <;> simp

lemma hUpCV_range {n : Nat} (release : Clause n → Bool) (labels : Fin n → Bool) (j : Clause n) (r : Nat) :
    hUpCV release labels j r = 0 ∨ hUpCV release labels j r = 1 ∨ hUpCV release labels j r = 2 := by
  unfold hUpCV
  split <;> (try split_ifs) <;> simp

def hDown {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3))
    (labels : Fin n → Bool) (z : Fin (kSize n)) : Int :=
  if z.val = 1 then 1
  else if h1 : 3 ≤ z.val ∧ z.val < 3 + n then
    if labels ⟨z.val - 3, by omega⟩ then 1 else 0
  else if h2 : 3 + n ≤ z.val then
    let off := z.val - (3 + n)
    let c : Fin (8 * n ^ 3) := ⟨off / 8, by have hz := z.isLt; dsimp [kSize] at hz; omega⟩
    hDownCV labels (eJ.symm c) (off % 8)
  else 0

def hUp {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3))
    (release : Clause n → Bool) (labels : Fin n → Bool) (z : Fin (kSize n)) : Int :=
  if z.val = 1 then 1
  else if z.val = 2 then 2
  else if h1 : 3 ≤ z.val ∧ z.val < 3 + n then
    if labels ⟨z.val - 3, by omega⟩ then 1 else 0
  else if h2 : 3 + n ≤ z.val then
    let off := z.val - (3 + n)
    let c : Fin (8 * n ^ 3) := ⟨off / 8, by have hz := z.isLt; dsimp [kSize] at hz; omega⟩
    hUpCV release labels (eJ.symm c) (off % 8)
  else 0

lemma hDown_range {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3)) (labels : Fin n → Bool)
    (z : Fin (kSize n)) : hDown eJ labels z = 0 ∨ hDown eJ labels z = 1 ∨ hDown eJ labels z = 2 := by
  unfold hDown
  by_cases h0 : z.val = 1
  · simp [h0]
  · by_cases h1 : 3 ≤ z.val ∧ z.val < 3 + n
    · simp only [h0, ite_false, h1, dite_true]
      by_cases hl : labels ⟨z.val - 3, by omega⟩ = true <;> simp [hl]
    · by_cases h2 : 3 + n ≤ z.val
      · simp only [h0, ite_false, h1, dite_false, h2, dite_true]; exact hDownCV_range _ _ _
      · simp [h0, h1, h2]

lemma hUp_range {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3)) (release : Clause n → Bool)
    (labels : Fin n → Bool) (z : Fin (kSize n)) :
    hUp eJ release labels z = 0 ∨ hUp eJ release labels z = 1 ∨ hUp eJ release labels z = 2 := by
  unfold hUp
  by_cases h0 : z.val = 1
  · simp [h0]
  · by_cases h0' : z.val = 2
    · simp [h0, h0']
    · by_cases h1 : 3 ≤ z.val ∧ z.val < 3 + n
      · simp only [h0, h0', ite_false, h1, dite_true]
        by_cases hl : labels ⟨z.val - 3, by omega⟩ = true <;> simp [hl]
      · by_cases h2 : 3 + n ≤ z.val
        · simp only [h0, h0', ite_false, h1, dite_false, h2, dite_true]; exact hUpCV_range _ _ _ _
        · simp [h0, h0', h1, h2]

@[simp] lemma hDown_s {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3)) (labels : Fin n → Bool) :
    hDown eJ labels (sV n) = 0 := by simp [hDown, sV]

@[simp] lemma hDown_m {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3)) (labels : Fin n → Bool) :
    hDown eJ labels (mV n) = 1 := by simp [hDown, mV]

@[simp] lemma hDown_t {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3)) (labels : Fin n → Bool) :
    hDown eJ labels (tV n) = 0 := by
  simp [hDown, tV, show ¬(3 + n ≤ 2) by omega]

@[simp] lemma hDown_port {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3)) (labels : Fin n → Bool)
    (i : Fin n) : hDown eJ labels (portV n i) = if labels i then 1 else 0 := by
  dsimp [hDown, portV]
  have hi : i.val < n := i.isLt
  simp [show ¬(3 + i.val = 1) by omega, show 3 ≤ 3 + i.val ∧ 3 + i.val < 3 + n by omega]

lemma hDown_cv {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3)) (labels : Fin n → Bool)
    (c : Fin (8 * n ^ 3)) (r : Fin 8) :
    hDown eJ labels (cvV n c r) = hDownCV labels (eJ.symm c) r.val := by
  dsimp [hDown, cvV]
  have hr : r.val < 8 := r.isLt
  have hdiv : (8 * c.val + r.val) / 8 = c.val := by omega
  have hmod : (8 * c.val + r.val) % 8 = r.val := by omega
  simp only [show ¬(3 + n + 8 * c.val + r.val = 1) by omega,
    show ¬(3 ≤ 3 + n + 8 * c.val + r.val ∧ 3 + n + 8 * c.val + r.val < 3 + n) by omega,
    show 3 + n ≤ 3 + n + 8 * c.val + r.val by omega,
    dite_false, dite_true, ite_false]
  have hc' : (⟨(8 * c.val + r.val) / 8, by
      have hz := c.isLt
      omega⟩ : Fin (8 * n ^ 3)) = c := Fin.ext hdiv
  have hsub : 3 + n + 8 * c.val + r.val - (3 + n) = 8 * c.val + r.val := by omega
  simp only [hsub, hmod]
  rw [hc']

@[simp] lemma hUp_s {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3)) (release : Clause n → Bool)
    (labels : Fin n → Bool) : hUp eJ release labels (sV n) = 0 := by simp [hUp, sV]

@[simp] lemma hUp_m {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3)) (release : Clause n → Bool)
    (labels : Fin n → Bool) : hUp eJ release labels (mV n) = 1 := by simp [hUp, mV]

@[simp] lemma hUp_t {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3)) (release : Clause n → Bool)
    (labels : Fin n → Bool) : hUp eJ release labels (tV n) = 2 := by simp [hUp, tV]

@[simp] lemma hUp_port {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3)) (release : Clause n → Bool)
    (labels : Fin n → Bool) (i : Fin n) :
    hUp eJ release labels (portV n i) = if labels i then 1 else 0 := by
  dsimp [hUp, portV]
  have hi : i.val < n := i.isLt
  simp [show ¬(3 + i.val = 1) by omega, show ¬(3 + i.val = 2) by omega,
    show 3 ≤ 3 + i.val ∧ 3 + i.val < 3 + n by omega]

lemma hUp_cv {n : Nat} (eJ : Clause n ≃ Fin (8 * n ^ 3)) (release : Clause n → Bool)
    (labels : Fin n → Bool) (c : Fin (8 * n ^ 3)) (r : Fin 8) :
    hUp eJ release labels (cvV n c r) = hUpCV release labels (eJ.symm c) r.val := by
  dsimp [hUp, cvV]
  have hr : r.val < 8 := r.isLt
  have hdiv : (8 * c.val + r.val) / 8 = c.val := by omega
  have hmod : (8 * c.val + r.val) % 8 = r.val := by omega
  simp only [show ¬(3 + n + 8 * c.val + r.val = 1) by omega,
    show ¬(3 + n + 8 * c.val + r.val = 2) by omega,
    show ¬(3 ≤ 3 + n + 8 * c.val + r.val ∧ 3 + n + 8 * c.val + r.val < 3 + n) by omega,
    show 3 + n ≤ 3 + n + 8 * c.val + r.val by omega,
    dite_false, dite_true, ite_false]
  have hc' : (⟨(8 * c.val + r.val) / 8, by
      have hz := c.isLt
      omega⟩ : Fin (8 * n ^ 3)) = c := Fin.ext hdiv
  have hsub : 3 + n + 8 * c.val + r.val - (3 + n) = 8 * c.val + r.val := by omega
  simp only [hsub, hmod]
  rw [hc']

end PEqualNP.Outside.L_lib_2705_aux

theorem PEqualNP.Outside.L_lib_2705 : (∀ n : Nat,
  let V := Fin n
  let Lit := V × Bool
  let J := Lit × Lit × Lit
  ∃ k q : Nat, k ≤ 256*(n+1)^3 ∧ q ≤ 256*(n+1)^3 ∧
    ∃ (s m t : Fin k) (port : V → Fin k) (u v : Fin q → Fin k)
        (base : Fin q → Bool) (tag : Fin q → Option J),
      s ≠ m ∧ m ≠ t ∧ s ≠ t ∧ Function.Injective port ∧
      (∀ i, port i ≠ s ∧ port i ≠ m ∧ port i ≠ t) ∧
      (∀ j, ∃! e, tag e = some j) ∧
      ∀ (release : J → Bool) (labels : V → Bool),
        let sat := fun l : Lit => labels l.1 ≠ l.2
        let good := fun (direction : Int) =>
          ∃ (h : Fin k → Int) (p : Fin k → Nat → Fin 3) (mid : Fin q → Fin 3) (left right : Fin 3),
            (∀ z, p z 0 = 0 ∧ p z 12 = 0 ∧ (∀ i < 12, p z i ≠ p z (i+1)) ∧
              (∑ i ∈ Finset.range 12, if ((p z i).val+1) % 3 = (p z (i+1)).val then (1 : Int) else -1) =
                6*h z) ∧
            (∀ i, (h (port i) - h s) % 2 = (if labels i then 1 else 0)) ∧
            left ≠ p s 12 ∧ left ≠ p m 12 ∧ right ≠ p m 12 ∧ right ≠ p t 12 ∧
            h m - h s = 1 ∧ h t - h m = direction ∧ direction.natAbs = 1 ∧
            ∀ e, mid e ≠ p (u e) 12 ∧ mid e ≠ p (v e) 12 ∧
              ((h (v e) - h (u e)).natAbs = 1 ∨
                (h (v e) = h (u e) ∧ (tag e).elim (base e) release = true))
        good (-1) ∧ (good 1 ↔ ∀ j : J, release j = true ∨ sat j.1 ∨ sat j.2.1 ∨ sat j.2.2)) := by
  classical
  intro n
  dsimp only
  let V := Fin n
  let Lit := V × Bool
  let J := Lit × Lit × Lit
  let N := 8 * n ^ 3
  have hN : Fintype.card J = N := PEqualNP.Outside.L_lib_2705_aux.card_J n
  let eJ : J ≃ Fin N := Fintype.equivFinOfCardEq hN
  let k := PEqualNP.Outside.L_lib_2705_aux.kSize n
  let q := PEqualNP.Outside.L_lib_2705_aux.qSize n
  have hpow : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ n) 3
  have hk_bound : k ≤ 256 * (n + 1) ^ 3 := by
    dsimp [k, PEqualNP.Outside.L_lib_2705_aux.kSize]
    have h1 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) (Nat.succ_pos n)
    have h2 : n ≤ (n + 1) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by omega) (n + 1))
    omega
  have hq_bound : q ≤ 256 * (n + 1) ^ 3 := by
    dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize]
    omega
  let s := PEqualNP.Outside.L_lib_2705_aux.sV n
  let m := PEqualNP.Outside.L_lib_2705_aux.mV n
  let t := PEqualNP.Outside.L_lib_2705_aux.tV n
  let port := PEqualNP.Outside.L_lib_2705_aux.portV n
  let cv := PEqualNP.Outside.L_lib_2705_aux.cvV n
  let edgeU := PEqualNP.Outside.L_lib_2705_aux.edgeU eJ
  let edgeV := PEqualNP.Outside.L_lib_2705_aux.edgeV eJ
  let base := @PEqualNP.Outside.L_lib_2705_aux.baseE n
  let tag := PEqualNP.Outside.L_lib_2705_aux.tagE eJ
  refine ⟨k, q, hk_bound, hq_bound, s, m, t, port, edgeU, edgeV, base, tag, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.ne_of_val_ne (by dsimp [s, m, PEqualNP.Outside.L_lib_2705_aux.sV, PEqualNP.Outside.L_lib_2705_aux.mV]; omega)
  · exact Fin.ne_of_val_ne (by dsimp [m, t, PEqualNP.Outside.L_lib_2705_aux.mV, PEqualNP.Outside.L_lib_2705_aux.tV]; omega)
  · exact Fin.ne_of_val_ne (by dsimp [s, t, PEqualNP.Outside.L_lib_2705_aux.sV, PEqualNP.Outside.L_lib_2705_aux.tV]; omega)
  · intro i₁ i₂ h
    ext
    have h' := congrArg Fin.val h
    dsimp [port, PEqualNP.Outside.L_lib_2705_aux.portV] at h'
    omega
  · intro i
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have h' := congrArg Fin.val h <;>
      dsimp [port, s, m, t, PEqualNP.Outside.L_lib_2705_aux.portV,
        PEqualNP.Outside.L_lib_2705_aux.sV, PEqualNP.Outside.L_lib_2705_aux.mV,
        PEqualNP.Outside.L_lib_2705_aux.tV] at h' <;> omega
  · intro j
    let c := eJ j
    let e0 : Fin q := ⟨13 * c.val + 6, by have := c.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize]; omega⟩
    refine ⟨e0, ?_, ?_⟩
    · dsimp [tag, PEqualNP.Outside.L_lib_2705_aux.tagE, e0]
      have hdiv : (13 * c.val + 6) / 13 = c.val := by omega
      have hmod : (13 * c.val + 6) % 13 = 6 := by omega
      have hc' : (⟨(13 * c.val + 6) / 13, by
          have := e0.isLt; dsimp [e0, q, PEqualNP.Outside.L_lib_2705_aux.qSize] at *; omega⟩ : Fin N) = c :=
        Fin.ext hdiv
      simp only [hmod, ite_true]
      rw [hc']
      simp [c]
    · intro e he
      dsimp [tag, PEqualNP.Outside.L_lib_2705_aux.tagE] at he
      split_ifs at he with hmod
      injection he with he'
      have hc : (⟨e.val / 13, by have := e.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize] at *; omega⟩ : Fin N) = c := by
        apply eJ.symm.injective
        simpa [c] using he'
      have hval : e.val / 13 = c.val := congrArg Fin.val hc
      ext
      dsimp [e0]
      omega
  · intro release labels
    let sat := fun l : Lit => labels l.1 ≠ l.2
    have h_good_down : ∃ (h : Fin k → Int) (p : Fin k → Nat → Fin 3) (mid : Fin q → Fin 3) (left right : Fin 3),
        (∀ z, p z 0 = 0 ∧ p z 12 = 0 ∧ (∀ i < 12, p z i ≠ p z (i+1)) ∧
          (∑ i ∈ Finset.range 12, if ((p z i).val+1) % 3 = (p z (i+1)).val then (1 : Int) else -1) =
            6*h z) ∧
        (∀ i, (h (port i) - h s) % 2 = (if labels i then 1 else 0)) ∧
        left ≠ p s 12 ∧ left ≠ p m 12 ∧ right ≠ p m 12 ∧ right ≠ p t 12 ∧
        h m - h s = 1 ∧ h t - h m = -1 ∧ (-1 : Int).natAbs = 1 ∧
        ∀ e, mid e ≠ p (edgeU e) 12 ∧ mid e ≠ p (edgeV e) 12 ∧
          ((h (edgeV e) - h (edgeU e)).natAbs = 1 ∨
            (h (edgeV e) = h (edgeU e) ∧ (tag e).elim (base e) release = true)) := by
      let h := PEqualNP.Outside.L_lib_2705_aux.hDown eJ labels
      have hh := PEqualNP.Outside.L_lib_2705_aux.hDown_range eJ labels
      refine ⟨h, fun z => PEqualNP.Outside.L_lib_2705_aux.choosePath (h z),
        fun _ => 1, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z; exact PEqualNP.Outside.L_lib_2705_aux.choosePath_ok (h z) (hh z)
      · intro i
        dsimp only [h, port, s]
        rw [PEqualNP.Outside.L_lib_2705_aux.hDown_port, PEqualNP.Outside.L_lib_2705_aux.hDown_s]
        by_cases hl : labels i = true <;> simp [hl]
      · dsimp only; rw [(PEqualNP.Outside.L_lib_2705_aux.choosePath_ok (h s) (hh s)).2.1]; decide
      · dsimp only; rw [(PEqualNP.Outside.L_lib_2705_aux.choosePath_ok (h m) (hh m)).2.1]; decide
      · dsimp only; rw [(PEqualNP.Outside.L_lib_2705_aux.choosePath_ok (h m) (hh m)).2.1]; decide
      · dsimp only; rw [(PEqualNP.Outside.L_lib_2705_aux.choosePath_ok (h t) (hh t)).2.1]; decide
      · dsimp only [h, m, s]; simp
      · dsimp only [h, t, m]; simp
      · decide
      · intro e
        refine ⟨?_, ?_, ?_⟩
        · dsimp only; rw [(PEqualNP.Outside.L_lib_2705_aux.choosePath_ok _ (hh _)).2.1]; decide
        · dsimp only; rw [(PEqualNP.Outside.L_lib_2705_aux.choosePath_ok _ (hh _)).2.1]; decide
        · let c : Fin N := ⟨e.val / 13, by have := e.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize] at *; omega⟩
          have hs0 := PEqualNP.Outside.L_lib_2705_aux.hDown_s eJ labels
          have ht0 := PEqualNP.Outside.L_lib_2705_aux.hDown_t eJ labels
          have hport := PEqualNP.Outside.L_lib_2705_aux.hDown_port eJ labels
          have hcv := PEqualNP.Outside.L_lib_2705_aux.hDown_cv eJ labels c
          dsimp only [h, edgeU, edgeV, tag, base, s, t, port, cv,
            PEqualNP.Outside.L_lib_2705_aux.edgeU, PEqualNP.Outside.L_lib_2705_aux.edgeV,
            PEqualNP.Outside.L_lib_2705_aux.tagE, PEqualNP.Outside.L_lib_2705_aux.baseE]
          have hm_lt : e.val % 13 < 13 := Nat.mod_lt _ (by decide)
          rcases (show e.val % 13 = 0 ∨ e.val % 13 = 1 ∨ e.val % 13 = 2 ∨ e.val % 13 = 3 ∨
            e.val % 13 = 4 ∨ e.val % 13 = 5 ∨ e.val % 13 = 6 ∨ e.val % 13 = 7 ∨
            e.val % 13 = 8 ∨ e.val % 13 = 9 ∨ e.val % 13 = 10 ∨ e.val % 13 = 11 ∨
            e.val % 13 = 12 by omega) with
            hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
          simp only [hm]
          · rw [hs0, hcv 0]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
            by_cases h1 : labels (eJ.symm c).1.1 ≠ (eJ.symm c).1.2 <;> simp [h1]
          · rw [hcv 0, hcv 1]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
            by_cases h1 : labels (eJ.symm c).1.1 ≠ (eJ.symm c).1.2 <;>
              by_cases h2 : labels (eJ.symm c).2.1.1 ≠ (eJ.symm c).2.1.2 <;> simp [h1, h2]
          · rw [hcv 1, hcv 2]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
            by_cases h1 : labels (eJ.symm c).2.1.1 ≠ (eJ.symm c).2.1.2 <;>
              by_cases h2 : labels (eJ.symm c).2.2.1 ≠ (eJ.symm c).2.2.2 <;> simp [h1, h2]
          · rw [hcv 2, hcv 7]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
            by_cases h1 : labels (eJ.symm c).2.2.1 ≠ (eJ.symm c).2.2.2 <;> simp [h1]
          · rw [hcv 7, ht0]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]; simp
          · rw [hs0, hcv 6]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]; simp
          · rw [hcv 6, hcv 7]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]; simp
          · by_cases hb : (eJ.symm c).1.2 = true
            · simp only [c, hb, ite_true]; rw [hport, hcv 0]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
              by_cases hl : labels (eJ.symm c).1.1 = true <;> simp [c, hb, hl]
            · simp only [c, hb, Bool.false_eq_true, ite_false]; rw [hport, hcv 3]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
              by_cases hl : labels (eJ.symm c).1.1 = true <;> simp [c, hl]
          · by_cases hb : (eJ.symm c).1.2 = true
            · simp only [c, hb, ite_true]; rw [hport, hcv 0]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
              by_cases hl : labels (eJ.symm c).1.1 = true <;> simp [c, hb, hl]
            · simp only [c, hb, Bool.false_eq_true, ite_false]; rw [hcv 3, hcv 0]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
              by_cases hl : labels (eJ.symm c).1.1 = true <;> simp [c, hb, hl]
          · by_cases hb : (eJ.symm c).2.1.2 = true
            · simp only [c, hb, ite_true]; rw [hport, hcv 1]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
              by_cases hl : labels (eJ.symm c).2.1.1 = true <;> simp [c, hb, hl]
            · simp only [c, hb, Bool.false_eq_true, ite_false]; rw [hport, hcv 4]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
              by_cases hl : labels (eJ.symm c).2.1.1 = true <;> simp [c, hl]
          · by_cases hb : (eJ.symm c).2.1.2 = true
            · simp only [c, hb, ite_true]; rw [hport, hcv 1]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
              by_cases hl : labels (eJ.symm c).2.1.1 = true <;> simp [c, hb, hl]
            · simp only [c, hb, Bool.false_eq_true, ite_false]; rw [hcv 4, hcv 1]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
              by_cases hl : labels (eJ.symm c).2.1.1 = true <;> simp [c, hb, hl]
          · by_cases hb : (eJ.symm c).2.2.2 = true
            · simp only [c, hb, ite_true]; rw [hport, hcv 2]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
              by_cases hl : labels (eJ.symm c).2.2.1 = true <;> simp [c, hb, hl]
            · simp only [c, hb, Bool.false_eq_true, ite_false]; rw [hport, hcv 5]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
              by_cases hl : labels (eJ.symm c).2.2.1 = true <;> simp [c, hl]
          · by_cases hb : (eJ.symm c).2.2.2 = true
            · simp only [c, hb, ite_true]; rw [hport, hcv 2]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
              by_cases hl : labels (eJ.symm c).2.2.1 = true <;> simp [c, hb, hl]
            · simp only [c, hb, Bool.false_eq_true, ite_false]; rw [hcv 5, hcv 2]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hDownCV]
              by_cases hl : labels (eJ.symm c).2.2.1 = true <;> simp [c, hb, hl]
    refine ⟨h_good_down, ?_⟩
    constructor
    · rintro ⟨h, p, mid, left, right, _, hport, _, _, _, _, hm_eq, ht_eq, _, hedges⟩ j
      by_contra hbad
      simp only [not_or, Bool.not_eq_true] at hbad
      rcases hbad with ⟨hrel, hs1, hs2, hs3⟩
      let c := eJ j
      have hc_eq : eJ.symm c = j := eJ.symm_apply_apply j
      have h_lit_even : ∀ (r : Fin 3) (l : Lit) (hl : ¬ sat l),
          let o := cv c ⟨r.val, by omega⟩
          let aux := cv c ⟨3 + r.val, by omega⟩
          (∀ e : Fin q, e.val / 13 = c.val →
            (e.val % 13 = 7 + 2 * r.val →
              edgeU e = port l.1 ∧ edgeV e = (if l.2 then o else aux) ∧
              tag e = none ∧ base e = false) ∧
            (e.val % 13 = 8 + 2 * r.val →
              edgeU e = (if l.2 then port l.1 else aux) ∧ edgeV e = o ∧
              tag e = none ∧ base e = false)) →
          (h o - h s) % 2 = 0 := by
        intro r l hl o aux hspec
        let e1 : Fin q := ⟨13 * c.val + (7 + 2 * r.val), by have := c.isLt; have := r.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize]; omega⟩
        let e2 : Fin q := ⟨13 * c.val + (8 + 2 * r.val), by have := c.isLt; have := r.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize]; omega⟩
        have hd1 : e1.val / 13 = c.val := by dsimp [e1]; omega
        have hm1 : e1.val % 13 = 7 + 2 * r.val := by dsimp [e1]; omega
        have hd2 : e2.val / 13 = c.val := by dsimp [e2]; omega
        have hm2 : e2.val % 13 = 8 + 2 * r.val := by dsimp [e2]; omega
        have ⟨hu1, hv1, ht1, hb1⟩ := (hspec e1 hd1).1 hm1
        have ⟨hu2, hv2, ht2, hb2⟩ := (hspec e2 hd2).2 hm2
        have hstep1 := (hedges e1).2.2
        rw [hu1, hv1, ht1, hb1] at hstep1
        simp only [Option.elim_none, Bool.false_eq_true, and_false, or_false] at hstep1
        have hstep2 := (hedges e2).2.2
        rw [hu2, hv2, ht2, hb2] at hstep2
        simp only [Option.elim_none, Bool.false_eq_true, and_false, or_false] at hstep2
        have hpv := hport l.1
        by_cases hb : l.2 = true
        · simp only [hb, ite_true] at hstep1
          have hlab : labels l.1 = true := by
            by_contra hf
            exact hl (by simp [sat, hb, hf])
          simp only [hlab, ite_true] at hpv
          omega
        · have hb' : l.2 = false := Bool.eq_false_iff.mpr hb
          simp only [hb', Bool.false_eq_true, ite_false] at hstep1 hstep2
          have hlab : labels l.1 = false := by
            by_contra ht'
            exact hl (by simp [sat, hb', ht'])
          simp only [hlab, Bool.false_eq_true, ite_false] at hpv
          omega
      have ho1 : (h (cv c 0) - h s) % 2 = 0 := by
        refine h_lit_even 0 j.1 hs1 (fun e hd => ?_)
        have hc' : (⟨e.val / 13, by have := e.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize] at *; omega⟩ : Fin N) = c := Fin.ext hd
        constructor <;> intro hm <;>
        refine ⟨by dsimp [edgeU, PEqualNP.Outside.L_lib_2705_aux.edgeU]; rw [hm, hc', hc_eq]; rfl,
          by dsimp [edgeV, PEqualNP.Outside.L_lib_2705_aux.edgeV]; rw [hm, hc', hc_eq]; rfl,
          by dsimp [tag, PEqualNP.Outside.L_lib_2705_aux.tagE]; simp [show e.val % 13 ≠ 6 by omega],
          by dsimp [base, PEqualNP.Outside.L_lib_2705_aux.baseE]; rw [hm]; decide⟩
      have ho2 : (h (cv c 1) - h s) % 2 = 0 := by
        refine h_lit_even 1 j.2.1 hs2 (fun e hd => ?_)
        have hc' : (⟨e.val / 13, by have := e.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize] at *; omega⟩ : Fin N) = c := Fin.ext hd
        constructor <;> intro hm <;>
        refine ⟨by dsimp [edgeU, PEqualNP.Outside.L_lib_2705_aux.edgeU]; rw [hm, hc', hc_eq]; rfl,
          by dsimp [edgeV, PEqualNP.Outside.L_lib_2705_aux.edgeV]; rw [hm, hc', hc_eq]; rfl,
          by dsimp [tag, PEqualNP.Outside.L_lib_2705_aux.tagE]; simp [show e.val % 13 ≠ 6 by omega],
          by dsimp [base, PEqualNP.Outside.L_lib_2705_aux.baseE]; rw [hm]; decide⟩
      have ho3 : (h (cv c 2) - h s) % 2 = 0 := by
        refine h_lit_even 2 j.2.2 hs3 (fun e hd => ?_)
        have hc' : (⟨e.val / 13, by have := e.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize] at *; omega⟩ : Fin N) = c := Fin.ext hd
        constructor <;> intro hm <;>
        refine ⟨by dsimp [edgeU, PEqualNP.Outside.L_lib_2705_aux.edgeU]; rw [hm, hc', hc_eq]; rfl,
          by dsimp [edgeV, PEqualNP.Outside.L_lib_2705_aux.edgeV]; rw [hm, hc', hc_eq]; rfl,
          by dsimp [tag, PEqualNP.Outside.L_lib_2705_aux.tagE]; simp [show e.val % 13 ≠ 6 by omega],
          by dsimp [base, PEqualNP.Outside.L_lib_2705_aux.baseE]; rw [hm]; decide⟩
      have hsp : (h (cv c 7) - h s) % 2 = 0 := by
        let e5 : Fin q := ⟨13 * c.val + 5, by have := c.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize]; omega⟩
        let e6 : Fin q := ⟨13 * c.val + 6, by have := c.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize]; omega⟩
        have h5 := (hedges e5).2.2
        have h6 := (hedges e6).2.2
        have hd5 : e5.val / 13 = c.val := by dsimp [e5]; omega
        have hm5 : e5.val % 13 = 5 := by dsimp [e5]; omega
        have hd6 : e6.val / 13 = c.val := by dsimp [e6]; omega
        have hm6 : e6.val % 13 = 6 := by dsimp [e6]; omega
        have hc5 : (⟨e5.val / 13, by have := e5.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize] at *; omega⟩ : Fin N) = c := Fin.ext hd5
        have hc6 : (⟨e6.val / 13, by have := e6.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize] at *; omega⟩ : Fin N) = c := Fin.ext hd6
        have hu5 : edgeU e5 = s := by dsimp [edgeU, PEqualNP.Outside.L_lib_2705_aux.edgeU]; rw [hm5]; rfl
        have hv5 : edgeV e5 = cv c 6 := by dsimp [edgeV, PEqualNP.Outside.L_lib_2705_aux.edgeV]; rw [hm5, hc5]; rfl
        have ht5 : tag e5 = none := by dsimp [tag, PEqualNP.Outside.L_lib_2705_aux.tagE]; simp [hm5]
        have hb5 : base e5 = false := by dsimp [base, PEqualNP.Outside.L_lib_2705_aux.baseE]; rw [hm5]; decide
        have hu6 : edgeU e6 = cv c 6 := by dsimp [edgeU, PEqualNP.Outside.L_lib_2705_aux.edgeU]; rw [hm6, hc6]; rfl
        have hv6 : edgeV e6 = cv c 7 := by dsimp [edgeV, PEqualNP.Outside.L_lib_2705_aux.edgeV]; rw [hm6, hc6]; rfl
        have ht6 : tag e6 = some j := by dsimp [tag, PEqualNP.Outside.L_lib_2705_aux.tagE]; simp [hm6, hc6, hc_eq]
        rw [hu5, hv5, ht5, hb5] at h5
        simp only [Option.elim_none, Bool.false_eq_true, and_false, or_false] at h5
        rw [hu6, hv6, ht6] at h6
        simp only [Option.elim_some, hrel, Bool.false_eq_true, and_false, or_false] at h6
        omega
      have path_step : ∀ (idx : Nat) (hidx : idx < 5) (a b : Fin k),
          (∀ e : Fin q, e.val / 13 = c.val → e.val % 13 = idx →
            edgeU e = a ∧ edgeV e = b ∧ tag e = none ∧ base e = true) →
          (h a - h s) % 2 = 0 → (h b - h s) % 2 = 0 → h b = h a := by
        intro idx hidx a b hspec ha hb
        let e : Fin q := ⟨13 * c.val + idx, by have := c.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize]; omega⟩
        have hd : e.val / 13 = c.val := by dsimp [e]; omega
        have hm : e.val % 13 = idx := by dsimp [e]; omega
        obtain ⟨hu, hv, ht, _⟩ := hspec e hd hm
        have hs' := (hedges e).2.2
        rw [hu, hv, ht] at hs'
        omega
      have e0_eq : h (cv c 0) = h s := path_step 0 (by omega) s (cv c 0) (fun e hd hm =>
        have hc' : (⟨e.val / 13, by have := e.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize] at *; omega⟩ : Fin N) = c := Fin.ext hd
        ⟨by dsimp [edgeU, PEqualNP.Outside.L_lib_2705_aux.edgeU]; rw [hm]; rfl,
         by dsimp [edgeV, PEqualNP.Outside.L_lib_2705_aux.edgeV]; rw [hm, hc']; rfl,
         by dsimp [tag, PEqualNP.Outside.L_lib_2705_aux.tagE]; simp [hm],
         by dsimp [base, PEqualNP.Outside.L_lib_2705_aux.baseE]; rw [hm]; decide⟩) (by simp) ho1
      have e1_eq : h (cv c 1) = h (cv c 0) := path_step 1 (by omega) (cv c 0) (cv c 1) (fun e hd hm =>
        have hc' : (⟨e.val / 13, by have := e.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize] at *; omega⟩ : Fin N) = c := Fin.ext hd
        ⟨by dsimp [edgeU, PEqualNP.Outside.L_lib_2705_aux.edgeU]; rw [hm, hc']; rfl,
         by dsimp [edgeV, PEqualNP.Outside.L_lib_2705_aux.edgeV]; rw [hm, hc']; rfl,
         by dsimp [tag, PEqualNP.Outside.L_lib_2705_aux.tagE]; simp [hm],
         by dsimp [base, PEqualNP.Outside.L_lib_2705_aux.baseE]; rw [hm]; decide⟩) ho1 ho2
      have e2_eq : h (cv c 2) = h (cv c 1) := path_step 2 (by omega) (cv c 1) (cv c 2) (fun e hd hm =>
        have hc' : (⟨e.val / 13, by have := e.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize] at *; omega⟩ : Fin N) = c := Fin.ext hd
        ⟨by dsimp [edgeU, PEqualNP.Outside.L_lib_2705_aux.edgeU]; rw [hm, hc']; rfl,
         by dsimp [edgeV, PEqualNP.Outside.L_lib_2705_aux.edgeV]; rw [hm, hc']; rfl,
         by dsimp [tag, PEqualNP.Outside.L_lib_2705_aux.tagE]; simp [hm],
         by dsimp [base, PEqualNP.Outside.L_lib_2705_aux.baseE]; rw [hm]; decide⟩) ho2 ho3
      have e3_eq : h (cv c 7) = h (cv c 2) := path_step 3 (by omega) (cv c 2) (cv c 7) (fun e hd hm =>
        have hc' : (⟨e.val / 13, by have := e.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize] at *; omega⟩ : Fin N) = c := Fin.ext hd
        ⟨by dsimp [edgeU, PEqualNP.Outside.L_lib_2705_aux.edgeU]; rw [hm, hc']; rfl,
         by dsimp [edgeV, PEqualNP.Outside.L_lib_2705_aux.edgeV]; rw [hm, hc']; rfl,
         by dsimp [tag, PEqualNP.Outside.L_lib_2705_aux.tagE]; simp [hm],
         by dsimp [base, PEqualNP.Outside.L_lib_2705_aux.baseE]; rw [hm]; decide⟩) ho3 hsp
      let e4 : Fin q := ⟨13 * c.val + 4, by have := c.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize]; omega⟩
      have hd4 : e4.val / 13 = c.val := by dsimp [e4]; omega
      have hm4 : e4.val % 13 = 4 := by dsimp [e4]; omega
      have hc4 : (⟨e4.val / 13, by have := e4.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize] at *; omega⟩ : Fin N) = c := Fin.ext hd4
      have h4 := (hedges e4).2.2
      have hu4 : edgeU e4 = cv c 7 := by dsimp [edgeU, PEqualNP.Outside.L_lib_2705_aux.edgeU]; rw [hm4, hc4]; rfl
      have hv4 : edgeV e4 = t := by dsimp [edgeV, PEqualNP.Outside.L_lib_2705_aux.edgeV]; rw [hm4]; rfl
      have ht4 : tag e4 = none := by dsimp [tag, PEqualNP.Outside.L_lib_2705_aux.tagE]; simp [hm4]
      rw [hu4, hv4, ht4] at h4
      omega
    · intro hsat
      let h := PEqualNP.Outside.L_lib_2705_aux.hUp eJ release labels
      have hh := PEqualNP.Outside.L_lib_2705_aux.hUp_range eJ release labels
      refine ⟨h, fun z => PEqualNP.Outside.L_lib_2705_aux.choosePath (h z),
        fun _ => 1, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z; exact PEqualNP.Outside.L_lib_2705_aux.choosePath_ok (h z) (hh z)
      · intro i
        dsimp only [h, port, s]
        rw [PEqualNP.Outside.L_lib_2705_aux.hUp_port, PEqualNP.Outside.L_lib_2705_aux.hUp_s]
        by_cases hl : labels i = true <;> simp [hl]
      · dsimp only; rw [(PEqualNP.Outside.L_lib_2705_aux.choosePath_ok (h s) (hh s)).2.1]; decide
      · dsimp only; rw [(PEqualNP.Outside.L_lib_2705_aux.choosePath_ok (h m) (hh m)).2.1]; decide
      · dsimp only; rw [(PEqualNP.Outside.L_lib_2705_aux.choosePath_ok (h m) (hh m)).2.1]; decide
      · dsimp only; rw [(PEqualNP.Outside.L_lib_2705_aux.choosePath_ok (h t) (hh t)).2.1]; decide
      · dsimp only [h, m, s]; simp
      · dsimp only [h, t, m]; simp
      · decide
      · intro e
        refine ⟨?_, ?_, ?_⟩
        · dsimp only; rw [(PEqualNP.Outside.L_lib_2705_aux.choosePath_ok _ (hh _)).2.1]; decide
        · dsimp only; rw [(PEqualNP.Outside.L_lib_2705_aux.choosePath_ok _ (hh _)).2.1]; decide
        · let c : Fin N := ⟨e.val / 13, by have := e.isLt; dsimp [q, PEqualNP.Outside.L_lib_2705_aux.qSize] at *; omega⟩
          have hcj := hsat (eJ.symm c)
          have hs0 := PEqualNP.Outside.L_lib_2705_aux.hUp_s eJ release labels
          have ht2 := PEqualNP.Outside.L_lib_2705_aux.hUp_t eJ release labels
          have hport := PEqualNP.Outside.L_lib_2705_aux.hUp_port eJ release labels
          have hcv := PEqualNP.Outside.L_lib_2705_aux.hUp_cv eJ release labels c
          dsimp only [h, edgeU, edgeV, tag, base, s, t, port, cv,
            PEqualNP.Outside.L_lib_2705_aux.edgeU, PEqualNP.Outside.L_lib_2705_aux.edgeV,
            PEqualNP.Outside.L_lib_2705_aux.tagE, PEqualNP.Outside.L_lib_2705_aux.baseE]
          have hm_lt : e.val % 13 < 13 := Nat.mod_lt _ (by decide)
          rcases (show e.val % 13 = 0 ∨ e.val % 13 = 1 ∨ e.val % 13 = 2 ∨ e.val % 13 = 3 ∨
            e.val % 13 = 4 ∨ e.val % 13 = 5 ∨ e.val % 13 = 6 ∨ e.val % 13 = 7 ∨
            e.val % 13 = 8 ∨ e.val % 13 = 9 ∨ e.val % 13 = 10 ∨ e.val % 13 = 11 ∨
            e.val % 13 = 12 by omega) with
            hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
          simp only [hm]
          · rw [hs0, hcv 0]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
            by_cases h1 : labels (eJ.symm c).1.1 ≠ (eJ.symm c).1.2 <;> simp [h1]
          · rw [hcv 0, hcv 1]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
            by_cases h1 : labels (eJ.symm c).1.1 ≠ (eJ.symm c).1.2 <;>
              by_cases h2 : labels (eJ.symm c).2.1.1 ≠ (eJ.symm c).2.1.2 <;> simp [h1, h2]
          · rw [hcv 1, hcv 2]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
            by_cases h1 : labels (eJ.symm c).1.1 ≠ (eJ.symm c).1.2 <;>
              by_cases h2 : labels (eJ.symm c).2.1.1 ≠ (eJ.symm c).2.1.2 <;>
              by_cases h3 : labels (eJ.symm c).2.2.1 ≠ (eJ.symm c).2.2.2 <;> simp [h1, h2, h3]
          · rw [hcv 2, hcv 7]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
            by_cases hr : release (eJ.symm c) = true
            · simp only [hr, ite_true]
              by_cases h1 : labels (eJ.symm c).1.1 ≠ (eJ.symm c).1.2 <;>
                by_cases h2 : labels (eJ.symm c).2.1.1 ≠ (eJ.symm c).2.1.2 <;>
                by_cases h3 : labels (eJ.symm c).2.2.1 ≠ (eJ.symm c).2.2.2 <;> simp [h1, h2, h3]
            · simp only [hr, Bool.false_eq_true, ite_false]
              have h3 : (labels (eJ.symm c).1.1 ≠ (eJ.symm c).1.2) ∨
                  (labels (eJ.symm c).2.1.1 ≠ (eJ.symm c).2.1.2) ∨
                  (labels (eJ.symm c).2.2.1 ≠ (eJ.symm c).2.2.2) := by
                rcases hcj with hr' | h1 | h2 | h3
                · exact absurd hr' hr
                · exact Or.inl h1
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr h3)
              rcases h3 with h1 | h2 | h3
              · by_cases hz : labels (eJ.symm c).2.2.1 ≠ (eJ.symm c).2.2.2 <;> simp [h1, hz]
              · by_cases hz : labels (eJ.symm c).2.2.1 ≠ (eJ.symm c).2.2.2 <;> simp [h2, hz]
              · simp [h3]
          · rw [hcv 7, ht2]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
            by_cases hr : release (eJ.symm c) = true <;> simp [hr]
          · rw [hs0, hcv 6]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]; simp
          · rw [hcv 6, hcv 7]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
            by_cases hr : release (eJ.symm c) = true <;> simp [c, hr]
          · by_cases hb : (eJ.symm c).1.2 = true
            · simp only [c, hb, ite_true]; rw [hport, hcv 0]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
              by_cases hl : labels (eJ.symm c).1.1 = true <;> simp [c, hb, hl]
            · simp only [c, hb, Bool.false_eq_true, ite_false]; rw [hport, hcv 3]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
              by_cases hl : labels (eJ.symm c).1.1 = true <;> simp [c, hl]
          · by_cases hb : (eJ.symm c).1.2 = true
            · simp only [c, hb, ite_true]; rw [hport, hcv 0]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
              by_cases hl : labels (eJ.symm c).1.1 = true <;> simp [c, hb, hl]
            · simp only [c, hb, Bool.false_eq_true, ite_false]; rw [hcv 3, hcv 0]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
              by_cases hl : labels (eJ.symm c).1.1 = true <;> simp [c, hb, hl]
          · by_cases hb : (eJ.symm c).2.1.2 = true
            · simp only [c, hb, ite_true]; rw [hport, hcv 1]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
              by_cases hl : labels (eJ.symm c).2.1.1 = true <;> (simp [c, hb, hl]; try (split_ifs <;> simp))
            · simp only [c, hb, Bool.false_eq_true, ite_false]; rw [hport, hcv 4]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
              by_cases hl : labels (eJ.symm c).2.1.1 = true <;> simp [c, hl]
          · by_cases hb : (eJ.symm c).2.1.2 = true
            · simp only [c, hb, ite_true]; rw [hport, hcv 1]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
              by_cases hl : labels (eJ.symm c).2.1.1 = true <;> (simp [c, hb, hl]; try (split_ifs <;> simp))
            · simp only [c, hb, Bool.false_eq_true, ite_false]; rw [hcv 4, hcv 1]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
              by_cases hl : labels (eJ.symm c).2.1.1 = true <;> (simp [c, hb, hl]; try (split_ifs <;> simp))
          · by_cases hb : (eJ.symm c).2.2.2 = true
            · simp only [c, hb, ite_true]; rw [hport, hcv 2]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
              by_cases hl : labels (eJ.symm c).2.2.1 = true <;> (simp [c, hb, hl]; try (split_ifs <;> simp))
            · simp only [c, hb, Bool.false_eq_true, ite_false]; rw [hport, hcv 5]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
              by_cases hl : labels (eJ.symm c).2.2.1 = true <;> simp [c, hl]
          · by_cases hb : (eJ.symm c).2.2.2 = true
            · simp only [c, hb, ite_true]; rw [hport, hcv 2]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
              by_cases hl : labels (eJ.symm c).2.2.1 = true <;> (simp [c, hb, hl]; try (split_ifs <;> simp))
            · simp only [c, hb, Bool.false_eq_true, ite_false]; rw [hcv 5, hcv 2]; dsimp [PEqualNP.Outside.L_lib_2705_aux.hUpCV]
              by_cases hl : labels (eJ.symm c).2.2.1 = true <;> (simp [c, hb, hl]; try (split_ifs <;> simp))
