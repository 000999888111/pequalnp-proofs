import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_15309

variable {R : Type*} [CommRing R]

def P1 {n : ℕ} (c : Fin n → R) : R := (Finset.univ : Finset (Fin n)).sum c
def P2 {n : ℕ} (c : Fin n → R) : R := (Finset.univ : Finset (Fin n)).sum (fun i =>
  (Finset.univ.filter (fun j : Fin n => i < j)).sum (fun j => c i * c j))
def P3 {n : ℕ} (c : Fin n → R) : R := (Finset.univ : Finset (Fin n)).sum (fun i =>
  (Finset.univ.filter (fun j : Fin n => i < j)).sum (fun j =>
    (Finset.univ.filter (fun k : Fin n => j < k)).sum (fun k => c i * c j * c k)))
def P4 {n : ℕ} (c : Fin n → R) : R := (Finset.univ : Finset (Fin n)).sum (fun i =>
  (Finset.univ.filter (fun j : Fin n => i < j)).sum (fun j =>
    (Finset.univ.filter (fun k : Fin n => j < k)).sum (fun k =>
      (Finset.univ.filter (fun l : Fin n => k < l)).sum (fun l => c i * c j * c k * c l))))

theorem fs {n : ℕ} (i : Fin n) (g : Fin (n + 1) → R) :
    (Finset.univ.filter (fun j : Fin (n + 1) => i.succ < j)).sum g =
      (Finset.univ.filter (fun j : Fin n => i < j)).sum (fun j => g j.succ) := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_lt_succ_iff]

theorem f0 {n : ℕ} (g : Fin (n + 1) → R) :
    (Finset.univ.filter (fun j : Fin (n + 1) => (0 : Fin (n + 1)) < j)).sum g =
      (Finset.univ : Finset (Fin n)).sum (fun j => g j.succ) := by
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_pos]

theorem r1 {n : ℕ} (c : Fin (n + 1) → R) : P1 c = P1 (fun i => c i.succ) + c 0 := by
  simp only [P1, Fin.sum_univ_succ]; ring

theorem r2 {n : ℕ} (c : Fin (n + 1) → R) :
    P2 c = P2 (fun i => c i.succ) + c 0 * P1 (fun i => c i.succ) := by
  simp only [P2, P1, Fin.sum_univ_succ, f0, fs, Finset.mul_sum]; ring

theorem r3 {n : ℕ} (c : Fin (n + 1) → R) :
    P3 c = P3 (fun i => c i.succ) + c 0 * P2 (fun i => c i.succ) := by
  simp only [P3, P2, Fin.sum_univ_succ, f0, fs, Finset.mul_sum, mul_assoc]; ring

theorem r4 {n : ℕ} (c : Fin (n + 1) → R) :
    P4 c = P4 (fun i => c i.succ) + c 0 * P3 (fun i => c i.succ) := by
  simp only [P4, P3, Fin.sum_univ_succ, f0, fs, Finset.mul_sum, mul_assoc]; ring

def st (s : R × R × R × R) (x : R) : R × R × R × R :=
  (s.1 + x, s.2.1 + x * s.1, s.2.2.1 + x * s.2.1, s.2.2.2 + x * s.2.2.1)

def E : (n : ℕ) → (Fin n → R) → R × R × R × R
  | 0, _ => (0, 0, 0, 0)
  | n + 1, c => st (E n (fun i => c i.succ)) (c 0)

theorem PE : ∀ (n : ℕ) (c : Fin n → R), (P1 c, P2 c, P3 c, P4 c) = E n c
  | 0, c => by simp [P1, P2, P3, P4, E]
  | n + 1, c => by
    rw [E, ← PE n, r1, r2, r3, r4]; rfl


def G (s : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 :=
  s.2.2.2 + s.1 * s.2.2.1 - s.2.1 * s.2.1 - s.2.1

def QQ (c : Fin 9 → ZMod 3) : Prop :=
  ((∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 9 => c i = k)).card ≤ 4) → G (E 9 c) = 0) ∧
  ((∀ i : Fin 9, c i ≠ c (i + 1)) →
    ∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 9 => c i = k)).card ≤ 4)

instance (c : Fin 9 → ZMod 3) : Decidable (QQ c) := by unfold QQ; infer_instance

theorem red {P : (Fin 9 → ZMod 3) → Prop}
    (h : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 : ZMod 3, P ![a0, a1, a2, a3, a4, a5, a6, a7, a8])
    (c : Fin 9 → ZMod 3) : P c := by
  have hc : c = ![c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8] := by
    funext i; fin_cases i <;> rfl
  rw [hc]; exact h _ _ _ _ _ _ _ _ _

theorem all3 {p : ZMod 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ a, p a := by
  intro a; fin_cases a
  · exact h0
  · exact h1
  · exact h2

theorem q000 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![0, 0, 0, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q001 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![0, 0, 1, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q002 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![0, 0, 2, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q010 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![0, 1, 0, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q011 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![0, 1, 1, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q012 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![0, 1, 2, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q020 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![0, 2, 0, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q021 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![0, 2, 1, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q022 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![0, 2, 2, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q100 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![1, 0, 0, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q101 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![1, 0, 1, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q102 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![1, 0, 2, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q110 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![1, 1, 0, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q111 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![1, 1, 1, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q112 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![1, 1, 2, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q120 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![1, 2, 0, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q121 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![1, 2, 1, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q122 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![1, 2, 2, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q200 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![2, 0, 0, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q201 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![2, 0, 1, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q202 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![2, 0, 2, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q210 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![2, 1, 0, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q211 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![2, 1, 1, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q212 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![2, 1, 2, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q220 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![2, 2, 0, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q221 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![2, 2, 1, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem q222 : ∀ a3 a4 a5 a6 a7 a8 : ZMod 3, QQ ![2, 2, 2, a3, a4, a5, a6, a7, a8] := by
  decide +kernel

theorem qall : ∀ c : Fin 9 → ZMod 3, QQ c := by
  apply red
  refine all3 (all3 ?_ ?_ ?_) (all3 ?_ ?_ ?_) (all3 ?_ ?_ ?_)
  · exact all3 q000 q001 q002
  · exact all3 q010 q011 q012
  · exact all3 q020 q021 q022
  · exact all3 q100 q101 q102
  · exact all3 q110 q111 q112
  · exact all3 q120 q121 q122
  · exact all3 q200 q201 q202
  · exact all3 q210 q211 q212
  · exact all3 q220 q221 q222

end PEqualNP.Outside.L_lib_15309

theorem PEqualNP.Outside.L_lib_15309 : (let e1f : (Fin 9 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 9)).sum c;
let e2f : (Fin 9 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 9)).sum (fun i =>
  (Finset.univ.filter (fun j : Fin 9 => i < j)).sum (fun j => c i * c j));
let e3f : (Fin 9 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 9)).sum (fun i =>
  (Finset.univ.filter (fun j : Fin 9 => i < j)).sum (fun j =>
    (Finset.univ.filter (fun k : Fin 9 => j < k)).sum (fun k => c i * c j * c k)));
let e4f : (Fin 9 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 9)).sum (fun i =>
  (Finset.univ.filter (fun j : Fin 9 => i < j)).sum (fun j =>
    (Finset.univ.filter (fun k : Fin 9 => j < k)).sum (fun k =>
      (Finset.univ.filter (fun l : Fin 9 => k < l)).sum (fun l => c i * c j * c k * c l))));
(∀ c : Fin 9 → ZMod 3,
  (∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 9 => c i = k)).card ≤ 4) →
  e4f c + e1f c * e3f c - e2f c * e2f c - e2f c = 0) ∧
(∀ c : Fin 9 → ZMod 3, (∀ i : Fin 9, c i ≠ c (i + 1)) →
  (∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 9 => c i = k)).card ≤ 4) ∧
  e4f c + e1f c * e3f c - e2f c * e2f c - e2f c = 0) ∧
(let w : Fin 9 → ZMod 3 := fun i => if i.val < 5 then 0 else if i.val < 7 then 1 else 2;
 (Finset.univ.filter (fun i : Fin 9 => w i = 0)).card = 5 ∧
 e4f w + e1f w * e3f w - e2f w * e2f w - e2f w = 2)) := by
  intro e1f e2f e3f e4f
  have key : ∀ c : Fin 9 → ZMod 3,
      e4f c + e1f c * e3f c - e2f c * e2f c - e2f c = PEqualNP.Outside.L_lib_15309.G (PEqualNP.Outside.L_lib_15309.E 9 c) := by
    intro c
    show PEqualNP.Outside.L_lib_15309.P4 c + PEqualNP.Outside.L_lib_15309.P1 c * PEqualNP.Outside.L_lib_15309.P3 c
      - PEqualNP.Outside.L_lib_15309.P2 c * PEqualNP.Outside.L_lib_15309.P2 c - PEqualNP.Outside.L_lib_15309.P2 c = _
    rw [← PEqualNP.Outside.L_lib_15309.PE 9 c]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rw [key]
    exact (PEqualNP.Outside.L_lib_15309.qall c).1 hc
  · intro c hc
    have hk := (PEqualNP.Outside.L_lib_15309.qall c).2 hc
    refine ⟨hk, ?_⟩
    rw [key]
    exact (PEqualNP.Outside.L_lib_15309.qall c).1 hk
  · intro w
    refine ⟨by decide, ?_⟩
    rw [key]
    decide
