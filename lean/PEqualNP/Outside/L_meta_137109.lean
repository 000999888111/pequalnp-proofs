import PEqualNP.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin

namespace PEqualNP.Outside.L_meta_137109_aux

open PEqualNP.AndCount AndCountCircuit

abbrev W := AndCountCircuit 8

def vars (C : W) (i : Fin C.size) (s : Bool) := if s then C.rightVars i else C.leftVars i
def deps (C : W) (i : Fin C.size) (s : Bool) := if s then C.rightGates i else C.leftGates i

def Cert (C : W) (U : Finset (Fin 8)) (s : Fin C.size → Bool) (A : Fin C.size → Prop) : Prop :=
  (∀ v ∈ C.outVars, v ∉ U) ∧ (∀ j ∈ C.outGates, A j) ∧
  ∀ i, A i → (∀ v ∈ vars C i (s i), v ∉ U) ∧ (∀ j ∈ deps C i (s i), j < i → A j)

theorem side_zero {k : ℕ} {U B : Finset (Fin 8)} {D : Finset (Fin k)} {i : Fin k} {f : Fin k → Bool} :
    sideTrue U B D i f = false ↔
    (∀ v ∈ B, v ∉ U) ∧ (∀ j ∈ D, j < i → f j = false) := by
  simp [sideTrue]

theorem cert_sound {C : W} {U s A} (h : Cert C U s A) : C.eval U = false := by
  have zero (d : ℕ) : ∀ i, A i → C.gateValFuel U d i = false := by
    induction d with
    | zero => intro i hi; rfl
    | succ d ih =>
      intro i hi
      obtain ⟨hb, hd⟩ := h.2.2 i hi
      have hz := (side_zero (U := U) (B := vars C i (s i)) (D := deps C i (s i))
        (f := C.gateValFuel U d) (i := i)).2 ⟨hb, fun j hj hji => ih j (hd j hj hji)⟩
      cases e : s i <;> simp [vars, deps, e] at hz <;> simp [gateValFuel, hz]
  simp only [eval, decide_eq_false_iff_not, not_or, not_exists, not_and]
  exact ⟨h.1, fun j hj => by simp [gateVal, zero _ j (h.2.1 j hj)]⟩

theorem side_congr {k : ℕ} (U B : Finset (Fin 8)) (D : Finset (Fin k)) (i : Fin k)
    {f g : Fin k → Bool} (eq : ∀ j, j < i → f j = g j) :
    sideTrue U B D i f = sideTrue U B D i g := by
  unfold sideTrue
  congr 1
  apply propext
  apply or_congr_right
  constructor <;> rintro ⟨j,hj,hji,hv⟩ <;> exact ⟨j,hj,hji,by simpa [eq j hji] using hv⟩

theorem stable (C : W) (U : Finset (Fin 8)) (i : Fin C.size) :
    ∀ a b : ℕ, i.val < a → i.val < b → C.gateValFuel U a i = C.gateValFuel U b i := by
  induction i using (measure (fun j : Fin C.size => j.val)).wf.induction with
  | h i ih =>
    intro a b ha hb
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        have same (j : Fin C.size) (hj : j < i) := ih j hj a b (by omega) (by omega)
        simp only [gateValFuel]
        rw [side_congr _ _ _ _ same, side_congr U (C.rightVars i) _ _ same]

def pick (C : W) (U : Finset (Fin 8)) (i : Fin C.size) : Bool :=
  sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)

theorem cert_of_false {C : W} {U : Finset (Fin 8)} (he : C.eval U = false) :
    Cert C U (pick C U) (fun i => C.gateVal U i = false) := by
  simp [eval] at he
  refine ⟨he.1, he.2, ?_⟩
  intro i hi
  have step := stable C U i C.size (C.size+1) i.isLt (by omega)
  change C.gateVal U i = (_ && _) at step
  rw [hi] at step
  cases h : pick C U i with
  | false => exact side_zero.1 (show sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) = false from h)
  | true =>
    have hl : sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) = true := h
    change false = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) && sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) at step
    rw [hl, Bool.true_and] at step
    simpa [h, vars, deps] using (side_zero.1 step.symm)

theorem separated {C : W} {I J : Finset (Fin 8)} {s A B}
    (hi : Cert C I s A) (hj : Cert C J s B)
    (extend : ∀ v, v ∉ I → C.eval (insert v I) = true) : J ⊆ I := by
  intro v hv
  by_contra h
  have hcert : Cert C (insert v I) s (fun i => A i ∧ B i) := by
    refine ⟨?_, fun j hm => ⟨hi.2.1 j hm,hj.2.1 j hm⟩, ?_⟩
    · intro x hx; simp only [Finset.mem_insert, not_or]
      exact ⟨fun e => hj.1 x hx (e ▸ hv),hi.1 x hx⟩
    · intro i hab
      obtain ⟨hiV,hiD⟩ := hi.2.2 i hab.1
      obtain ⟨hjV,hjD⟩ := hj.2.2 i hab.2
      refine ⟨?_, fun j hD hji => ⟨hiD j hD hji,hjD j hD hji⟩⟩
      intro x hx; simp only [Finset.mem_insert, not_or]
      exact ⟨fun e => hjV x hx (e ▸ hv),hiV x hx⟩
  have opposite := cert_sound hcert
  rw [extend v h] at opposite
  contradiction

def rows : Fin 8 → Finset (Fin 8) := ![{0,1,2,3},{0,2,4},{1,3,5},{4,5},{0,1,6},{0,4,6},{2,3,7},{3,5,7}]

theorem antichain : ∀ a b, rows a ⊆ rows b → a = b := by decide

def tri (a b c : Bool) := Bool.xor (Bool.xor a b) c

theorem tri_spec (a b c : Bool) :
    (tri a b c = a → b = c) ∧ (tri a b c = b → a = c) ∧ (tri a b c = c → a = b) ∧
    (tri a b c = a ∨ tri a b c = b ∨ tri a b c = c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem impossible (C : W) (hk : C.size ≤ 3)
    (good : ∀ i, C.eval (rows i) = false ∧ ∀ v, v ∉ rows i → C.eval (insert v (rows i)) = true) : False := by
  classical
  let F (i : Fin 8) := pick C (rows i)
  let A (i : Fin 8) (j : Fin C.size) := C.gateVal (rows i) j = false
  have hc (i : Fin 8) : Cert C (rows i) (F i) (A i) := cert_of_false (good i).1
  have identify (i j : Fin 8) {B : Fin C.size → Prop} (p : Cert C (rows i) (F j) B) : i = j :=
    antichain i j (separated (hc j) p (good j).2)
  have inj : Function.Injective F := by
    intro i j eq
    exact identify i j (eq ▸ hc i)
  have card := Fintype.card_le_of_injective F inj
  have cardRange : Fintype.card (Fin C.size → Bool) = 2 ^ C.size := by simp
  have upper : 2 ^ C.size ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hk
  have bij : Function.Bijective F := (Fintype.bijective_iff_injective_and_card F).2
    ⟨inj, le_antisymm card (by simpa [cardRange] using upper)⟩
  have active (i : Fin 8) (g : Fin C.size) : A i g := by
    by_contra hg
    let t (j : Fin C.size) := if j = g then !(F i j) else F i j
    obtain ⟨j, eq⟩ := bij.2 t
    have altered : Cert C (rows i) t (A i) := by
      refine ⟨(hc i).1, (hc i).2.1, ?_⟩
      intro k ha
      have ne : k ≠ g := fun e => hg (e ▸ ha)
      simpa [t, ne] using (hc i).2.2 k ha
    have same : i = j := identify i j (eq.symm ▸ altered)
    subst j
    have conflict := congrFun eq g
    change F i g = (if g = g then !(F i g) else F i g) at conflict
    cases e : F i g <;> simp [e] at conflict
  let mix (g : Fin C.size) := tri (F 0 g) (F 2 g) (F 4 g)
  obtain ⟨i, eq⟩ := bij.2 mix
  have hp (g : Fin C.size) : tri (F 0 g) (F 2 g) (F 4 g) = F i g := (congrFun eq g).symm
  have n0 : i ≠ 0 := by
    rintro rfl
    have same : F 2 = F 4 := funext fun g => (tri_spec _ _ _).1 (hp g)
    exact (by decide : (2 : Fin 8) ≠ 4) (inj same)
  have n2 : i ≠ 2 := by
    rintro rfl
    have same : F 0 = F 4 := funext fun g => (tri_spec _ _ _).2.1 (hp g)
    exact (by decide : (0 : Fin 8) ≠ 4) (inj same)
  have n4 : i ≠ 4 := by
    rintro rfl
    have same : F 0 = F 2 := funext fun g => (tri_spec _ _ _).2.2.1 (hp g)
    exact (by decide : (0 : Fin 8) ≠ 2) (inj same)
  have rowIndex : ∀ j : Fin 8, 1 ∈ rows j → j = 0 ∨ j = 2 ∨ j = 4 := by decide
  have absent : 1 ∉ rows i := by
    intro hm
    exact (rowIndex i hm).elim n0 (fun h => h.elim n2 n4)
  have avoid (j : Fin 8) (hm : 1 ∈ rows j) (g : Fin C.size) : 1 ∉ vars C g (F j g) :=
    fun hv => ((hc j).2.2 g (active j g)).1 1 hv hm
  have keep (g : Fin C.size) : 1 ∉ vars C g (F i g) := by
    rw [← hp]
    rcases (tri_spec (F 0 g) (F 2 g) (F 4 g)).2.2.2 with e | e | e
    · rw [e]; exact avoid 0 (by decide) g
    · rw [e]; exact avoid 2 (by decide) g
    · rw [e]; exact avoid 4 (by decide) g
  have extra : Cert C (insert 1 (rows i)) (F i) (A i) := by
    refine ⟨?_, (hc i).2.1, ?_⟩
    · intro x hx; simp only [Finset.mem_insert, not_or]
      exact ⟨fun e => (hc 0).1 1 (e ▸ hx) (by decide),(hc i).1 x hx⟩
    · intro g ha
      refine ⟨?_, ((hc i).2.2 g ha).2⟩
      intro x hx; simp only [Finset.mem_insert, not_or]
      exact ⟨fun e => keep g (e ▸ hx),((hc i).2.2 g ha).1 x hx⟩
  have bad := cert_sound extra
  rw [(good i).2 1 absent] at bad
  contradiction

def adjacent (a b : Fin 8) : Bool :=
  ((a.val == 0) && (b.val == 5)) ||
    ((a.val == 5) && (b.val == 0)) ||
    ((a.val == 0) && (b.val == 7)) ||
    ((a.val == 7) && (b.val == 0)) ||
    ((a.val == 1) && (b.val == 4)) ||
    ((a.val == 4) && (b.val == 1)) ||
    ((a.val == 1) && (b.val == 7)) ||
    ((a.val == 7) && (b.val == 1)) ||
    ((a.val == 2) && (b.val == 5)) ||
    ((a.val == 5) && (b.val == 2)) ||
    ((a.val == 2) && (b.val == 6)) ||
    ((a.val == 6) && (b.val == 2)) ||
    ((a.val == 3) && (b.val == 4)) ||
    ((a.val == 4) && (b.val == 3)) ||
    ((a.val == 3) && (b.val == 6)) ||
    ((a.val == 6) && (b.val == 3)) ||
    ((a.val == 4) && (b.val == 7)) ||
    ((a.val == 7) && (b.val == 4)) ||
    ((a.val == 5) && (b.val == 6)) ||
    ((a.val == 6) && (b.val == 5)) ||
    ((a.val == 6) && (b.val == 7)) ||
    ((a.val == 7) && (b.val == 6))

theorem valid : ∀ i : Fin 8,
    (∀ a ∈ rows i, ∀ b ∈ rows i, ¬ (adjacent a b = true)) ∧
    (∀ u : Fin 8, u ∉ rows i → ∃ a ∈ rows i, adjacent u a = true) := by decide

end PEqualNP.Outside.L_meta_137109_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_137109 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  rintro ⟨C, _, hk, h⟩
  apply PEqualNP.Outside.L_meta_137109_aux.impossible C hk
  intro i
  apply h
  simpa only [PEqualNP.Outside.L_meta_137109_aux.adjacent, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using PEqualNP.Outside.L_meta_137109_aux.valid i
