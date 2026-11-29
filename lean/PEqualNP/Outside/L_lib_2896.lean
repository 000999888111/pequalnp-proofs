import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2896

def idl (K : ℕ) (ord : List (Fin K × Fin K)) (w : Fin K → Fin 3) : Prop :=
  (∀ k, (w k).val ≤ 1) ∧ ∀ e ∈ ord, ((w e.2).val : ℤ) - (w e.1).val ∈ ({0, -1} : Finset ℤ)

instance idlDec (K : ℕ) (ord : List (Fin K × Fin K)) : DecidablePred (idl K ord) :=
  fun w => by unfold idl; infer_instance

def lift {K : ℕ} (e : Fin K × Fin K) : Fin (K+1) × Fin (K+1) := (e.1.castSucc, e.2.castSucc)

theorem card_two : Fintype.card {x : Fin 3 // x.val ≤ 1} = 2 := by decide

theorem iso_card (K : ℕ) (ord : List (Fin K × Fin K)) :
    Fintype.card {w : Fin (K+1) → Fin 3 // idl (K+1) (ord.map lift) w} =
      Fintype.card {w : Fin K → Fin 3 // idl K ord w} * 2 := by
  rw [← card_two, ← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun w => (⟨Fin.init w.1, fun k => w.2.1 _, fun e he => by
          have := w.2.2 (lift e) (List.mem_map_of_mem he)
          simpa [lift, Fin.init] using this⟩, ⟨w.1 (Fin.last K), w.2.1 _⟩)
      invFun := fun p => ⟨Fin.snoc p.1.1 p.2.1, fun k => by
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simpa using p.2.2
          · simpa using p.1.2.1 j, fun e he => by
          obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
          simpa [lift] using p.1.2.2 e0 he0⟩
      left_inv := fun w => by
        apply Subtype.ext
        simp
      right_inv := fun p => by
        ext <;> simp }

def topEdges (K : ℕ) : List (Fin (K+1) × Fin (K+1)) :=
  (List.finRange K).map (fun k => (k.castSucc, Fin.last K))

theorem top_card (K : ℕ) (ord : List (Fin K × Fin K)) :
    Fintype.card {w : Fin (K+1) → Fin 3 // idl (K+1) (ord.map lift ++ topEdges K) w} =
      Fintype.card {w : Fin K → Fin 3 // idl K ord w} + 1 := by
  rw [← Fintype.card_option]
  have hone : ∀ w : Fin (K+1) → Fin 3, idl (K+1) (ord.map lift ++ topEdges K) w →
      w (Fin.last K) = 1 → ∀ k, w k = 1 := by
    intro w hw hl k
    refine Fin.lastCases hl (fun j => ?_) k
    have h1 := hw.2 (j.castSucc, Fin.last K) (List.mem_append_right _
      (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩))
    have h2 := hw.1 j.castSucc
    simp only [hl, Finset.mem_insert, Finset.mem_singleton] at h1
    apply Fin.ext
    simp only [Fin.val_one] at h1 ⊢
    omega
  refine Fintype.card_congr
    { toFun := fun w => if h : w.1 (Fin.last K) = 1 then none else
          some ⟨Fin.init w.1, fun k => w.2.1 _, fun e he => by
            have := w.2.2 (lift e) (List.mem_append_left _ (List.mem_map_of_mem he))
            simpa [lift, Fin.init] using this⟩
      invFun := fun o => match o with
        | none => ⟨fun _ => 1, fun _ => by simp, fun e _ => by simp⟩
        | some w => ⟨Fin.snoc w.1 0, fun k => by
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simp
            · simpa using w.2.1 j, fun e he => by
            rcases List.mem_append.1 he with he | he
            · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
              simpa [lift] using w.2.2 e0 he0
            · obtain ⟨j, _, rfl⟩ := List.mem_map.1 he
              have := w.2.1 j
              simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_zero, Finset.mem_insert,
                Finset.mem_singleton]
              omega⟩
      left_inv := fun w => by
        by_cases h : w.1 (Fin.last K) = 1
        · simp only [h, dite_true]
          apply Subtype.ext
          funext k
          exact (hone w.1 w.2 h k).symm
        · simp only [h, dite_false]
          apply Subtype.ext
          have h0 : w.1 (Fin.last K) = 0 := by
            have := w.2.1 (Fin.last K)
            apply Fin.ext
            have h' : (w.1 (Fin.last K)).val ≠ 1 := fun e => h (Fin.ext e)
            simp only [Fin.val_zero]
            omega
          simp only
          conv_rhs => rw [← Fin.snoc_init_self w.1]
          rw [h0]
      right_inv := fun o => by
        rcases o with _ | w
        · simp
        · simp }

theorem poset : ∀ m, 1 ≤ m → ∃ K, ∃ ord : List (Fin K × Fin K),
    K ≤ 2 * Nat.log2 m ∧ ord.length ≤ K * K ∧
    Fintype.card {w : Fin K → Fin 3 // idl K ord w} = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · refine ⟨0, [], by omega, by simp, ?_⟩
    have : m = 1 := by omega
    subst this
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨fun k => k.elim0, fun k => k.elim0, by simp⟩, fun w => Subtype.ext (funext fun k => k.elim0)⟩
  · obtain ⟨K, ord, hK, hl, hc⟩ := ih (m / 2) (by omega) (by omega)
    have hlog : Nat.log2 m = Nat.log2 (m / 2) + 1 := by
      rw [Nat.log2_def]
      simp [h2]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨K+1, ord.map lift, by omega, ?_, ?_⟩
      · simp only [List.length_map]
        nlinarith
      · rw [iso_card, hc]
        omega
    · refine ⟨K+1+1, (ord.map lift).map lift ++ topEdges (K+1), by omega, ?_, ?_⟩
      · simp only [List.length_append, List.length_map, topEdges, List.length_finRange]
        nlinarith
      · rw [top_card, iso_card, hc]
        omega


def walk (a : Fin 3) : Fin 7 → Fin 3 :=
  ![![0,2,1,0,2,1,0], ![0,1,2,0,2,1,0], ![0,1,2,0,1,2,0]] a

theorem walk_ok : ∀ a : Fin 3, walk a 0 = 0 ∧ walk a 6 = 0 ∧
    (∀ j : Fin 6, walk a j.castSucc ≠ walk a j.succ) ∧
    (∑ j : Fin 6, if ((walk a j.castSucc).val+1) % 3 = (walk a j.succ).val then (1 : Int) else -1)
      = 6*((a.val : Int)-1) := by
  decide

theorem real_iff {α : Type} {p q : ℕ} (u v : Fin q → Fin p) (base : Fin q → Finset ℤ)
    (tag : Fin q → Option α) (r : α → Bool) (h : Fin p → Fin 3) :
    (∃ (f : Fin p → Fin 7 → Fin 3) (mid : Fin q → Fin 3),
      (∀ i, f i 0 = 0 ∧ f i 6 = 0 ∧ (∀ j : Fin 6, f i j.castSucc ≠ f i j.succ) ∧
        (∑ j : Fin 6, if ((f i j.castSucc).val+1) % 3 = (f i j.succ).val then (1 : Int) else -1)
          = 6*(((h i).val : Int)-1)) ∧
      ∀ e, mid e ≠ f (u e) 6 ∧ mid e ≠ f (v e) 6 ∧
        (((h (v e)).val : Int)-(h (u e)).val ∈ base e ∨
          (h (v e)=h (u e) ∧ (tag e).elim false r = true))) ↔
    ∀ e, (((h (v e)).val : Int)-(h (u e)).val ∈ base e ∨
          (h (v e)=h (u e) ∧ (tag e).elim false r = true)) := by
  constructor
  · rintro ⟨f, mid, _, he⟩ e
    exact (he e).2.2
  · intro he
    refine ⟨fun i => walk (h i), fun _ => 1, fun i => walk_ok (h i), fun e => ⟨?_, ?_, he e⟩⟩
    · show (1 : Fin 3) ≠ walk (h (u e)) 6
      rw [(walk_ok _).2.1]
      decide
    · show (1 : Fin 3) ≠ walk (h (v e)) 6
      rw [(walk_ok _).2.1]
      decide


theorem real_iffC {α : Type} {p q : ℕ} (u v : Fin q → Fin p) (base : Fin q → Finset ℤ)
    (tag : Fin q → Option α) (r : α → Bool) (h : Fin p → Fin 3) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∃ (f : Fin p → Fin 7 → Fin 3) (mid : Fin q → Fin 3),
      (∀ i, f i 0 = 0 ∧ f i 6 = 0 ∧ (∀ j : Fin 6, f i j.castSucc ≠ f i j.succ) ∧
        (∑ j : Fin 6, if ((f i j.castSucc).val+1) % 3 = (f i j.succ).val then (1 : Int) else -1)
          = 6*(((h i).val : Int)-1)) ∧
      ∀ e, mid e ≠ f (u e) 6 ∧ mid e ≠ f (v e) 6 ∧
        (((h (v e)).val : Int)-(h (u e)).val ∈ base e ∨
          (h (v e)=h (u e) ∧ (tag e).elim false r = true))) ↔
    ∀ e, (((h (v e)).val : Int)-(h (u e)).val ∈ base e ∨
          (h (v e)=h (u e) ∧ (tag e).elim false r = true)) := by
  constructor
  · rintro ⟨f, mid, _, he⟩ e
    exact (he e).2.2
  · intro he
    refine ⟨fun i => walk (h i), fun _ => 1, fun i => by convert walk_ok (h i), fun e => ⟨?_, ?_, he e⟩⟩
    · show (1 : Fin 3) ≠ walk (h (u e)) 6
      rw [(walk_ok _).2.1]
      decide
    · show (1 : Fin 3) ≠ walk (h (v e)) 6
      rw [(walk_ok _).2.1]
      decide


abbrev Pr (t : ℕ) := {p : Fin t × Fin t // p.1 < p.2}
abbrev Cl (t : ℕ) := Pr t × (Fin 3 × Fin 3)
abbrev Nm (t : ℕ) := (Fin t × Fin 3) ⊕ Cl t
abbrev Vx (t K : ℕ) := Fin 3 ⊕ (Fin t × Fin 7) ⊕ (Cl t × Option (Fin K))
abbrev Eg (t K L : ℕ) :=
  Fin 2 ⊕ (Fin t × Fin 13) ⊕ (Fin t × Fin 3) ⊕ (Cl t × Fin 4) ⊕ (Cl t × Fin K × Fin 3) ⊕ (Cl t × Fin L)

def D (a b : Fin 3) : ℤ := (a.val : ℤ) - b.val

def sv : Fin 3 → Fin 7 := ![4, 2, 5]
def nv : Fin 3 → Fin 7 := ![3, 1, 6]
def spS : Fin 13 → Option (Fin 7) :=
  ![some 0, none, some 1, none, some 0, some 2, none, some 3, none, some 0, some 1, some 5, none]
def spD : Fin 13 → Fin 7 := ![1, 1, 2, 2, 3, 3, 3, 4, 4, 5, 5, 6, 6]
def spB : Fin 13 → Finset ℤ :=
  ![{-1, 1}, {0, 1}, {-1, 1}, {0, 1}, {0, -1}, {0, 1}, {0, 1}, {-1, 1}, {0, 1}, {0, -1}, {0, -1},
    {-1, 1}, {0, 1}]
def tbl : Fin 3 → Fin 7 → Fin 3 :=
  ![![0, 1, 0, 0, 1, 0, 1], ![1, 0, 1, 1, 0, 0, 1], ![2, 1, 0, 1, 0, 1, 0]]

theorem tbl_zero : ∀ x : Fin 3, tbl x 0 = x := by decide
theorem tbl_sv : ∀ x a : Fin 3, tbl x (sv a) = if a = x then 1 else 0 := by decide
theorem tbl_nv : ∀ x a : Fin 3, tbl x (nv a) = if a = x then 0 else 1 := by decide
theorem spoke_tbl : ∀ x : Fin 3, ∀ k : Fin 13, D (tbl x (spD k)) ((spS k).elim 0 (tbl x)) ∈ spB k := by
  decide
theorem spoke_loc7 : ∀ y0 y1 y2 y3 y4 y5 y6 : Fin 3,
    (∀ k : Fin 13, D (![y0, y1, y2, y3, y4, y5, y6] (spD k))
      ((spS k).elim 0 ![y0, y1, y2, y3, y4, y5, y6]) ∈ spB k) →
    ∀ j : Fin 7, ![y0, y1, y2, y3, y4, y5, y6] j = tbl y0 j := by
  decide
theorem spoke_loc (y : Fin 7 → Fin 3) (hy : ∀ k : Fin 13, D (y (spD k)) ((spS k).elim 0 y) ∈ spB k) :
    ∀ j, y j = tbl (y 0) j := by
  have e : y = ![y 0, y 1, y 2, y 3, y 4, y 5, y 6] := by
    funext j
    fin_cases j <;> rfl
  rw [e] at hy ⊢
  exact spoke_loc7 _ _ _ _ _ _ _ hy

def sp {t K : ℕ} (i : Fin t) (k : Fin 7) : Vx t K := .inr (.inl (i, k))
def cst {t K : ℕ} (k : Fin 3) : Vx t K := .inl k
def cu {t K : ℕ} (z : Cl t) : Vx t K := .inr (.inr (z, none))
def cw {t K : ℕ} (z : Cl t) (k : Fin K) : Vx t K := .inr (.inr (z, some k))

def esrc {t K : ℕ} (ord : List (Fin K × Fin K)) : Eg t K ord.length → Vx t K
  | .inl k => cst (![0, 1] k)
  | .inr (.inl (i, k)) => (spS k).elim (cst 0) (sp i)
  | .inr (.inr (.inl _)) => cst 1
  | .inr (.inr (.inr (.inl (z, k)))) => ![sp z.1.1.1 (sv z.2.1), sp z.1.1.2 (nv z.2.2), cst 1, cu z] k
  | .inr (.inr (.inr (.inr (.inl (z, _, j))))) => ![cu z, sp z.1.1.1 (nv z.2.1), sp z.1.1.2 (sv z.2.2)] j
  | .inr (.inr (.inr (.inr (.inr (z, l))))) => cw z (ord.get l).1

def edst {t K : ℕ} (ord : List (Fin K × Fin K)) : Eg t K ord.length → Vx t K
  | .inl k => cst (![1, 2] k)
  | .inr (.inl (i, k)) => sp i (spD k)
  | .inr (.inr (.inl (i, a))) => sp i (sv a)
  | .inr (.inr (.inr (.inl (z, k)))) => ![cu z, cu z, cu z, sp z.1.1.2 (sv z.2.2)] k
  | .inr (.inr (.inr (.inr (.inl (z, k, _))))) => cw z k
  | .inr (.inr (.inr (.inr (.inr (z, l))))) => cw z (ord.get l).2

def ebase {t K L : ℕ} : Eg t K L → Finset ℤ
  | .inl _ => {1}
  | .inr (.inl (_, k)) => spB k
  | .inr (.inr (.inl _)) => {-1, 1}
  | .inr (.inr (.inr (.inl (_, k)))) => ![{0, 1}, {0, 1}, {0, -1}, {-1, 1}] k
  | .inr (.inr (.inr (.inr (.inl _)))) => {0, -1}
  | .inr (.inr (.inr (.inr (.inr _)))) => {0, -1}

def etag {t K L : ℕ} : Eg t K L → Option (Nm t)
  | .inr (.inr (.inl ia)) => some (.inl ia)
  | .inr (.inr (.inr (.inl (z, k)))) => if k = 3 then some (.inr z) else none
  | _ => none

def canon {t K L : ℕ} : Nm t → Eg t K L
  | .inl ia => .inr (.inr (.inl ia))
  | .inr z => .inr (.inr (.inr (.inl (z, 3))))

theorem tag_iff {t K L : ℕ} (e : Eg t K L) (j : Nm t) : etag e = some j ↔ e = canon j := by
  rcases e with k | ⟨i, k⟩ | ia | ⟨z, k⟩ | ⟨z, k, l⟩ | ⟨z, l⟩ <;> rcases j with ib | w <;>
    simp [etag, canon]
  all_goals (fin_cases k <;> simp [eq_comm])

theorem base_small {t K L : ℕ} (e : Eg t K L) : ∀ w ∈ ebase e, w.natAbs ≤ 1 := by
  rcases e with k | ⟨i, k⟩ | ia | ⟨z, k⟩ | ⟨z, k, l⟩ | ⟨z, l⟩ <;> simp only [ebase]
  · intro w hw
    simp at hw
    omega
  · fin_cases k <;> simp [spB] <;> omega
  · intro w hw
    simp at hw
    omega
  · fin_cases k <;> simp <;> omega
  · intro w hw
    simp at hw
    omega
  · intro w hw
    simp at hw
    omega

def cnd {t K : ℕ} (ord : List (Fin K × Fin K)) (r : Nm t → Bool) (h : Vx t K → Fin 3)
    (e : Eg t K ord.length) : Prop :=
  D (h (edst ord e)) (h (esrc ord e)) ∈ ebase e ∨
    (h (edst ord e) = h (esrc ord e) ∧ (etag e).elim false r = true)

instance cndDec {t K : ℕ} (ord : List (Fin K × Fin K)) (r : Nm t → Bool) (h : Vx t K → Fin 3)
    (e : Eg t K ord.length) : Decidable (cnd ord r h e) := by unfold cnd; infer_instance

theorem untag {t K : ℕ} {ord : List (Fin K × Fin K)} {r : Nm t → Bool} {h : Vx t K → Fin 3}
    {e : Eg t K ord.length} (H : cnd ord r h e) (ht : etag e = none) :
    D (h (edst ord e)) (h (esrc ord e)) ∈ ebase e := by
  rcases H with H | ⟨_, H⟩
  · exact H
  · rw [ht] at H
    exact absurd H (by simp)

theorem cst_forced {t K : ℕ} {ord : List (Fin K × Fin K)} {r : Nm t → Bool} {h : Vx t K → Fin 3}
    (H : ∀ e, cnd ord r h e) : h (cst 0) = 0 ∧ h (cst 1) = 1 ∧ h (cst 2) = 2 := by
  have e0 : D (h (cst 1)) (h (cst 0)) ∈ ({1} : Finset ℤ) := untag (H (.inl 0)) rfl
  have e1 : D (h (cst 2)) (h (cst 1)) ∈ ({1} : Finset ℤ) := untag (H (.inl 1)) rfl
  simp only [D, Finset.mem_singleton] at e0 e1
  have b0 := (h (cst 0)).isLt
  have b1 := (h (cst 1)).isLt
  have b2 := (h (cst 2)).isLt
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> simp <;> omega

theorem spoke_forced {t K : ℕ} {ord : List (Fin K × Fin K)} {r : Nm t → Bool} {h : Vx t K → Fin 3}
    (H : ∀ e, cnd ord r h e) (i : Fin t) : ∀ j, h (sp i j) = tbl (h (sp i 0)) j := by
  have c0 := (cst_forced H).1
  refine spoke_loc (fun j => h (sp i j)) (fun k => ?_)
  have := untag (H (.inr (.inl (i, k)))) rfl
  simp only [esrc, edst, ebase] at this
  cases hk : spS k with
  | none =>
    rw [hk] at this
    simpa [c0] using this
  | some j =>
    rw [hk] at this
    simpa using this

def loc (K : ℕ) (ord : List (Fin K × Fin K)) (A NA B NB : Fin 3) (rz : Bool)
    (x : Fin 3 × (Fin K → Fin 3)) : Prop :=
  D x.1 A ∈ ({0, 1} : Finset ℤ) ∧ D x.1 NB ∈ ({0, 1} : Finset ℤ) ∧ D x.1 1 ∈ ({0, -1} : Finset ℤ) ∧
    (D B x.1 ∈ ({-1, 1} : Finset ℤ) ∨ (B = x.1 ∧ rz = true)) ∧
    (∀ k, D (x.2 k) x.1 ∈ ({0, -1} : Finset ℤ) ∧ D (x.2 k) NA ∈ ({0, -1} : Finset ℤ) ∧
      D (x.2 k) B ∈ ({0, -1} : Finset ℤ)) ∧
    ∀ e ∈ ord, D (x.2 e.2) (x.2 e.1) ∈ ({0, -1} : Finset ℤ)

instance locDec (K : ℕ) (ord : List (Fin K × Fin K)) (A NA B NB : Fin 3) (rz : Bool) :
    DecidablePred (loc K ord A NA B NB rz) := fun x => by unfold loc; infer_instance

theorem loc_zero (K : ℕ) (ord : List (Fin K × Fin K)) (A NA B NB : Fin 3) (rz : Bool)
    (x : Fin 3 × (Fin K → Fin 3)) (hx : loc K ord A NA B NB rz x)
    (h0 : x.1 = 0 ∨ NA = 0 ∨ B = 0) : ∀ k, x.2 k = 0 := by
  intro k
  obtain ⟨_, _, _, _, hk, _⟩ := hx
  obtain ⟨a1, a2, a3⟩ := hk k
  simp only [D, Finset.mem_insert, Finset.mem_singleton] at a1 a2 a3
  apply Fin.ext
  rcases h0 with h0 | h0 | h0 <;> have hv := congrArg Fin.val h0 <;> simp only [Fin.val_zero] at hv ⊢ <;> omega

theorem card_L11 (K : ℕ) (ord : List (Fin K × Fin K)) (rz : Bool) :
    Fintype.card {x // loc K ord 1 0 1 0 rz x} = if rz then 1 else 0 := by
  have hu : ∀ x, loc K ord 1 0 1 0 rz x → x.1 = 1 ∧ rz = true := by
    intro x hx
    obtain ⟨a1, _, a3, a4, _, _⟩ := hx
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at a1 a3 a4
    have b := x.1.isLt
    have h1 : x.1 = 1 := Fin.ext (by simp at a1 a3 ⊢; omega)
    refine ⟨h1, ?_⟩
    rw [h1] at a4
    simp at a4
    exact a4
  cases rz with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun x => by simpa using (hu x.1 x.2).2⟩
  | true =>
    simp only [if_true]
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨(1, fun _ => 0), ?_⟩, fun x => ?_⟩
    · refine ⟨by simp [D], by simp [D], by simp [D], Or.inr ⟨rfl, rfl⟩, fun k => ⟨by simp [D], by simp [D], by simp [D]⟩,
        fun e _ => by simp [D]⟩
    · apply Subtype.ext
      have h1 := (hu x.1 x.2).1
      have h2 := loc_zero K ord 1 0 1 0 true x.1 x.2 (Or.inr (Or.inl rfl))
      ext
      · exact congrArg Fin.val h1
      · simp [h2]

theorem card_B0 (K : ℕ) (ord : List (Fin K × Fin K)) (A NA : Fin 3) (rz : Bool)
    (hA : (A = 1 ∧ NA = 0) ∨ (A = 0 ∧ NA = 1)) :
    Fintype.card {x // loc K ord A NA 0 1 rz x} = 1 := by
  rw [Fintype.card_eq_one_iff]
  have hu : ∀ x, loc K ord A NA 0 1 rz x → x.1 = 1 := by
    intro x hx
    obtain ⟨_, a2, a3, _, _, _⟩ := hx
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at a2 a3
    exact Fin.ext (by simp at a2 a3 ⊢; omega)
  refine ⟨⟨(1, fun _ => 0), ?_⟩, fun x => ?_⟩
  · rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp [D], by simp [D], by simp [D], Or.inl (by simp [D]), fun k => ⟨by simp [D], by simp [D], by simp [D]⟩,
        fun e _ => by simp [D]⟩
    · exact ⟨by simp [D], by simp [D], by simp [D], Or.inl (by simp [D]), fun k => ⟨by simp [D], by simp [D], by simp [D]⟩,
        fun e _ => by simp [D]⟩
  · apply Subtype.ext
    have h1 := hu x.1 x.2
    have h2 := loc_zero K ord A NA 0 1 rz x.1 x.2 (Or.inr (Or.inr rfl))
    ext
    · exact congrArg Fin.val h1
    · simp [h2]

theorem card_L01 (K : ℕ) (ord : List (Fin K × Fin K)) (rz : Bool) :
    Fintype.card {x // loc K ord 0 1 1 0 rz x} =
      if rz then Fintype.card {w : Fin K → Fin 3 // idl K ord w} + 1 else 1 := by
  have hle : ∀ x, loc K ord 0 1 1 0 rz x → x.1 = 0 ∨ (x.1 = 1 ∧ rz = true) := by
    intro x hx
    obtain ⟨_, _, a3, a4, _, _⟩ := hx
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at a3 a4
    have b := x.1.isLt
    rcases a4 with a4 | ⟨a4, a5⟩
    · left
      apply Fin.ext
      simp at a3 a4 ⊢
      omega
    · right
      exact ⟨a4.symm, a5⟩
  have w0 : loc K ord 0 1 1 0 rz (0, fun _ => 0) :=
    ⟨by simp [D], by simp [D], by simp [D], Or.inl (by simp [D]),
      fun k => ⟨by simp [D], by simp [D], by simp [D]⟩, fun e _ => by simp [D]⟩
  have z0 : ∀ x, loc K ord 0 1 1 0 rz x → x.1 = 0 → x = (0, fun _ => 0) := by
    intro x hx h0
    have h2 := loc_zero K ord 0 1 1 0 rz x hx (Or.inl h0)
    ext
    · exact congrArg Fin.val h0
    · simp [h2]
  cases rz with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨_, w0⟩, fun x => Subtype.ext ?_⟩
    rcases hle x.1 x.2 with h | ⟨_, h⟩
    · exact z0 x.1 x.2 h
    · exact absurd h (by simp)
  | true =>
    simp only [if_true]
    rw [← Fintype.card_option]
    refine Fintype.card_congr
      { toFun := fun x => if h : x.1.1 = 0 then none else
            some ⟨x.1.2, fun k => by
              have h1 : x.1.1 = 1 := by
                rcases hle x.1 x.2 with h' | ⟨h', _⟩
                · exact absurd h' h
                · exact h'
              have := (x.2.2.2.2.2.1 k).1
              rw [h1] at this
              simp only [D, Finset.mem_insert, Finset.mem_singleton] at this
              simp at this
              omega, fun e he => x.2.2.2.2.2.2 e he⟩
        invFun := fun o => match o with
          | none => ⟨_, w0⟩
          | some w => ⟨(1, w.1), by
              refine ⟨by simp [D], by simp [D], by simp [D], Or.inr ⟨rfl, rfl⟩, fun k => ?_,
                fun e he => w.2.2 e he⟩
              have := w.2.1 k
              simp only [D, Finset.mem_insert, Finset.mem_singleton]
              simp
              omega⟩
        left_inv := fun x => by
          by_cases h : x.1.1 = 0
          · simp only [h, dite_true]
            exact Subtype.ext (z0 x.1 x.2 h).symm
          · simp only [h, dite_false]
            apply Subtype.ext
            have h1 : x.1.1 = 1 := by
              rcases hle x.1 x.2 with h' | ⟨h', _⟩
              · exact absurd h' h
              · exact h'
            ext
            · simp [h1]
            · rfl
        right_inv := fun o => by
          rcases o with _ | w
          · simp
          · simp }

def bld {t K : ℕ} (c : Fin t → Fin 3) (g : Cl t → Fin 3 × (Fin K → Fin 3)) : Vx t K → Fin 3
  | .inl k => k
  | .inr (.inl (i, j)) => tbl (c i) j
  | .inr (.inr (z, none)) => (g z).1
  | .inr (.inr (z, some k)) => (g z).2 k

def PL {t : ℕ} (K : ℕ) (ord : List (Fin K × Fin K)) (r : Nm t → Bool) (c : Fin t → Fin 3) (z : Cl t)
    (x : Fin 3 × (Fin K → Fin 3)) : Prop :=
  loc K ord (tbl (c z.1.1.1) (sv z.2.1)) (tbl (c z.1.1.1) (nv z.2.1)) (tbl (c z.1.1.2) (sv z.2.2))
    (tbl (c z.1.1.2) (nv z.2.2)) (r (.inr z)) x

instance PLDec {t : ℕ} (K : ℕ) (ord : List (Fin K × Fin K)) (r : Nm t → Bool) (c : Fin t → Fin 3)
    (z : Cl t) : DecidablePred (PL K ord r c z) := fun x => by unfold PL; infer_instance

open Classical in
theorem equiv_card {t K : ℕ} (ord : List (Fin K × Fin K)) (r : Nm t → Bool) (c : Fin t → Fin 3)
    (hU : ∀ i, r (.inl (i, c i)) = true) :
    Fintype.card {h : Vx t K → Fin 3 // (∀ e, cnd ord r h e) ∧ ∀ i, h (sp i 0) = c i} =
      Fintype.card {g : Cl t → Fin 3 × (Fin K → Fin 3) // ∀ z, PL K ord r c z (g z)} := by
  have forced : ∀ h : Vx t K → Fin 3, (∀ e, cnd ord r h e) → (∀ i, h (sp i 0) = c i) →
      (∀ k, h (cst k) = k) ∧ ∀ i j, h (sp i j) = tbl (c i) j := by
    intro h H hp
    refine ⟨fun k => ?_, fun i j => by rw [spoke_forced H i j, hp i]⟩
    obtain ⟨a, b, d⟩ := cst_forced H
    fin_cases k
    exacts [a, b, d]
  refine Fintype.card_congr
    { toFun := fun h => ⟨fun z => (h.1 (cu z), fun k => h.1 (cw z k)), fun z => by
        obtain ⟨fc, fs⟩ := forced h.1 h.2.1 h.2.2
        have H := h.2.1
        refine ⟨?_, ?_, ?_, ?_, fun k => ⟨?_, ?_, ?_⟩, fun e he => ?_⟩
        · have h0 : D (h.1 (cu z)) (h.1 (sp z.1.1.1 (sv z.2.1))) ∈ ({0, 1} : Finset ℤ) :=
            untag (H (.inr (.inr (.inr (.inl (z, 0)))))) rfl
          rw [fs] at h0
          exact h0
        · have h0 : D (h.1 (cu z)) (h.1 (sp z.1.1.2 (nv z.2.2))) ∈ ({0, 1} : Finset ℤ) :=
            untag (H (.inr (.inr (.inr (.inl (z, 1)))))) rfl
          rw [fs] at h0
          exact h0
        · have h0 : D (h.1 (cu z)) (h.1 (cst 1)) ∈ ({0, -1} : Finset ℤ) :=
            untag (H (.inr (.inr (.inr (.inl (z, 2)))))) rfl
          rw [fc] at h0
          exact h0
        · have h3 : D (h.1 (sp z.1.1.2 (sv z.2.2))) (h.1 (cu z)) ∈ ({-1, 1} : Finset ℤ) ∨
              (h.1 (sp z.1.1.2 (sv z.2.2)) = h.1 (cu z) ∧ r (.inr z) = true) :=
            H (.inr (.inr (.inr (.inl (z, 3)))))
          rw [fs] at h3
          exact h3
        · exact untag (H (.inr (.inr (.inr (.inr (.inl (z, k, 0))))))) rfl
        · have h0 : D (h.1 (cw z k)) (h.1 (sp z.1.1.1 (nv z.2.1))) ∈ ({0, -1} : Finset ℤ) :=
            untag (H (.inr (.inr (.inr (.inr (.inl (z, k, 1))))))) rfl
          rw [fs] at h0
          exact h0
        · have h0 : D (h.1 (cw z k)) (h.1 (sp z.1.1.2 (sv z.2.2))) ∈ ({0, -1} : Finset ℤ) :=
            untag (H (.inr (.inr (.inr (.inr (.inl (z, k, 2))))))) rfl
          rw [fs] at h0
          exact h0
        · obtain ⟨l, rfl⟩ := List.mem_iff_get.1 he
          exact untag (H (.inr (.inr (.inr (.inr (.inr (z, l))))))) rfl⟩
      invFun := fun g => ⟨bld c g.1, fun e => by
          rcases e with k | ⟨i, k⟩ | ⟨i, a⟩ | ⟨z, k⟩ | ⟨z, k, j⟩ | ⟨z, l⟩
          · fin_cases k
            · left
              show D (1 : Fin 3) 0 ∈ ({1} : Finset ℤ)
              decide
            · left
              show D (2 : Fin 3) 1 ∈ ({1} : Finset ℤ)
              decide
          · left
            have := spoke_tbl (c i) k
            show D (tbl (c i) (spD k)) (bld c g.1 ((spS k).elim (cst 0) (sp i))) ∈ spB k
            rcases hk : spS k with _ | j <;> rw [hk] at this <;> exact this
          · show D (tbl (c i) (sv a)) 1 ∈ ({-1, 1} : Finset ℤ) ∨
              (tbl (c i) (sv a) = 1 ∧ r (.inl (i, a)) = true)
            rw [tbl_sv]
            split_ifs with ha
            · right
              refine ⟨rfl, ?_⟩
              rw [ha]
              exact hU i
            · left
              decide
          · obtain ⟨l0, l1, l2, l3, _, _⟩ := g.2 z
            fin_cases k
            · exact Or.inl l0
            · exact Or.inl l1
            · exact Or.inl l2
            · exact l3
          · obtain ⟨_, _, _, _, l4, _⟩ := g.2 z
            fin_cases j
            · exact Or.inl (l4 k).1
            · exact Or.inl (l4 k).2.1
            · exact Or.inl (l4 k).2.2
          · obtain ⟨_, _, _, _, _, l5⟩ := g.2 z
            exact Or.inl (l5 _ (by simp)), fun i => tbl_zero (c i)⟩
      left_inv := fun h => by
        obtain ⟨fc, fs⟩ := forced h.1 h.2.1 h.2.2
        apply Subtype.ext
        funext v
        rcases v with k | ⟨i, j⟩ | ⟨z, _ | k⟩
        · exact (fc k).symm
        · exact (fs i j).symm
        · rfl
        · rfl
      right_inv := fun g => rfl }


theorem card_loc_eq (K : ℕ) (ord : List (Fin K × Fin K)) {A NA B NB A' NA' B' NB' : Fin 3} (rz : Bool)
    (h1 : A = A') (h2 : NA = NA') (h3 : B = B') (h4 : NB = NB') :
    Fintype.card {x // loc K ord A NA B NB rz x} = Fintype.card {x // loc K ord A' NA' B' NB' rz x} := by
  subst h1 h2 h3 h4
  rfl

theorem tbl_le : ∀ x j : Fin 3, ∀ k : Fin 7, k ≠ 0 → (tbl x k).val ≤ 1 := by decide

open Classical in
theorem count {t K : ℕ} (ord : List (Fin K × Fin K)) (r : Nm t → Bool) (c : Fin t → Fin 3) :
    Fintype.card {h : Vx t K → Fin 3 // (∀ e, cnd ord r h e) ∧ ∀ i, h (sp i 0) = c i} =
      if ((∀ i, r (.inl (i, c i)) = true) ∧
        ∀ ij : Pr t, r (.inr (ij, (c ij.val.1, c ij.val.2))) = true) then
        (Fintype.card {w : Fin K → Fin 3 // idl K ord w} + 1) ^
          (Finset.univ.filter (fun z : Cl t => r (.inr z) = true ∧
            c z.1.val.1 ≠ z.2.1 ∧ c z.1.val.2 = z.2.2)).card else 0 := by
  by_cases hU : ∀ i, r (.inl (i, c i)) = true
  · rw [equiv_card ord r c hU, Fintype.card_congr (Equiv.subtypePiEquivPi), Fintype.card_pi]
    have hloc : ∀ z : Cl t, Fintype.card {x // PL K ord r c z x} =
        if c z.1.1.1 = z.2.1 ∧ c z.1.1.2 = z.2.2 then (if r (.inr z) then 1 else 0) else
          if c z.1.1.2 = z.2.2 then
            (if r (.inr z) then Fintype.card {w : Fin K → Fin 3 // idl K ord w} + 1 else 1) else 1 := by
      intro z
      refine (Fintype.card_congr (Equiv.refl _)).trans ?_
      show Fintype.card {x // loc K ord (tbl (c z.1.1.1) (sv z.2.1)) (tbl (c z.1.1.1) (nv z.2.1))
        (tbl (c z.1.1.2) (sv z.2.2)) (tbl (c z.1.1.2) (nv z.2.2)) (r (.inr z)) x} = _
      by_cases ha : z.2.1 = c z.1.1.1 <;> by_cases hb : z.2.2 = c z.1.1.2
      · rw [if_pos ⟨ha.symm, hb.symm⟩]
        refine (card_loc_eq K ord (A' := 1) (NA' := 0) (B' := 1) (NB' := 0) _ (by rw [tbl_sv, if_pos ha])
          (by rw [tbl_nv, if_pos ha]) (by rw [tbl_sv, if_pos hb]) (by rw [tbl_nv, if_pos hb])).trans ?_
        exact card_L11 K ord _
      · have hb' : c z.1.1.2 ≠ z.2.2 := fun e => hb e.symm
        rw [if_neg (fun e => hb' e.2), if_neg hb']
        refine (card_loc_eq K ord (A' := 1) (NA' := 0) (B' := 0) (NB' := 1) _ (by rw [tbl_sv, if_pos ha])
          (by rw [tbl_nv, if_pos ha]) (by rw [tbl_sv, if_neg hb]) (by rw [tbl_nv, if_neg hb])).trans ?_
        exact card_B0 K ord _ _ _ (Or.inl ⟨rfl, rfl⟩)
      · have ha' : c z.1.1.1 ≠ z.2.1 := fun e => ha e.symm
        rw [if_neg (fun e => ha' e.1), if_pos hb.symm]
        refine (card_loc_eq K ord (A' := 0) (NA' := 1) (B' := 1) (NB' := 0) _ (by rw [tbl_sv, if_neg ha])
          (by rw [tbl_nv, if_neg ha]) (by rw [tbl_sv, if_pos hb]) (by rw [tbl_nv, if_pos hb])).trans ?_
        exact card_L01 K ord _
      · have hb' : c z.1.1.2 ≠ z.2.2 := fun e => hb e.symm
        rw [if_neg (fun e => hb' e.2), if_neg hb']
        refine (card_loc_eq K ord (A' := 0) (NA' := 1) (B' := 0) (NB' := 1) _ (by rw [tbl_sv, if_neg ha])
          (by rw [tbl_nv, if_neg ha]) (by rw [tbl_sv, if_neg hb]) (by rw [tbl_nv, if_neg hb])).trans ?_
        exact card_B0 K ord _ _ _ (Or.inr ⟨rfl, rfl⟩)
    rw [Finset.prod_congr rfl (fun z _ => (Fintype.card_congr (Equiv.refl _)).trans (hloc z))]
    by_cases hP : ∀ ij : Pr t, r (.inr (ij, (c ij.val.1, c ij.val.2))) = true
    · rw [if_pos ⟨hU, hP⟩]
      rw [Finset.prod_congr rfl (g := fun z : Cl t => if (r (.inr z) = true ∧
          c z.1.val.1 ≠ z.2.1 ∧ c z.1.val.2 = z.2.2) then
          Fintype.card {w : Fin K → Fin 3 // idl K ord w} + 1 else 1)]
      · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      · intro z _
        by_cases ha : c z.1.1.1 = z.2.1 <;> by_cases hb : c z.1.1.2 = z.2.2
        · have hr : r (.inr z) = true := by
            have := hP z.1
            rw [ha, hb] at this
            exact this
          simp [ha, hb, hr]
        · simp [ha, hb]
        · by_cases hr : r (.inr z) = true <;> simp [ha, hb, hr]
        · simp [ha, hb]
    · rw [if_neg (fun h => hP h.2)]
      push_neg at hP
      obtain ⟨ij, hij⟩ := hP
      apply Finset.prod_eq_zero (i := (ij, (c ij.val.1, c ij.val.2))) (Finset.mem_univ _)
      simp [hij]
  · rw [if_neg (fun h => hU h.1), Fintype.card_eq_zero_iff]
    refine ⟨fun h => hU fun i => ?_⟩
    obtain ⟨H, hp⟩ := h.2
    have fs : h.1 (sp i (sv (c i))) = 1 := by
      rw [spoke_forced H i, hp i, tbl_sv, if_pos rfl]
    have f1 := (cst_forced H).2.1
    have := H (.inr (.inr (.inl (i, c i))))
    change D (h.1 (sp i (sv (c i)))) (h.1 (cst 1)) ∈ ({-1, 1} : Finset ℤ) ∨
      (h.1 (sp i (sv (c i))) = h.1 (cst 1) ∧ r (.inl (i, c i)) = true) at this
    rw [fs, f1] at this
    rcases this with h1 | ⟨_, h2⟩
    · exact absurd h1 (by decide)
    · exact h2

theorem lev_lemma {t K : ℕ} {ord : List (Fin K × Fin K)} {r : Nm t → Bool} {h : Vx t K → Fin 3}
    (H : ∀ e, cnd ord r h e) (v : Vx t K) (hv : ∀ j, v ≠ sp j 0) :
    (v = cst 2 ∧ h v = 2) ∨ (v ≠ cst 2 ∧ (h v).val ≤ 1) := by
  obtain ⟨c0, c1, c2⟩ := cst_forced H
  rcases v with k | ⟨i, j⟩ | ⟨z, _ | k⟩
  · fin_cases k
    · right
      refine ⟨by simp [cst], ?_⟩
      show (h (cst 0)).val ≤ 1
      rw [c0]
      decide
    · right
      refine ⟨by simp [cst], ?_⟩
      show (h (cst 1)).val ≤ 1
      rw [c1]
      decide
    · left
      exact ⟨rfl, c2⟩
  · right
    have hj : j ≠ 0 := fun e => hv i (by rw [e]; rfl)
    refine ⟨by simp [cst], ?_⟩
    have := spoke_forced H i j
    show (h (sp i j)).val ≤ 1
    rw [this]
    exact tbl_le _ 0 j hj
  · right
    refine ⟨by simp [cst], ?_⟩
    have h0 : D (h (cu z)) (h (cst 1)) ∈ ({0, -1} : Finset ℤ) :=
      untag (H (.inr (.inr (.inr (.inl (z, 2)))))) rfl
    rw [c1] at h0
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at h0
    show (h (cu z)).val ≤ 1
    simp at h0
    omega
  · right
    refine ⟨by simp [cst], ?_⟩
    have h0 : D (h (cu z)) (h (cst 1)) ∈ ({0, -1} : Finset ℤ) :=
      untag (H (.inr (.inr (.inr (.inl (z, 2)))))) rfl
    have h1 : D (h (cw z k)) (h (cu z)) ∈ ({0, -1} : Finset ℤ) :=
      untag (H (.inr (.inr (.inr (.inr (.inl (z, k, 0))))))) rfl
    rw [c1] at h0
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at h0 h1
    show (h (cw z k)).val ≤ 1
    simp at h0
    omega

end PEqualNP.Outside.L_lib_2896

theorem PEqualNP.Outside.L_lib_2896 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ t m : Nat, 2 ≤ m →
  let T := Fin t
  let Pair := {p : T × T // p.1 < p.2}
  let Cell := Pair × (Fin 3 × Fin 3)
  let Name := (T × Fin 3) ⊕ Cell
  let cap := 256*(t+1)^2*(Nat.log2 m + 1)^2
  ∃ p q : Nat, p ≤ cap ∧ q ≤ cap ∧
    ∃ (port : T → Fin p) (u v : Fin q → Fin p) (base : Fin q → Finset Int)
        (tag : Fin q → Option Name) (levels : Fin p → Fin 2 → Fin 3),
      Function.Injective port ∧ (∀ j : Name, ∃! e, tag e = some j) ∧
      (∀ e w, w ∈ base e → w.natAbs ≤ 1) ∧
      (∀ e j, tag e = some j → ∀ w, w ∈ base e ↔ w.natAbs = 1) ∧
      let real := fun (r : Name → Bool) (h : Fin p → Fin 3) =>
        ∃ (f : Fin p → Fin 7 → Fin 3) (mid : Fin q → Fin 3),
          (∀ i, f i 0 = 0 ∧ f i 6 = 0 ∧ (∀ j : Fin 6, f i j.castSucc ≠ f i j.succ) ∧
            (∑ j : Fin 6, if ((f i j.castSucc).val+1) % 3 = (f i j.succ).val then (1 : Int) else -1)
              = 6*(((h i).val : Int)-1)) ∧
          ∀ e, mid e ≠ f (u e) 6 ∧ mid e ≠ f (v e) 6 ∧
            (((h (v e)).val : Int)-(h (u e)).val ∈ base e ∨
              (h (v e)=h (u e) ∧ (tag e).elim false r = true))
      (∀ h, real (fun _ => true) h → ∀ i, (∀ j, port j ≠ i) → ∃ b, h i = levels i b) ∧
      ∀ (r : Name → Bool) (c : T → Fin 3),
        let ok := (∀ i, r (.inl (i,c i)) = true) ∧
          ∀ ij : Pair, r (.inr (ij,(c ij.val.1,c ij.val.2))) = true
        let E := (Finset.univ.filter (fun z : Cell => r (.inr z) = true ∧
          c z.1.val.1 ≠ z.2.1 ∧ c z.1.val.2 = z.2.2)).card
        (Finset.univ.filter (fun h : Fin p → Fin 3 => real r h ∧ ∀ i, h (port i) = c i)).card
          = if ok then (m+1)^E else 0 := by
  intro t m hm
  dsimp only
  classical
  obtain ⟨K, ord, hK, hl, hc⟩ := L_lib_2896.poset m (by omega)
  have hP : Fintype.card (L_lib_2896.Pr t) ≤ t * t :=
    (Fintype.card_subtype_le _).trans (by simp)
  have a1 : Fintype.card (L_lib_2896.Pr t) * (K + 1) ≤ t * t * (2 * Nat.log2 m + 1) :=
    Nat.mul_le_mul hP (by omega)
  have a2 : Fintype.card (L_lib_2896.Pr t) * K ≤ t * t * (2 * Nat.log2 m) :=
    Nat.mul_le_mul hP hK
  have a3 : Fintype.card (L_lib_2896.Pr t) * ord.length ≤ t * t * ((2 * Nat.log2 m) * (2 * Nat.log2 m)) :=
    Nat.mul_le_mul hP (hl.trans (Nat.mul_le_mul hK hK))
  refine ⟨Fintype.card (L_lib_2896.Vx t K), Fintype.card (L_lib_2896.Eg t K ord.length), ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    nlinarith [Nat.zero_le (t * t * Nat.log2 m), Nat.zero_le (t * Nat.log2 m),
      Nat.zero_le (t * t * Nat.log2 m * Nat.log2 m), Nat.zero_le (t * Nat.log2 m * Nat.log2 m),
      Nat.zero_le (Nat.log2 m * Nat.log2 m), Nat.zero_le (t * t)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    nlinarith [Nat.zero_le (t * t * Nat.log2 m), Nat.zero_le (t * Nat.log2 m),
      Nat.zero_le (t * t * Nat.log2 m * Nat.log2 m), Nat.zero_le (t * Nat.log2 m * Nat.log2 m),
      Nat.zero_le (Nat.log2 m * Nat.log2 m), Nat.zero_le (t * t)]
  set eV := Fintype.equivFin (L_lib_2896.Vx t K)
  set eE := Fintype.equivFin (L_lib_2896.Eg t K ord.length)
  refine ⟨fun i => eV (L_lib_2896.sp i 0), fun e => eV (L_lib_2896.esrc ord (eE.symm e)),
    fun e => eV (L_lib_2896.edst ord (eE.symm e)), fun e => L_lib_2896.ebase (eE.symm e),
    fun e => L_lib_2896.etag (eE.symm e),
    fun x b => if eV.symm x = L_lib_2896.cst 2 then 2 else ![0, 1] b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have := eV.injective hij
    simpa [L_lib_2896.sp] using this
  · intro j
    refine ⟨eE (L_lib_2896.canon j), by simp [L_lib_2896.tag_iff], fun y hy => ?_⟩
    have hy' := (L_lib_2896.tag_iff _ _).1 hy
    rw [← hy']
    simp
  · intro e w hw
    exact L_lib_2896.base_small _ w hw
  · intro e j hj w
    have := (L_lib_2896.tag_iff _ _).1 hj
    simp only [this]
    rcases j with ia | z <;> simp [L_lib_2896.canon, L_lib_2896.ebase] <;> omega
  · intro h hreal i hi
    rw [L_lib_2896.real_iffC] at hreal
    have H : ∀ e', L_lib_2896.cnd ord (fun _ => true) (fun v => h (eV v)) e' := fun e' => by
      have := hreal (eE e')
      simp only [Equiv.symm_apply_apply] at this
      exact this
    have hv := L_lib_2896.lev_lemma H (eV.symm i) (fun j hj => hi j (by
      show eV (L_lib_2896.sp j 0) = i
      rw [← hj, Equiv.apply_symm_apply]))
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨0, ?_⟩
      simp only [h1, if_true]
      simpa using h2
    · refine ⟨if (h i).val = 0 then 0 else 1, ?_⟩
      simp only [h1, if_false]
      have h2' : (h i).val ≤ 1 := by simpa using h2
      split_ifs with h3
      · exact Fin.ext (by simp [h3])
      · exact Fin.ext (by simp; omega)
  · intro r c
    rw [← hc, ← Fintype.card_coe]
    refine (Fintype.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr eV.symm (Equiv.refl (Fin 3)))
      (fun h => ?_))).trans ((L_lib_2896.count ord r c).trans ?_)
    · rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
      simp only [Finset.mem_univ, true_and]
      rw [L_lib_2896.real_iffC]
      simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, Function.comp_apply, id]
      constructor
      · rintro ⟨H, hp⟩
        refine ⟨fun e' => ?_, hp⟩
        have := H (eE e')
        simp only [Equiv.symm_apply_apply] at this
        exact this
      · rintro ⟨H, hp⟩
        exact ⟨fun e => H _, hp⟩
    · congr
      all_goals first
        | exact Subsingleton.elim _ _
        | (funext a; exact Subsingleton.elim _ _)
