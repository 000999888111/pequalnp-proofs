import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2171_aux

variable {n : ℕ}

def rep (p : Fin n → Fin 2) (f : Fin n → Fin 3) (u : Fin n) : ℤ :=
  (((f u).val + (if (f u).val % 2 = (p u).val then 0 else 3) : ℕ) : ℤ)

noncomputable def cap (G : SimpleGraph (Fin n)) (p : Fin n → Fin 2) (f : Fin n → Fin 3) (u v : Fin n) : ℤ :=
  let d : ℤ := G.dist u v
  d - (d + rep p f u - rep p f v) % 6

def step (f : Fin n → Fin 3) (u v : Fin n) : ℤ :=
  if ((f u).val+1)%3 = (f v).val then (1 : ℤ) else -1

theorem ipos {c : Prop} {_ : Decidable c} {α : Sort*} {t e : α} (h : c) : ite c t e = t := by simp [h]

theorem rep_mod (p : Fin n → Fin 2) (f : Fin n → Fin 3) (u : Fin n) :
    rep p f u % 2 = (p u).val ∧ rep p f u % 3 = (f u).val ∧ 0 ≤ rep p f u ∧ rep p f u < 6 := by
  unfold rep
  have hf := (f u).isLt; have hp := (p u).isLt
  generalize (f u).val = a at *
  generalize (p u).val = b at *
  interval_cases a <;> interval_cases b <;> simp

theorem step_adj (p : Fin n → Fin 2) (f : Fin n → Fin 3) (u v : Fin n) (hp : p u ≠ p v)
    (hf : f u ≠ f v) :
    (step f u v - (rep p f v - rep p f u)) % 6 = 0 ∧ (step f u v = 1 ∨ step f u v = -1) := by
  unfold step rep
  have h1 : (f u).val ≠ (f v).val := fun h => hf (Fin.ext h)
  have h2 : (p u).val ≠ (p v).val := fun h => hp (Fin.ext h)
  have := (f u).isLt; have := (f v).isLt; have := (p u).isLt; have := (p v).isLt
  generalize (f u).val = a at *
  generalize (f v).val = b at *
  generalize (p u).val = c at *
  generalize (p v).val = d at *
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> simp_all

theorem walk_parity (G : SimpleGraph (Fin n)) (p : Fin n → Fin 2)
    (hp : ∀ u v, G.Adj u v → p u ≠ p v) {u v : Fin n} (W : G.Walk u v) :
    ((W.length : ℤ) + (p u).val + (p v).val) % 2 = 0 := by
  induction W with
  | nil => simp only [SimpleGraph.Walk.length_nil, Nat.cast_zero, zero_add]; omega
  | @cons a b c h W ih =>
    have h' : (p a).val ≠ (p b).val := fun e => hp a b h (Fin.ext e)
    have := (p a).isLt; have := (p b).isLt
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    omega

theorem cap_props (G : SimpleGraph (Fin n)) (hG : G.Connected) (p : Fin n → Fin 2)
    (hp : ∀ u v, G.Adj u v → p u ≠ p v) (f : Fin n → Fin 3) (u v : Fin n) :
    cap G p f u v ≤ G.dist u v ∧ (G.dist u v : ℤ) - cap G p f u v ≤ 4 ∧
      (cap G p f u v - (rep p f v - rep p f u)) % 6 = 0 := by
  obtain ⟨W, hW⟩ := hG.exists_walk_length_eq_dist u v
  have hpar := walk_parity G p hp W
  rw [hW] at hpar
  obtain ⟨r1, -, r3, r4⟩ := rep_mod p f u
  obtain ⟨s1, -, s3, s4⟩ := rep_mod p f v
  have hc : cap G p f u v = (G.dist u v : ℤ) - ((G.dist u v : ℤ) + rep p f u - rep p f v) % 6 := rfl
  rw [hc]
  omega

def stepSum (G : SimpleGraph (Fin n)) (f : Fin n → Fin 3) {u v : Fin n} (W : G.Walk u v) : ℤ :=
  ∑ j ∈ Finset.range W.length, step f (W.getVert j) (W.getVert (j+1))

theorem stepSum_nil (G : SimpleGraph (Fin n)) (f : Fin n → Fin 3) (u : Fin n) :
    stepSum G f (SimpleGraph.Walk.nil : G.Walk u u) = 0 := by
  simp [stepSum]

theorem stepSum_cons (G : SimpleGraph (Fin n)) (f : Fin n → Fin 3) {u v w : Fin n}
    (h : G.Adj u v) (W : G.Walk v w) :
    stepSum G f (SimpleGraph.Walk.cons h W) = step f u v + stepSum G f W := by
  unfold stepSum
  rw [SimpleGraph.Walk.length_cons, Finset.sum_range_succ', add_comm]
  congr 1
  show step f u (W.getVert 0) = step f u v
  rw [SimpleGraph.Walk.getVert_zero]

theorem stepSum_append (G : SimpleGraph (Fin n)) (f : Fin n → Fin 3) {u v w : Fin n}
    (W : G.Walk u v) (W' : G.Walk v w) :
    stepSum G f (W.append W') = stepSum G f W + stepSum G f W' := by
  induction W with
  | nil => simp [stepSum_nil]
  | @cons a b c h W ih =>
    rw [SimpleGraph.Walk.cons_append, stepSum_cons, stepSum_cons, ih, add_assoc]

theorem stepSum_props (G : SimpleGraph (Fin n)) (p : Fin n → Fin 2)
    (hp : ∀ u v, G.Adj u v → p u ≠ p v) (f : Fin n → Fin 3) (hf : ∀ u v, G.Adj u v → f u ≠ f v)
    {u v : Fin n} (W : G.Walk u v) :
    stepSum G f W ≤ W.length ∧ (stepSum G f W - (rep p f v - rep p f u)) % 6 = 0 := by
  induction W with
  | nil => simp [stepSum_nil]
  | @cons a b c h W ih =>
    rw [stepSum_cons, SimpleGraph.Walk.length_cons]
    obtain ⟨h1, h2⟩ := step_adj p f a b (hp a b h) (hf a b h)
    obtain ⟨i1, i2⟩ := ih
    push_cast
    omega

theorem stepSum_le_cap (G : SimpleGraph (Fin n)) (hG : G.Connected) (p : Fin n → Fin 2)
    (hp : ∀ u v, G.Adj u v → p u ≠ p v) (f : Fin n → Fin 3) (hf : ∀ u v, G.Adj u v → f u ≠ f v)
    {u v : Fin n} (W : G.Walk u v) (hW : W.length = G.dist u v) :
    stepSum G f W ≤ cap G p f u v := by
  obtain ⟨h1, h2⟩ := stepSum_props G p hp f hf W
  rw [hW] at h1
  have hc : cap G p f u v = (G.dist u v : ℤ) - ((G.dist u v : ℤ) + rep p f u - rep p f v) % 6 := rfl
  rw [hc]
  omega

def wp (c : Fin n → Fin n → ℤ) : List (Fin n) → ℤ
  | x :: y :: rest => c x y + wp c (y :: rest)
  | _ => 0

def U (c : Fin n → Fin n → ℤ) (b : Fin n → ℤ) : List (Fin n) → ℤ
  | [x] => b x
  | x :: y :: rest => U c b (y :: rest) - c x y
  | [] => 0

theorem wp_append (c : Fin n → Fin n → ℤ) (A B : List (Fin n)) (i : Fin n) :
    wp c (A ++ i :: B) = wp c (A ++ [i]) + wp c (i :: B) := by
  induction A with
  | nil => simp [wp]
  | cons a A ih =>
    cases A with
    | nil => simp [wp]
    | cons a2 A2 =>
      simp only [List.cons_append] at ih ⊢
      simp only [wp]
      rw [ih]; ring

theorem U_append (c : Fin n → Fin n → ℤ) (b : Fin n → ℤ) (A B : List (Fin n)) (i : Fin n) :
    U c b (A ++ i :: B) = U c b (i :: B) - wp c (A ++ [i]) := by
  induction A with
  | nil => simp [wp]
  | cons a A ih =>
    cases A with
    | nil => simp [wp, U]
    | cons a2 A2 =>
      simp only [List.cons_append] at ih ⊢
      simp only [wp, U]
      rw [ih]; ring

theorem U_mod (c : Fin n → Fin n → ℤ) (b : Fin n → ℤ)
    (hc : ∀ x y, (c x y - (b y - b x)) % 6 = 0) (x : Fin n) (rest : List (Fin n)) :
    (U c b (x :: rest) - b x) % 6 = 0 := by
  induction rest generalizing x with
  | nil => simp [U]
  | cons y rest ih =>
    have h1 := ih y
    have h2 := hc x y
    simp only [U]
    omega

theorem wp_eq_sum (c : Fin n → Fin n → ℤ) (L : List (Fin n)) (d : Fin n) :
    wp c L = ∑ k ∈ Finset.range (L.length - 1), c (L.getD k d) (L.getD (k+1) d) := by
  induction L with
  | nil => simp [wp]
  | cons x L ih =>
    cases L with
    | nil => simp [wp]
    | cons y rest =>
      simp only [wp]
      rw [ih]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ', add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero]

def candF (T : Finset (Fin n)) (i : Fin n) : Finset {l : List (Fin n) // l.Nodup} :=
  Finset.univ.filter (fun l => l.1.head? = some i ∧ ∀ x ∈ l.1, x ∈ T)

theorem mem_candF (T : Finset (Fin n)) (i : Fin n) (l : {l : List (Fin n) // l.Nodup}) :
    l ∈ candF T i ↔ l.1.head? = some i ∧ ∀ x ∈ l.1, x ∈ T := by
  unfold candF; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem single_candF (T : Finset (Fin n)) (i : Fin n) (hi : i ∈ T) :
    (⟨[i], List.nodup_singleton i⟩ : {l : List (Fin n) // l.Nodup}) ∈ candF T i := by
  rw [mem_candF]
  exact ⟨rfl, fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; exact hi⟩

theorem candF_ne (T : Finset (Fin n)) (i : Fin n) (hi : i ∈ T) : (candF T i).Nonempty :=
  ⟨_, single_candF T i hi⟩

theorem candF_le (T : Finset (Fin n)) (V : List (Fin n) → ℤ) (i : Fin n) (hi : i ∈ T)
    (L : List (Fin n)) (hL : L.Nodup) (h1 : L.head? = some i) (h2 : ∀ x ∈ L, x ∈ T) :
    V L ≤ (candF T i).sup' (candF_ne T i hi) (fun l => V l.1) :=
  Finset.le_sup' (fun l : {l : List (Fin n) // l.Nodup} => V l.1)
    ((mem_candF T i ⟨L, hL⟩).2 ⟨h1, h2⟩)

theorem candF_att (T : Finset (Fin n)) (V : List (Fin n) → ℤ) (i : Fin n) (hi : i ∈ T) :
    ∃ L : List (Fin n), L.Nodup ∧ L.head? = some i ∧ (∀ x ∈ L, x ∈ T) ∧
      (candF T i).sup' (candF_ne T i hi) (fun l => V l.1) = V L := by
  obtain ⟨⟨L, hL⟩, hmem, heq⟩ := Finset.exists_mem_eq_sup' (candF_ne T i hi)
    (fun l : {l : List (Fin n) // l.Nodup} => V l.1)
  have hmem' := (mem_candF T i _).1 hmem
  exact ⟨L, hL, hmem'.1, hmem'.2, heq⟩

theorem potential (T : Finset (Fin n)) (c : Fin n → Fin n → ℤ) (b : Fin n → ℤ)
    (hc : ∀ x y, (c x y - (b y - b x)) % 6 = 0)
    (NC : ∀ C : List (Fin n), (hC : C ≠ []) → C.Nodup → (∀ x ∈ C, x ∈ T) →
      0 ≤ wp c C + c (C.getLast hC) (C.head hC)) :
    ∃ π : Fin n → ℤ, (∀ i ∈ T, ∀ j ∈ T, π j ≤ π i + c i j) ∧ ∀ i ∈ T, (π i - b i) % 6 = 0 := by
  classical
  have key : ∀ i, ∃ v : ℤ, i ∈ T →
      (∀ L : List (Fin n), L.Nodup → L.head? = some i → (∀ x ∈ L, x ∈ T) → U c b L ≤ v) ∧
      ∃ L : List (Fin n), L.Nodup ∧ L.head? = some i ∧ (∀ x ∈ L, x ∈ T) ∧ v = U c b L := by
    intro i
    by_cases hi : i ∈ T
    · refine ⟨(candF T i).sup' (candF_ne T i hi) (fun l => U c b l.1),
        fun _ => ⟨fun L hL h1 h2 => candF_le T (U c b) i hi L hL h1 h2, ?_⟩⟩
      obtain ⟨L, h1, h2, h3, h4⟩ := candF_att T (U c b) i hi
      exact ⟨L, h1, h2, h3, h4⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose π hπ using key
  refine ⟨π, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨Q, hQ, hQh, hQT, hQv⟩ := (hπ j hj).2
    have hle := (hπ i hi).1
    rw [hQv]
    obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.1 hQh
    by_cases hiQ : i ∈ j :: rest
    · obtain ⟨A, B, hAB⟩ := List.append_of_mem hiQ
      have hU := U_append c b A B i
      rw [← hAB] at hU
      have hsub : (i :: B).Sublist (j :: rest) := by
        rw [hAB]; exact List.sublist_append_right _ _
      have h1 := hle (i :: B) (hQ.sublist hsub) rfl (fun x hx => hQT x (hsub.subset hx))
      have hsub2 : (A ++ [i]).Sublist (j :: rest) := by
        rw [hAB]
        exact (List.Sublist.refl A).append (List.cons_sublist_cons.2 (List.nil_sublist B))
      have hCne : A ++ [i] ≠ [] := by simp
      have hNC := NC (A ++ [i]) hCne (hQ.sublist hsub2) (fun x hx => hQT x (hsub2.subset hx))
      have hlast : (A ++ [i]).getLast hCne = i := List.getLast_append_singleton _
      have hhead : (A ++ [i]).head hCne = j := by
        cases A with
        | nil => simp only [List.nil_append, List.cons.injEq] at hAB ⊢; exact hAB.1.symm
        | cons a A' => simp only [List.cons_append, List.cons.injEq] at hAB ⊢; exact hAB.1.symm
      rw [hlast, hhead] at hNC
      linarith
    · have hnd : (i :: j :: rest).Nodup := List.nodup_cons.2 ⟨hiQ, hQ⟩
      have h1 := hle (i :: j :: rest) hnd rfl (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hi
        · exact hQT x hx)
      simp only [U] at h1
      linarith
  · intro i hi
    obtain ⟨L, -, hLh, -, hLv⟩ := (hπ i hi).2
    obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.1 hLh
    rw [hLv]; exact U_mod c b hc i rest

theorem extend (G : SimpleGraph (Fin n)) (hG : G.Connected) (p : Fin n → Fin 2)
    (hp : ∀ u v, G.Adj u v → p u ≠ p v) (f : Fin n → Fin 3) (T : Finset (Fin n))
    (π : Fin n → ℤ) (h1 : ∀ i ∈ T, ∀ j ∈ T, π j ≤ π i + cap G p f i j)
    (h2 : ∀ i ∈ T, (π i - rep p f i) % 6 = 0) :
    ∃ h : Fin n → Int, (∀ u v, G.Adj u v → |h u - h v| = 1) ∧
      ∀ u ∈ T, h u % 3 = ((f u).val : Int) := by
  classical
  by_cases hT : T.Nonempty
  · let H : Fin n → ℤ := fun v => T.inf' hT (fun i => π i + (G.dist i v : ℤ))
    have hpar : ∀ i ∈ T, ∀ v, (π i + (G.dist i v : ℤ) - (p v).val) % 2 = 0 := by
      intro i hi v
      obtain ⟨W, hW⟩ := hG.exists_walk_length_eq_dist i v
      have e1 := walk_parity G p hp W
      rw [hW] at e1
      have e2 := h2 i hi
      obtain ⟨r1, -, -, -⟩ := rep_mod p f i
      omega
    have hHpar : ∀ v, (H v - (p v).val) % 2 = 0 := by
      intro v
      obtain ⟨i, hi, hHi⟩ := Finset.exists_mem_eq_inf' hT (fun i => π i + (G.dist i v : ℤ))
      show (T.inf' hT (fun i => π i + (G.dist i v : ℤ)) - (p v).val) % 2 = 0
      rw [hHi]; exact hpar i hi v
    have hHle : ∀ u v, G.Adj u v → H v ≤ H u + 1 := by
      intro u v huv
      obtain ⟨i, hi, hHi⟩ := Finset.exists_mem_eq_inf' hT (fun i => π i + (G.dist i u : ℤ))
      have e1 : H v ≤ π i + (G.dist i v : ℤ) := Finset.inf'_le (fun i => π i + (G.dist i v : ℤ)) hi
      have htri : G.dist i v ≤ G.dist i u + G.dist u v := hG.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.2 huv] at htri
      have e2 : (G.dist i v : ℤ) ≤ G.dist i u + 1 := by exact_mod_cast htri
      have e3 : H u = π i + (G.dist i u : ℤ) := hHi
      linarith
    refine ⟨H, ?_, ?_⟩
    · intro u v huv
      have a1 := hHle u v huv
      have a2 := hHle v u huv.symm
      have a3 := hHpar u
      have a4 := hHpar v
      have hpuv : (p u).val ≠ (p v).val := fun e => hp u v huv (Fin.ext e)
      have := (p u).isLt; have := (p v).isLt
      rw [abs_eq (by norm_num)]
      omega
    · intro u hu
      have hHu : H u = π u := by
        apply le_antisymm
        · have e1 := Finset.inf'_le (fun i => π i + (G.dist i u : ℤ)) hu
          simp only [SimpleGraph.dist_self, Nat.cast_zero, add_zero] at e1
          exact e1
        · apply Finset.le_inf'
          intro i hi
          have e1 := h1 i hi u hu
          have e2 := (cap_props G hG p hp f i u).1
          linarith
      rw [hHu]
      have e1 := h2 u hu
      obtain ⟨-, r2, -, -⟩ := rep_mod p f u
      omega
  · refine ⟨fun v => ((p v).val : ℤ), ?_, ?_⟩
    · intro u v huv
      show |((p u).val : ℤ) - (p v).val| = 1
      have hpuv : (p u).val ≠ (p v).val := fun e => hp u v huv (Fin.ext e)
      have := (p u).isLt; have := (p v).isLt
      rw [abs_eq (by norm_num)]
      omega
    · intro u hu; exact absurd ⟨u, hu⟩ hT

def bigW (G : SimpleGraph (Fin n)) (t : ℕ → Fin n) (W : ∀ k, G.Walk (t k) (t (k+1))) :
    ∀ k, G.Walk (t 0) (t k)
  | 0 => SimpleGraph.Walk.nil
  | k+1 => (bigW G t W k).append (W k)

theorem bigW_length (G : SimpleGraph (Fin n)) (t : ℕ → Fin n) (W : ∀ k, G.Walk (t k) (t (k+1)))
    (k : ℕ) : (bigW G t W k).length = ∑ i ∈ Finset.range k, (W i).length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show ((bigW G t W k).append (W k)).length = _
    rw [SimpleGraph.Walk.length_append, ih, Finset.sum_range_succ]

theorem bigW_getVert (G : SimpleGraph (Fin n)) (t : ℕ → Fin n) (W : ∀ k, G.Walk (t k) (t (k+1)))
    (k i : ℕ) (hik : i ≤ k) : (bigW G t W k).getVert (bigW G t W i).length = t i := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst this
    rfl
  | succ k ih =>
    rcases Nat.lt_or_ge i (k+1) with h | h
    · show ((bigW G t W k).append (W k)).getVert _ = t i
      rw [SimpleGraph.Walk.getVert_append']
      have hmono : (bigW G t W i).length ≤ (bigW G t W k).length := by
        rw [bigW_length, bigW_length]
        exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (show i ≤ k by omega))
      rw [ipos hmono]
      exact ih (by omega)
    · have : i = k+1 := by omega
      subst this
      exact SimpleGraph.Walk.getVert_length _

theorem bigW_stepSum (G : SimpleGraph (Fin n)) (f : Fin n → Fin 3) (t : ℕ → Fin n)
    (W : ∀ k, G.Walk (t k) (t (k+1))) (k : ℕ) :
    stepSum G f (bigW G t W k) = ∑ i ∈ Finset.range k, stepSum G f (W i) := by
  induction k with
  | zero => exact stepSum_nil G f (t 0)
  | succ k ih =>
    show stepSum G f ((bigW G t W k).append (W k)) = _
    rw [stepSum_append, ih, Finset.sum_range_succ]

theorem certificate (G : SimpleGraph (Fin n)) (hG : G.Connected) (p : Fin n → Fin 2)
    (hp : ∀ u v, G.Adj u v → p u ≠ p v) (f : Fin n → Fin 3) (hf : ∀ u v, G.Adj u v → f u ≠ f v)
    (T : Finset (Fin n)) (t : ℕ → Fin n) (r : ℕ) (hr : 0 < r) (hrT : r ≤ T.card)
    (ht : ∀ k < r, t k ∈ T) (hinj : ∀ i < r, ∀ j < r, t i = t j → i = j) (hper : t r = t 0)
    (hneg : ∑ k ∈ Finset.range r, cap G p f (t k) (t (k+1)) < 0) :
    ∃ (r m : Nat) (w : Nat → Fin n) (q : Nat → Nat),
      0 < r ∧ r ≤ T.card ∧ m + 6 ≤ 4*r ∧ w m = w 0 ∧
      (∀ j < m, G.Adj (w j) (w (j+1))) ∧ q 0 = 0 ∧ q r = m ∧
      (∀ i < r, w (q i) ∈ T ∧ q i < q (i+1) ∧
        G.dist (w (q i)) (w (q (i+1))) = q (i+1) - q i) ∧
      (∀ i < r, ∀ j < r, w (q i) = w (q j) → i = j) ∧
      (∑ i ∈ Finset.range r, cap G p f (w (q i)) (w (q (i+1)))) ≤ -6 ∧
      (∑ j ∈ Finset.range m, step f (w j) (w (j+1))) ≤ -6 := by
  classical
  have hcap6 : ∀ k, cap G p f (t k) (t (k+1)) = rep p f (t (k+1)) - rep p f (t k) +
      6 * ((cap G p f (t k) (t (k+1)) - (rep p f (t (k+1)) - rep p f (t k))) / 6) := by
    intro k
    have := (cap_props G hG p hp f (t k) (t (k+1))).2.2
    omega
  have htel : ∑ k ∈ Finset.range r, (rep p f (t (k+1)) - rep p f (t k)) = 0 :=
    (Finset.sum_range_sub (fun k => rep p f (t k)) r).trans (by simp only [hper, sub_self])
  have hsum6 : ∑ k ∈ Finset.range r, cap G p f (t k) (t (k+1)) =
      6 * ∑ k ∈ Finset.range r,
        ((cap G p f (t k) (t (k+1)) - (rep p f (t (k+1)) - rep p f (t k))) / 6) := by
    rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_congr rfl (fun k _ => hcap6 k)]
    rw [Finset.sum_add_distrib, htel, zero_add]
  have hneg6 : ∑ k ∈ Finset.range r, cap G p f (t k) (t (k+1)) ≤ -6 := by
    rw [hsum6] at hneg ⊢; omega
  have hr2 : 2 ≤ r := by
    by_contra h
    have hr1 : r = 1 := by omega
    subst hr1
    rw [Finset.sum_range_one] at hneg
    have h01 : t (0 + 1) = t 0 := hper
    rw [h01] at hneg
    have : cap G p f (t 0) (t 0) = 0 := by unfold cap; simp
    linarith
  choose W hW using fun k => hG.exists_walk_length_eq_dist (t k) (t (k+1))
  have hgv := bigW_getVert G t W r
  have hlen : ∀ i, (bigW G t W (i+1)).length =
      (bigW G t W i).length + G.dist (t i) (t (i+1)) := by
    intro i
    show ((bigW G t W i).append (W i)).length = _
    rw [SimpleGraph.Walk.length_append, hW]
  have hne : ∀ i < r, t i ≠ t (i+1) := by
    intro i hi heq
    by_cases h : i + 1 < r
    · exact absurd (hinj i hi (i+1) h heq) (by omega)
    · have e : i + 1 = r := by omega
      rw [e, hper] at heq
      exact absurd (hinj i hi 0 hr heq) (by omega)
  have hdpos : ∀ i < r, 0 < G.dist (t i) (t (i+1)) := by
    intro i hi
    rcases Nat.eq_zero_or_pos (G.dist (t i) (t (i+1))) with h | h
    · exact absurd ((hG.preconnected (t i) (t (i+1))).dist_eq_zero_iff.1 h) (hne i hi)
    · exact h
  refine ⟨r, (bigW G t W r).length, fun j => (bigW G t W r).getVert j,
    fun i => (bigW G t W i).length, hr, hrT, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have hm : ((bigW G t W r).length : ℤ) = ∑ k ∈ Finset.range r, (G.dist (t k) (t (k+1)) : ℤ) := by
      rw [bigW_length]; push_cast
      apply Finset.sum_congr rfl; intro k _; rw [hW]
    have hle : ∑ k ∈ Finset.range r, (G.dist (t k) (t (k+1)) : ℤ) ≤
        ∑ k ∈ Finset.range r, (cap G p f (t k) (t (k+1)) + 4) :=
      Finset.sum_le_sum (fun k _ => by
        have := (cap_props G hG p hp f (t k) (t (k+1))).2.1
        linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    push_cast at hle
    omega
  · show (bigW G t W r).getVert (bigW G t W r).length = (bigW G t W r).getVert 0
    rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero, hper]
  · intro j hj
    exact (bigW G t W r).adj_getVert_succ hj
  · intro i hi
    have e1 := hgv i (by omega)
    have e2 := hgv (i+1) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · show (bigW G t W r).getVert (bigW G t W i).length ∈ T
      rw [e1]; exact ht i hi
    · show (bigW G t W i).length < (bigW G t W (i+1)).length
      rw [hlen i]; have := hdpos i hi; omega
    · show G.dist ((bigW G t W r).getVert (bigW G t W i).length)
          ((bigW G t W r).getVert (bigW G t W (i+1)).length) =
          (bigW G t W (i+1)).length - (bigW G t W i).length
      rw [e1, e2, hlen i]; omega
  · intro i hi j hj h
    have e1 := hgv i (by omega)
    have e2 := hgv j (by omega)
    change (bigW G t W r).getVert (bigW G t W i).length =
      (bigW G t W r).getVert (bigW G t W j).length at h
    rw [e1, e2] at h
    exact hinj i hi j hj h
  · have : ∑ i ∈ Finset.range r, cap G p f ((bigW G t W r).getVert (bigW G t W i).length)
        ((bigW G t W r).getVert (bigW G t W (i+1)).length) =
        ∑ i ∈ Finset.range r, cap G p f (t i) (t (i+1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hgv i (by omega), hgv (i+1) (by omega)]
    exact this.trans_le hneg6
  · change stepSum G f (bigW G t W r) ≤ -6
    rw [bigW_stepSum]
    calc ∑ k ∈ Finset.range r, stepSum G f (W k)
        ≤ ∑ k ∈ Finset.range r, cap G p f (t k) (t (k+1)) :=
          Finset.sum_le_sum (fun k _ => stepSum_le_cap G hG p hp f hf (W k) (hW k))
      _ ≤ -6 := hneg6

theorem main (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.Connected) (p : Fin n → Fin 2)
    (hp : ∀ u v, G.Adj u v → p u ≠ p v) (f : Fin n → Fin 3) (hf : ∀ u v, G.Adj u v → f u ≠ f v)
    (T : Finset (Fin n))
    (hno : ¬∃ h : Fin n → Int, (∀ u v, G.Adj u v → |h u - h v| = 1) ∧
      ∀ u ∈ T, h u % 3 = ((f u).val : Int)) :
    ∃ (r m : Nat) (w : Nat → Fin n) (q : Nat → Nat),
      0 < r ∧ r ≤ T.card ∧ m + 6 ≤ 4*r ∧ w m = w 0 ∧
      (∀ j < m, G.Adj (w j) (w (j+1))) ∧ q 0 = 0 ∧ q r = m ∧
      (∀ i < r, w (q i) ∈ T ∧ q i < q (i+1) ∧
        G.dist (w (q i)) (w (q (i+1))) = q (i+1) - q i) ∧
      (∀ i < r, ∀ j < r, w (q i) = w (q j) → i = j) ∧
      (∑ i ∈ Finset.range r, cap G p f (w (q i)) (w (q (i+1)))) ≤ -6 ∧
      (∑ j ∈ Finset.range m, step f (w j) (w (j+1))) ≤ -6 := by
  classical
  by_cases hneg : ∃ (C : List (Fin n)) (hC : C ≠ []), C.Nodup ∧ (∀ x ∈ C, x ∈ T) ∧
      wp (cap G p f) C + cap G p f (C.getLast hC) (C.head hC) < 0
  · obtain ⟨C, hC, hCn, hCT, hCneg⟩ := hneg
    obtain ⟨r', hr'⟩ : ∃ r', C.length = r' + 1 := by
      cases C with
      | nil => exact absurd rfl hC
      | cons x xs => exact ⟨xs.length, rfl⟩
    let d := C.head hC
    let t : ℕ → Fin n := fun k => C.getD (k % (r'+1)) d
    have hmod : ∀ k < r' + 1, t k = C.getD k d := fun k hk => by
      simp only [t, Nat.mod_eq_of_lt hk]
    apply certificate G hG p hp f hf T t (r'+1) (by omega) ?_ ?_ ?_ ?_ ?_
    · rw [← hr', ← List.toFinset_card_of_nodup hCn]
      exact Finset.card_le_card (fun x hx => hCT x (List.mem_toFinset.1 hx))
    · intro k hk
      rw [hmod k hk]
      apply hCT
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    · intro i hi j hj hij
      rw [hmod i hi, hmod j hj, List.getD_eq_getElem _ _ (by omega),
        List.getD_eq_getElem _ _ (by omega)] at hij
      exact (hCn.getElem_inj_iff).1 hij
    · simp only [t, Nat.mod_self, Nat.zero_mod]
    · rw [Finset.sum_range_succ]
      have h1 : ∑ k ∈ Finset.range r', cap G p f (t k) (t (k+1)) = wp (cap G p f) C := by
        rw [wp_eq_sum (cap G p f) C d, hr', Nat.add_sub_cancel]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [hmod k (by omega), hmod (k+1) (by omega)]
      have h2 : t r' = C.getLast hC := by
        rw [hmod r' (by omega), List.getD_eq_getElem _ _ (by omega), List.getLast_eq_getElem]
        congr 1
        omega
      have h3 : t (r'+1) = C.head hC := by
        simp only [t, Nat.mod_self]
        rw [List.getD_eq_getElem _ _ (by omega), List.head_eq_getElem]
      rw [h1, h2, h3]
      exact hCneg
  · exfalso
    apply hno
    have NC : ∀ C : List (Fin n), (hC : C ≠ []) → C.Nodup → (∀ x ∈ C, x ∈ T) →
        0 ≤ wp (cap G p f) C + cap G p f (C.getLast hC) (C.head hC) := by
      intro C hC h1 h2
      by_contra h
      exact hneg ⟨C, hC, h1, h2, lt_of_not_ge h⟩
    obtain ⟨π, h1, h2⟩ := potential T (cap G p f) (rep p f)
      (fun x y => (cap_props G hG p hp f x y).2.2) NC
    exact extend G hG p hp f T π h1 h2

end PEqualNP.Outside.L_lib_2171_aux

open PEqualNP.Outside.L_lib_2171_aux in
theorem PEqualNP.Outside.L_lib_2171 : (∀ (n : Nat) (G : SimpleGraph (Fin n)), G.Connected →
  ∀ (p : Fin n → Fin 2), (∀ u v, G.Adj u v → p u ≠ p v) →
  ∀ (f : Fin n → Fin 3), (∀ u v, G.Adj u v → f u ≠ f v) →
  ∀ T : Finset (Fin n),
  let rep := fun u => (((f u).val + (if (f u).val % 2 = (p u).val then 0 else 3) : Nat) : Int)
  let cap := fun u v =>
    let d : Int := G.dist u v
    d - (d + rep u - rep v) % 6
  let step := fun u v => if ((f u).val+1)%3 = (f v).val then (1 : Int) else -1
  (¬∃ h : Fin n → Int, (∀ u v, G.Adj u v → |h u - h v| = 1) ∧
    ∀ u ∈ T, h u % 3 = ((f u).val : Int)) →
  ∃ (r m : Nat) (w : Nat → Fin n) (q : Nat → Nat),
    0 < r ∧ r ≤ T.card ∧ m + 6 ≤ 4*r ∧ w m = w 0 ∧
    (∀ j < m, G.Adj (w j) (w (j+1))) ∧ q 0 = 0 ∧ q r = m ∧
    (∀ i < r, w (q i) ∈ T ∧ q i < q (i+1) ∧
      G.dist (w (q i)) (w (q (i+1))) = q (i+1) - q i) ∧
    (∀ i < r, ∀ j < r, w (q i) = w (q j) → i = j) ∧
    (∑ i ∈ Finset.range r, cap (w (q i)) (w (q (i+1)))) ≤ -6 ∧
    (∑ j ∈ Finset.range m, step (w j) (w (j+1))) ≤ -6) := by
  intro n G hG p hp f hf T rep cap step hno
  exact main n G hG p hp f hf T hno
