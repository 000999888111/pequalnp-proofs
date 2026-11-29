import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_59050

private abbrev Word4 := Fin 4 → ZMod 2
private abbrev Word5 := Fin 5 → ZMod 2

private def quad4 (v : Word4) : ZMod 2 :=
  v 0 + v 3 + v 0 * v 3 + v 1 * v 2

private def adj4 (u v : Word4) : Bool :=
  decide (quad4 (u + v) ≠ 0)

private def toWord5 (v : Word4) : Word5 :=
  fun i =>
    match i with
    | ⟨0, _⟩ => v 2
    | ⟨1, _⟩ => v 1
    | ⟨2, _⟩ => v 1 + v 2 + v 3
    | ⟨3, _⟩ => v 0 + v 1 + v 2
    | ⟨4, _⟩ => v 0 + v 1 + v 2 + v 3

private def wt4 (v : Word4) : ℕ :=
  (Finset.univ.filter (fun i : Fin 5 => toWord5 v i ≠ 0)).card

private theorem adj4_irrefl (x : Word4) : adj4 x x = false := by
  revert x
  decide

private theorem adj4_symm (x y : Word4) : adj4 x y = adj4 y x := by
  simp only [adj4, add_comm]

private theorem word4_add_self (x : Word4) : x + x = 0 := by
  revert x
  decide

private theorem adj4_add_right (x y c : Word4) : adj4 (x + c) (y + c) = adj4 x y := by
  simp only [adj4]
  have h : (x + c) + (y + c) = x + y := by
    calc
      (x + c) + (y + c) = (x + y) + (c + c) := by abel
      _ = (x + y) + 0 := by rw [word4_add_self]
      _ = x + y := add_zero _
  rw [h]

private theorem wt4_cases (x : Word4) : x = 0 ∨ wt4 x = 2 ∨ wt4 x = 4 := by
  revert x
  decide

private theorem wt4_eq_two_iff (x : Word4) : wt4 x = 2 ↔ adj4 0 x = true := by
  revert x
  decide

private theorem zero_not_adj_wt4 (x : Word4) (hx : wt4 x = 4) : adj4 0 x = false := by
  revert x hx
  decide

private def witnessBit (x y : Word4) : Fin 5 :=
  if toWord5 x 0 = 0 ∧ toWord5 y 0 = 0 then 0
  else if toWord5 x 1 = 0 ∧ toWord5 y 1 = 0 then 1
  else if toWord5 x 2 = 0 ∧ toWord5 y 2 = 0 then 2
  else if toWord5 x 3 = 0 ∧ toWord5 y 3 = 0 then 3
  else 4

private theorem case1_bip :
    ∀ x : Word4, wt4 x = 2 →
    ∀ y : Word4, wt4 y = 2 → adj4 x y = true →
    ∀ b1 : Word4, wt4 b1 = 2 → adj4 x b1 = true → adj4 y b1 = true →
    ∀ b2 : Word4, wt4 b2 = 2 → adj4 x b2 = true → adj4 y b2 = true →
      adj4 b1 b2 = true →
      toWord5 b1 (witnessBit x y) ≠ toWord5 b2 (witnessBit x y) := by
  decide

private theorem case2_subset :
    ∀ x y a : Word4,
      wt4 x = 4 → wt4 y = 4 → x ≠ y →
      (∀ b : Word4, wt4 b = 2 → adj4 x b = true → adj4 y b = true → adj4 a b = true) →
      a = 0 ∨ a = x ∨ a = y := by
  decide

private theorem case2_card :
    ∀ x y : Word4,
      wt4 x = 4 → wt4 y = 4 → x ≠ y →
      (Finset.univ.filter (fun b : Word4 => wt4 b = 2 ∧ adj4 x b = true ∧ adj4 y b = true)).card = 3 := by
  decide

private def isBip (S : Finset Word4) : Prop :=
  ∃ c : Word4 → Bool, ∀ x ∈ S, ∀ y ∈ S, adj4 x y = true → c x ≠ c y

private theorem isBip_of_subset {S T : Finset Word4} (hST : S ⊆ T) (hT : isBip T) : isBip S := by
  rcases hT with ⟨c, hc⟩
  exact ⟨c, fun x hx y hy hxy => hc x (hST hx) y (hST hy) hxy⟩

private theorem isBip_of_card_le_two {S : Finset Word4} (hS : S.card ≤ 2) : isBip S := by
  by_cases hne : S.Nonempty
  · rcases hne with ⟨a, ha⟩
    refine ⟨fun x => decide (x = a), fun x hx y hy hxy heq => ?_⟩
    have hneq : x ≠ y := by
      intro h
      subst h
      rw [adj4_irrefl] at hxy
      cases hxy
    by_cases hxa : x = a
    · subst hxa
      simp only [decide_true] at heq
      have hya : y = x := of_decide_eq_true heq.symm
      exact hneq hya.symm
    · have hya : y ≠ a := by
        intro h
        subst h
        simp only [decide_eq_false hxa, decide_true] at heq
        cases heq
      have hsub : ({a, x, y} : Finset Word4) ⊆ S := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hcard3 : ({a, x, y} : Finset Word4).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hneq]
        · simp [Ne.symm hxa, Ne.symm hya]
      have hle := Finset.card_le_card hsub
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨fun _ => false, fun _ hx => (Finset.notMem_empty _ hx).elim⟩

private theorem isBip_image_add (S : Finset Word4) (c : Word4) :
    isBip (S.image (fun x => x + c)) ↔ isBip S := by
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨fun x => col (x + c), fun x hx y hy hxy => ?_⟩
    apply hcol (x + c) (Finset.mem_image_of_mem _ hx) (y + c) (Finset.mem_image_of_mem _ hy)
    rw [adj4_add_right]
    exact hxy
  · rintro ⟨col, hcol⟩
    refine ⟨fun x => col (x + c), fun x hx y hy hxy => ?_⟩
    rcases Finset.mem_image.1 hx with ⟨x0, hx0, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨y0, hy0, rfl⟩
    dsimp only
    have h1 : x0 + c + c = x0 := by
      rw [add_assoc, word4_add_self, add_zero]
    have h2 : y0 + c + c = y0 := by
      rw [add_assoc, word4_add_self, add_zero]
    rw [h1, h2]
    apply hcol x0 hx0 y0 hy0
    rw [← adj4_add_right x0 y0 c]
    exact hxy

private theorem no_nonbip_join_zero (A B : Finset Word4) (h0 : (0 : Word4) ∈ A)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, adj4 a b = true) :
    isBip A ∨ isBip B := by
  have hBwt : ∀ b ∈ B, wt4 b = 2 := fun b hb => (wt4_eq_two_iff b).2 (hAB 0 h0 b hb)
  by_cases hc0 : ∀ x ∈ A, ∀ y ∈ A, adj4 x y = true → decide (wt4 x = 2) ≠ decide (wt4 y = 2)
  · exact Or.inl ⟨fun x => decide (wt4 x = 2), hc0⟩
  · push Not at hc0
    rcases hc0 with ⟨x, hxA, y, hyA, hxy, hsame⟩
    have hneq : x ≠ y := by
      intro h
      subst h
      rw [adj4_irrefl] at hxy
      cases hxy
    by_cases hx2 : wt4 x = 2
    · have hy2 : wt4 y = 2 := by
        have h1 : decide (wt4 y = 2) = true := by
          rw [← hsame]
          exact decide_eq_true hx2
        exact of_decide_eq_true h1
      refine Or.inr ⟨fun b => decide (toWord5 b (witnessBit x y) = 1), fun b1 hb1 b2 hb2 hb12 heq => ?_⟩
      dsimp only at heq
      have hne := case1_bip x hx2 y hy2 hxy
        b1 (hBwt b1 hb1) (hAB x hxA b1 hb1) (hAB y hyA b1 hb1)
        b2 (hBwt b2 hb2) (hAB x hxA b2 hb2) (hAB y hyA b2 hb2) hb12
      have haux : ∀ u1 u2 : ZMod 2, u1 ≠ u2 → decide (u1 = 1) ≠ decide (u2 = 1) := by decide
      exact haux (toWord5 b1 (witnessBit x y)) (toWord5 b2 (witnessBit x y)) hne heq
    · have hy2 : wt4 y ≠ 2 := by
        intro hy2
        have h1 : decide (wt4 x = 2) = true := by
          rw [hsame]
          exact decide_eq_true hy2
        exact hx2 (of_decide_eq_true h1)
      have hx4 : wt4 x = 4 := by
        rcases wt4_cases x with rfl | h2 | h4
        · rcases wt4_cases y with rfl | hy2' | hy4
          · exact (hneq rfl).elim
          · exact (hy2 hy2').elim
          · rw [zero_not_adj_wt4 y hy4] at hxy
            cases hxy
        · exact (hx2 h2).elim
        · exact h4
      have hy4 : wt4 y = 4 := by
        rcases wt4_cases y with rfl | h2 | h4
        · rw [adj4_symm, zero_not_adj_wt4 x hx4] at hxy
          cases hxy
        · exact (hy2 h2).elim
        · exact h4
      let Nxy : Finset Word4 :=
        Finset.univ.filter (fun b : Word4 => wt4 b = 2 ∧ adj4 x b = true ∧ adj4 y b = true)
      have hBsub : B ⊆ Nxy := by
        intro b hb
        simp only [Nxy, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hBwt b hb, hAB x hxA b hb, hAB y hyA b hb⟩
      by_cases hBall : Nxy ⊆ B
      · have hAsub : A ⊆ ({0, x, y} : Finset Word4) := by
          intro a ha
          have hall : ∀ b : Word4, wt4 b = 2 → adj4 x b = true → adj4 y b = true →
              adj4 a b = true := by
            intro b hb2 hxb hyb
            apply hAB a ha b
            apply hBall
            simp only [Nxy, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hb2, hxb, hyb⟩
          rcases case2_subset x y a hx4 hy4 hneq hall with rfl | rfl | rfl <;> simp
        refine Or.inl (isBip_of_subset hAsub ⟨fun a => decide (a = x), ?_⟩)
        intro u hu v hv huv heq
        dsimp only at heq
        have hu' : u = 0 ∨ u = x ∨ u = y := by simpa using hu
        have hv' : v = 0 ∨ v = x ∨ v = y := by simpa using hv
        rcases hu' with hu0 | hux | huy <;> rcases hv' with hv0 | hvx | hvy
        · rw [hu0, hv0, adj4_irrefl] at huv; cases huv
        · rw [hu0, hvx, zero_not_adj_wt4 x hx4] at huv; cases huv
        · rw [hu0, hvy, zero_not_adj_wt4 y hy4] at huv; cases huv
        · rw [hux, hv0, adj4_symm, zero_not_adj_wt4 x hx4] at huv; cases huv
        · rw [hux, hvx, adj4_irrefl] at huv; cases huv
        · rw [hux, hvy] at heq
          simp only [decide_true, decide_eq_false (Ne.symm hneq)] at heq
          cases heq
        · rw [huy, hv0, adj4_symm, zero_not_adj_wt4 y hy4] at huv; cases huv
        · rw [huy, hvx] at heq
          simp only [decide_true, decide_eq_false (Ne.symm hneq)] at heq
          cases heq
        · rw [huy, hvy, adj4_irrefl] at huv; cases huv
      · have hss : B ⊂ Nxy := Finset.ssubset_iff_subset_ne.2 ⟨hBsub, fun h => hBall (h ▸ Finset.Subset.rfl)⟩
        have hlt : B.card < Nxy.card := Finset.card_lt_card hss
        have hcard3 : Nxy.card = 3 := case2_card x y hx4 hy4 hneq
        exact Or.inr (isBip_of_card_le_two (by omega))

private theorem no_nonbip_join (A B : Finset Word4)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, adj4 a b = true) :
    isBip A ∨ isBip B := by
  by_cases hne : A.Nonempty
  · rcases hne with ⟨a0, ha0⟩
    have h0 : (0 : Word4) ∈ A.image (fun x => x + a0) := by
      refine Finset.mem_image.2 ⟨a0, ha0, word4_add_self a0⟩
    have hAB' : ∀ a ∈ A.image (fun x => x + a0), ∀ b ∈ B.image (fun x => x + a0),
        adj4 a b = true := by
      intro a ha b hb
      rcases Finset.mem_image.1 ha with ⟨a1, ha1, rfl⟩
      rcases Finset.mem_image.1 hb with ⟨b1, hb1, rfl⟩
      rw [adj4_add_right]
      exact hAB a1 ha1 b1 hb1
    rcases no_nonbip_join_zero _ _ h0 hAB' with hA | hB
    · exact Or.inl ((isBip_image_add A a0).1 hA)
    · exact Or.inr ((isBip_image_add B a0).1 hB)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact Or.inl ⟨fun _ => false, fun _ hx => (Finset.notMem_empty _ hx).elim⟩

private theorem fin_mod_add_one {p : ℕ} [NeZero p] (t : ℕ) :
    (⟨t % p, Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p) + 1 =
      ⟨(t + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩ := by
  apply Fin.ext
  change (t % p + 1 % p) % p = (t + 1) % p
  rw [← Nat.add_mod]

private theorem not_isBip_odd_cycle {p : ℕ} [NeZero p] (hp : p % 2 = 1)
    (f : Fin p → Word4) (hf : ∀ i : Fin p, adj4 (f i) (f (i + 1)) = true) :
    ¬ isBip (Finset.univ.image f) := by
  rintro ⟨c, hc⟩
  have hp0 : 0 < p := NeZero.pos p
  have hstep : ∀ t : ℕ,
      c (f ⟨t % p, Nat.mod_lt _ hp0⟩) = xor (c (f ⟨0, hp0⟩)) (decide (t % 2 = 1)) := by
    intro t
    induction t with
    | zero =>
      simp
    | succ t ih =>
      have hadj : adj4 (f ⟨t % p, Nat.mod_lt _ hp0⟩) (f ⟨(t + 1) % p, Nat.mod_lt _ hp0⟩) = true := by
        rw [← fin_mod_add_one t]
        exact hf ⟨t % p, Nat.mod_lt _ hp0⟩
      have hne : c (f ⟨t % p, Nat.mod_lt _ hp0⟩) ≠ c (f ⟨(t + 1) % p, Nat.mod_lt _ hp0⟩) :=
        hc _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
           _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hadj
      rw [ih] at hne
      have hpar : decide ((t + 1) % 2 = 1) = !(decide (t % 2 = 1)) := by
        have hmod : t % 2 = 0 ∨ t % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · have h2 : (t + 1) % 2 = 1 := by omega
          simp [h0, h2]
        · have h2 : (t + 1) % 2 = 0 := by omega
          simp [h1, h2]
      rw [hpar]
      generalize c (f ⟨0, hp0⟩) = b0 at hne ⊢
      generalize decide (t % 2 = 1) = b1 at hne ⊢
      generalize c (f ⟨(t + 1) % p, Nat.mod_lt _ hp0⟩) = b2 at hne ⊢
      cases b0 <;> cases b1 <;> cases b2 <;> simp_all
  have hfinal := hstep p
  simp only [Nat.mod_self, hp, decide_true] at hfinal
  generalize c (f ⟨0, hp0⟩) = b0 at hfinal
  cases b0 <;> simp at hfinal

private def mkMat (a b c d : ZMod 2) : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2) :=
  fun i j =>
    match i.2, j.2 with
    | ⟨0, _⟩, ⟨0, _⟩ => a
    | ⟨0, _⟩, ⟨1, _⟩ => b
    | ⟨1, _⟩, ⟨0, _⟩ => c
    | ⟨1, _⟩, ⟨1, _⟩ => d

private theorem mkMat_eq (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    H = mkMat (H (0, 0) (0, 0)) (H (0, 0) (0, 1)) (H (0, 1) (0, 0)) (H (0, 1) (0, 1)) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i1
  fin_cases j1
  fin_cases i2 <;> fin_cases j2 <;> rfl

private theorem minorSum_mkMat_iff (a b c d : ZMod 2) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
        Matrix.det (Matrix.submatrix (mkMat a b c d) (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
    quad4 ![a, b, c, d] ≠ 0 := by
  revert a b c d
  decide

private theorem minorSum_one_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
        Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
    quad4 ![H (0, 0) (0, 0), H (0, 0) (0, 1), H (0, 1) (0, 0), H (0, 1) (0, 1)] ≠ 0 := by
  conv_lhs => rw [mkMat_eq H]
  exact minorSum_mkMat_iff _ _ _ _

private def k5 : Fin 5 → Word4 :=
  ![ ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![1, 1, 0, 1], ![1, 0, 1, 1] ]

private theorem k5_zero : k5 0 = 0 := by
  decide

private theorem k5_adj (i j : Fin 5) (hij : i ≠ j) : quad4 (k5 i + k5 j) ≠ 0 := by
  revert i j hij
  decide

private abbrev EdgeIdx (p q : ℕ) := (Fin p × Fin q) ⊕ (Fin p ⊕ Fin q)

private def endpoints {p q : ℕ} [NeZero p] [NeZero q] :
    EdgeIdx p q → (Fin p ⊕ Fin q) × (Fin p ⊕ Fin q)
  | Sum.inl (i, j) => (Sum.inl i, Sum.inr j)
  | Sum.inr (Sum.inl i) => (Sum.inl i, Sum.inl (i + 1))
  | Sum.inr (Sum.inr j) => (Sum.inr j, Sum.inr (j + 1))

private theorem fin_ne_add_one {p : ℕ} [NeZero p] (hp : 3 ≤ p) (i : Fin p) :
    i ≠ i + 1 := by
  intro h
  have h1 : (1 : Fin p) = 0 := by
    have := congrArg (fun x => x - i) h
    simpa using this.symm
  have h2 : (1 : Fin p).val = (0 : Fin p).val := congrArg Fin.val h1
  have h3 : 1 % p = 0 := h2
  have h4 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  omega

private theorem fin_no_two_cycle {p : ℕ} [NeZero p] (hp : 3 ≤ p) (i j : Fin p) :
    i = j + 1 → i + 1 = j → False := by
  intro h1 h2
  have h3 : (j + 1) + 1 = j := by rw [← h1, h2]
  have h4 : (1 + 1 : Fin p) = 0 := by
    have h5 : j + (1 + 1 : Fin p) = j + 0 := by
      rw [← add_assoc, h3, add_zero]
    exact add_left_cancel h5
  have h5 : (1 + 1 : Fin p).val = (0 : Fin p).val := congrArg Fin.val h4
  have h6 : (1 % p + 1 % p) % p = 0 := h5
  have h7 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h7] at h6
  have h8 : (1 + 1) % p = 2 := Nat.mod_eq_of_lt (by omega)
  omega

private theorem endpoints_ne {p q : ℕ} [NeZero p] [NeZero q] (hp : 3 ≤ p) (hq : 3 ≤ q)
    (e : EdgeIdx p q) :
    (endpoints e).1 ≠ (endpoints e).2 := by
  rcases e with ⟨i, j⟩ | i | j
  · simp [endpoints]
  · simp only [endpoints]
    intro h
    exact fin_ne_add_one hp i (Sum.inl.inj h)
  · simp only [endpoints]
    intro h
    exact fin_ne_add_one hq j (Sum.inr.inj h)

private theorem endpoints_unordered_inj {p q : ℕ} [NeZero p] [NeZero q] (hp : 3 ≤ p) (hq : 3 ≤ q)
    (e1 e2 : EdgeIdx p q)
    (h : ((endpoints e1).1 = (endpoints e2).1 ∧ (endpoints e1).2 = (endpoints e2).2) ∨
         ((endpoints e1).1 = (endpoints e2).2 ∧ (endpoints e1).2 = (endpoints e2).1)) :
    e1 = e2 := by
  rcases e1 with ⟨i1, j1⟩ | i1 | j1 <;> rcases e2 with ⟨i2, j2⟩ | i2 | j2
  · simp only [endpoints] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · rw [Sum.inl.inj h1, Sum.inr.inj h2]
    · cases h1
  · simp only [endpoints] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
  · simp only [endpoints] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · simp only [endpoints] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · cases h2
    · cases h1
  · simp only [endpoints] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · rw [Sum.inl.inj h1]
    · exact (fin_no_two_cycle hp i1 i2 (Sum.inl.inj h1) (Sum.inl.inj h2)).elim
  · simp only [endpoints] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · simp only [endpoints] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · cases h1
    · cases h2
  · simp only [endpoints] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · simp only [endpoints] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · rw [Sum.inr.inj h1]
    · exact (fin_no_two_cycle hq j1 j2 (Sum.inr.inj h1) (Sum.inr.inj h2)).elim

private def pathColor {r : ℕ} [NeZero r] (i0 : Fin r) (c0 c1 : Fin 5) (i : Fin r) : Fin 5 :=
  if ((i - (i0 + 1) : Fin r).val) % 2 = 0 then c0 else c1

private theorem pathColor_adj {r : ℕ} [NeZero r] (hr : 3 ≤ r) (i0 : Fin r) (c0 c1 : Fin 5)
    (hc : c0 ≠ c1) (i : Fin r) (hi : i ≠ i0) :
    pathColor i0 c0 c1 i ≠ pathColor i0 c0 c1 (i + 1) := by
  let d : Fin r := i - (i0 + 1)
  have hd_lt : d.val < r - 1 := by
    have hd_ne : d.val ≠ r - 1 := by
      intro hval
      apply hi
      have h1 : d = ⟨r - 1, by omega⟩ := Fin.ext hval
      have h2 : d + 1 = 0 := by
        apply Fin.ext
        rw [h1]
        change ((r - 1) + 1 % r) % r = 0
        have hmod : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have : r - 1 + 1 = r := by omega
        rw [this, Nat.mod_self]
      have h3 : i - i0 = d + 1 := by
        change i - i0 = (i - (i0 + 1)) + 1
        abel
      have h4 : i - i0 = 0 := by rw [h3, h2]
      exact sub_eq_zero.1 h4
    omega
  have hsucc : ((i + 1) - (i0 + 1) : Fin r).val = d.val + 1 := by
    have h1 : (i + 1) - (i0 + 1) = d + 1 := by
      change (i + 1) - (i0 + 1) = (i - (i0 + 1)) + 1
      abel
    rw [h1]
    change (d.val + 1 % r) % r = d.val + 1
    have hmod : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  unfold pathColor
  change (if d.val % 2 = 0 then c0 else c1) ≠
    (if ((i + 1) - (i0 + 1) : Fin r).val % 2 = 0 then c0 else c1)
  rw [hsucc]
  by_cases hpar : d.val % 2 = 0
  · have hpar' : (d.val + 1) % 2 ≠ 0 := by omega
    simp [hpar, hpar', hc]
  · have hpar' : (d.val + 1) % 2 = 0 := by omega
    simp [hpar, hpar', Ne.symm hc]

private def cycle3Color {r : ℕ} (c0 c1 c2 : Fin 5) (i : Fin r) : Fin 5 :=
  if i.val = r - 1 then c2 else if i.val % 2 = 0 then c0 else c1

private theorem cycle3Color_adj {r : ℕ} [NeZero r] (hr : 3 ≤ r) (c0 c1 c2 : Fin 5)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) (i : Fin r) :
    cycle3Color c0 c1 c2 i ≠ cycle3Color c0 c1 c2 (i + 1) := by
  have hmod1 : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
  by_cases hlast : i.val = r - 1
  · have hnext : (i + 1).val = 0 := by
      change (i.val + 1 % r) % r = 0
      rw [hmod1, hlast]
      have : r - 1 + 1 = r := by omega
      rw [this, Nat.mod_self]
    unfold cycle3Color
    simp only [hlast, ↓reduceIte, hnext]
    have h0ne : (0 : ℕ) ≠ r - 1 := by omega
    simp [h0ne, Ne.symm h02]
  · have hnext : (i + 1).val = i.val + 1 := by
      change (i.val + 1 % r) % r = i.val + 1
      rw [hmod1, Nat.mod_eq_of_lt (by omega)]
    by_cases hpen : i.val + 1 = r - 1
    · unfold cycle3Color
      simp only [hlast, ↓reduceIte, hnext, hpen]
      split_ifs
      · exact h02
      · exact h12
    · unfold cycle3Color
      simp only [hlast, ↓reduceIte, hnext, hpen]
      by_cases hpar : i.val % 2 = 0
      · have hpar' : (i.val + 1) % 2 ≠ 0 := by omega
        simp [hpar, hpar', h01]
      · have hpar' : (i.val + 1) % 2 = 0 := by omega
        simp [hpar, hpar', Ne.symm h01]

private theorem exists_raw_five_coloring {p q : ℕ} [NeZero p] [NeZero q]
    (hp : 3 ≤ p) (hq : 3 ≤ q) (e0 : EdgeIdx p q) :
    ∃ col : (Fin p ⊕ Fin q) → Fin 5,
      ∀ e : EdgeIdx p q, e ≠ e0 → col (endpoints e).1 ≠ col (endpoints e).2 := by
  rcases e0 with ⟨i0, j0⟩ | i0 | j0
  · let col : (Fin p ⊕ Fin q) → Fin 5
      | Sum.inl i => if i = i0 then 0 else pathColor i0 1 2 i
      | Sum.inr j => if j = j0 then 0 else pathColor j0 3 4 j
    refine ⟨col, fun e he => ?_⟩
    rcases e with ⟨i, j⟩ | i | j
    · simp only [endpoints, col]
      by_cases hi : i = i0
      · have hj : j ≠ j0 := by
          intro hj
          exact he (by rw [hi, hj])
        simp only [hi, ↓reduceIte, hj, pathColor]
        split_ifs <;> decide
      · by_cases hj : j = j0
        · simp only [hi, ↓reduceIte, hj, pathColor]
          split_ifs <;> decide
        · simp only [hi, ↓reduceIte, hj, pathColor]
          split_ifs <;> decide
    · simp only [endpoints, col]
      by_cases hi : i = i0
      · have hi1 : i0 + 1 ≠ i0 := Ne.symm (fin_ne_add_one hp i0)
        simp only [hi, hi1, ↓reduceIte, pathColor]
        split_ifs <;> decide
      · by_cases hi1 : i + 1 = i0
        · simp only [hi, ↓reduceIte, hi1, pathColor]
          split_ifs <;> decide
        · simp only [hi, ↓reduceIte, hi1]
          exact pathColor_adj hp i0 1 2 (by decide) i hi
    · simp only [endpoints, col]
      by_cases hj : j = j0
      · have hj1 : j0 + 1 ≠ j0 := Ne.symm (fin_ne_add_one hq j0)
        simp only [hj, hj1, ↓reduceIte, pathColor]
        split_ifs <;> decide
      · by_cases hj1 : j + 1 = j0
        · simp only [hj, ↓reduceIte, hj1, pathColor]
          split_ifs <;> decide
        · simp only [hj, ↓reduceIte, hj1]
          exact pathColor_adj hq j0 3 4 (by decide) j hj
  · let col : (Fin p ⊕ Fin q) → Fin 5
      | Sum.inl i => pathColor i0 0 1 i
      | Sum.inr j => cycle3Color 2 3 4 j
    refine ⟨col, fun e he => ?_⟩
    rcases e with ⟨i, j⟩ | i | j
    · simp only [endpoints, col, pathColor, cycle3Color]
      split_ifs <;> decide
    · simp only [endpoints, col]
      have hi : i ≠ i0 := fun h => he (by rw [h])
      exact pathColor_adj hp i0 0 1 (by decide) i hi
    · simp only [endpoints, col]
      exact cycle3Color_adj hq 2 3 4 (by decide) (by decide) (by decide) j
  · let col : (Fin p ⊕ Fin q) → Fin 5
      | Sum.inl i => cycle3Color 2 3 4 i
      | Sum.inr j => pathColor j0 0 1 j
    refine ⟨col, fun e he => ?_⟩
    rcases e with ⟨i, j⟩ | i | j
    · simp only [endpoints, col, pathColor, cycle3Color]
      split_ifs <;> decide
    · simp only [endpoints, col]
      exact cycle3Color_adj hp 2 3 4 (by decide) (by decide) (by decide) i
    · simp only [endpoints, col]
      have hj : j ≠ j0 := fun h => he (by rw [h])
      exact pathColor_adj hq j0 0 1 (by decide) j hj

private theorem exists_five_coloring {p q : ℕ} [NeZero p] [NeZero q]
    (hp : 3 ≤ p) (hq : 3 ≤ q) (e0 : EdgeIdx p q) :
    ∃ col : (Fin p ⊕ Fin q) → Fin 5,
      col (Sum.inl ⟨0, by omega⟩) = 0 ∧
      ∀ e : EdgeIdx p q, e ≠ e0 → col (endpoints e).1 ≠ col (endpoints e).2 := by
  rcases exists_raw_five_coloring hp hq e0 with ⟨col0, hcol0⟩
  let σ : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) (col0 (Sum.inl ⟨0, by omega⟩))
  refine ⟨fun v => σ (col0 v), Equiv.swap_apply_right _ _, fun e he h => ?_⟩
  exact hcol0 e he (σ.injective h)

private def vIdx {p q : ℕ} (hp : 3 ≤ p) :
    (Fin p ⊕ Fin q) → Option (Fin (p + q - 1))
  | Sum.inl i => if h : i.val = 0 then none else some ⟨i.val - 1, by omega⟩
  | Sum.inr j => some ⟨(p - 1) + j.val, by omega⟩

private theorem vIdx_none_iff {p q : ℕ} (hp : 3 ≤ p) (v : Fin p ⊕ Fin q) :
    vIdx hp v = none ↔ v = Sum.inl ⟨0, by omega⟩ := by
  rcases v with i | j
  · simp only [vIdx]
    by_cases h : i.val = 0
    · simp only [dite_eq_left h, true_iff]
      exact congrArg Sum.inl (Fin.ext h)
    · simp only [dite_eq_right h, reduceCtorEq, false_iff]
      intro heq
      exact h (congrArg Fin.val (Sum.inl.inj heq))
  · simp [vIdx]

private theorem vIdx_some_inj {p q : ℕ} (hp : 3 ≤ p)
    {v1 v2 : Fin p ⊕ Fin q} {r : Fin (p + q - 1)}
    (h1 : vIdx hp v1 = some r) (h2 : vIdx hp v2 = some r) :
    v1 = v2 := by
  rcases v1 with i1 | j1 <;> rcases v2 with i2 | j2
  · simp only [vIdx] at h1 h2
    by_cases hi1 : i1.val = 0
    · rw [dite_eq_left hi1] at h1; cases h1
    · rw [dite_eq_right hi1] at h1
      by_cases hi2 : i2.val = 0
      · rw [dite_eq_left hi2] at h2; cases h2
      · rw [dite_eq_right hi2] at h2
        have hval : i1.val - 1 = i2.val - 1 :=
          congrArg (Fin.val : Fin (p + q - 1) → ℕ) (Option.some.inj (h1.trans h2.symm))
        exact congrArg Sum.inl (Fin.ext (by omega))
  · simp only [vIdx] at h1 h2
    by_cases hi1 : i1.val = 0
    · rw [dite_eq_left hi1] at h1; cases h1
    · rw [dite_eq_right hi1] at h1
      have hval : i1.val - 1 = (p - 1) + j2.val :=
        congrArg (Fin.val : Fin (p + q - 1) → ℕ) (Option.some.inj (h1.trans h2.symm))
      omega
  · simp only [vIdx] at h1 h2
    by_cases hi2 : i2.val = 0
    · rw [dite_eq_left hi2] at h2; cases h2
    · rw [dite_eq_right hi2] at h2
      have hval : (p - 1) + j1.val = i2.val - 1 :=
        congrArg (Fin.val : Fin (p + q - 1) → ℕ) (Option.some.inj (h1.trans h2.symm))
      omega
  · simp only [vIdx] at h1 h2
    have hval : (p - 1) + j1.val = (p - 1) + j2.val :=
      congrArg (Fin.val : Fin (p + q - 1) → ℕ) (Option.some.inj (h1.trans h2.symm))
    exact congrArg Sum.inr (Fin.ext (by omega))

private def vSupp {k p q : ℕ} (hp : 3 ≤ p) (h2m : 2 * (p + q - 1) ≤ k)
    (v : Fin p ⊕ Fin q) : Finset (Fin k) :=
  match vIdx hp v with
  | none => ∅
  | some r => {⟨r.val, by omega⟩}

private theorem vSupp_disjoint {k p q : ℕ} (hp : 3 ≤ p) (h2m : 2 * (p + q - 1) ≤ k)
    {u v : Fin p ⊕ Fin q} (huv : u ≠ v) :
    Disjoint (vSupp hp h2m u) (vSupp hp h2m v) := by
  unfold vSupp
  cases hu : vIdx hp u with
  | none => simp
  | some ru =>
    cases hv : vIdx hp v with
    | none => simp
    | some rv =>
      rw [Finset.disjoint_singleton]
      intro h
      have hrv : ru = rv := Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
      rw [hrv] at hu
      exact huv (vIdx_some_inj hp hu hv)

section FieldConstruction

variable {K : Type} [Field K] [Algebra (ZMod 2) K]

private theorem field_add_self (x : K) : x + x = 0 := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  calc
    x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = (1 + 1 : ZMod 2) • x := (add_smul _ _ _).symm
    _ = (0 : ZMod 2) • x := by rw [h]
    _ = 0 := zero_smul _ _

private theorem field_eq_of_add_eq_zero {x y : K} (h : x + y = 0) : x = y := by
  calc
    x = x + (y + y) := by rw [field_add_self, add_zero]
    _ = (x + y) + y := by rw [add_assoc]
    _ = 0 + y := by rw [h]
    _ = y := zero_add _

private theorem exists_disjoint_mul {k m : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K)
    (hm1 : 1 ≤ m) (h2m : 2 * m ≤ k) :
    ∃ u1 : K, u1 ≠ 0 ∧
      LinearIndependent (ZMod 2)
        (Sum.elim (fun i : Fin m => basis ⟨i.val, by omega⟩)
                  (fun i : Fin m => u1 * basis ⟨i.val, by omega⟩)) := by
  classical
  let e : Fin m → K := fun i => basis ⟨i.val, by omega⟩
  let lin : (Fin m → ZMod 2) → K := fun c => ∑ i : Fin m, c i • e i
  have hlin_zero : ∀ c : Fin m → ZMod 2, lin c = 0 → c = 0 := by
    have hinj : Function.Injective (fun i : Fin m => (⟨i.val, by omega⟩ : Fin k)) := by
      intro i j h
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
    have hli_e : LinearIndependent (ZMod 2) e := basis.linearIndependent.comp _ hinj
    intro c hc
    funext i
    exact Fintype.linearIndependent_iff.1 hli_e c hc i
  let nonz : Finset (Fin m → ZMod 2) := Finset.univ.filter (fun c : Fin m → ZMod 2 => c ≠ 0)
  let V0 : Finset K := nonz.image lin
  let bad : Finset K := insert (0 : K) ((V0 ×ˢ V0).image (fun p => p.1 * p.2⁻¹))
  let allK : Finset K := (Finset.univ : Finset (Fin k → ZMod 2)).image basis.equivFun.symm
  have hallK_card : allK.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ basis.equivFun.symm.injective, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hnonz_card : nonz.card = 2 ^ m - 1 := by
    have h1 : nonz = Finset.univ.erase (0 : Fin m → ZMod 2) := by
      ext c
      simp [nonz]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hV0_card : V0.card ≤ 2 ^ m - 1 := by
    calc
      V0.card ≤ nonz.card := Finset.card_image_le
      _ = 2 ^ m - 1 := hnonz_card
  have hbad_card : bad.card < 2 ^ k := by
    have hprod : ((V0 ×ˢ V0).image (fun p => p.1 * p.2⁻¹)).card ≤ (2 ^ m - 1) * (2 ^ m - 1) := by
      calc
        ((V0 ×ˢ V0).image (fun p => p.1 * p.2⁻¹)).card ≤ (V0 ×ˢ V0).card := Finset.card_image_le
        _ = V0.card * V0.card := Finset.card_product _ _
        _ ≤ (2 ^ m - 1) * (2 ^ m - 1) := Nat.mul_le_mul hV0_card hV0_card
    have h1 : bad.card ≤ 1 + (2 ^ m - 1) * (2 ^ m - 1) := by
      calc
        bad.card ≤ ((V0 ×ˢ V0).image (fun p => p.1 * p.2⁻¹)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (2 ^ m - 1) * (2 ^ m - 1) + 1 := Nat.add_le_add_right hprod 1
        _ = 1 + (2 ^ m - 1) * (2 ^ m - 1) := Nat.add_comm _ _
    have hpow_pos : 2 ≤ 2 ^ m := by
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm1
      simpa using this
    have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by
      rw [two_mul, pow_add]
    have hpowk : 2 ^ (2 * m) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h2m
    have hstrict : 1 + (2 ^ m - 1) * (2 ^ m - 1) < 2 ^ m * 2 ^ m := by
      have hsub : 2 ^ m = (2 ^ m - 1) + 1 := by omega
      generalize 2 ^ m - 1 = a at hsub hpow_pos ⊢
      nlinarith
    omega
  have hex : ∃ u1 ∈ allK, u1 ∉ bad := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    rw [hallK_card]
    exact hbad_card
  rcases hex with ⟨u1, _, hu1_not_bad⟩
  have hu1_ne : u1 ≠ 0 := by
    intro h
    apply hu1_not_bad
    rw [h]
    exact Finset.mem_insert_self _ _
  refine ⟨u1, hu1_ne, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let c1 : Fin m → ZMod 2 := fun i => g (Sum.inl i)
  let c2 : Fin m → ZMod 2 := fun i => g (Sum.inr i)
  have hsum : lin c1 + u1 * lin c2 = 0 := by
    rw [Fintype.sum_sum_type] at hg
    simp only [Sum.elim_inl, Sum.elim_inr] at hg
    have hmul : (∑ i : Fin m, c2 i • (u1 * e i)) = u1 * lin c2 := by
      simp only [lin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm]
    rw [← hmul]
    exact hg
  have hc2 : c2 = 0 := by
    by_contra hc2_ne
    have hw_ne : lin c2 ≠ 0 := fun h => hc2_ne (hlin_zero c2 h)
    have hv_eq : lin c1 = u1 * lin c2 := field_eq_of_add_eq_zero hsum
    have hv_ne : lin c1 ≠ 0 := by
      rw [hv_eq]
      exact mul_ne_zero hu1_ne hw_ne
    have hc1_ne : c1 ≠ 0 := by
      intro h
      apply hv_ne
      simp [lin, h]
    have hv_mem : lin c1 ∈ V0 := Finset.mem_image_of_mem _ (by simp [nonz, hc1_ne])
    have hw_mem : lin c2 ∈ V0 := Finset.mem_image_of_mem _ (by simp [nonz, hc2_ne])
    apply hu1_not_bad
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image.2 ⟨(lin c1, lin c2), Finset.mem_product.2 ⟨hv_mem, hw_mem⟩, ?_⟩
    rw [hv_eq, mul_assoc, mul_inv_cancel₀ hw_ne, mul_one]
  have hc1 : c1 = 0 := by
    apply hlin_zero
    have h0 : lin c2 = 0 := by simp [lin, hc2]
    rw [h0, mul_zero, add_zero] at hsum
    exact hsum
  intro x
  rcases x with i | i
  · exact congrFun hc1 i
  · exact congrFun hc2 i

private theorem exists_linear_map_on_li {ι : Type*} [Fintype ι] {v : ι → K}
    (hli : LinearIndependent (ZMod 2) v) (t : ι → ZMod 2) :
    ∃ f : K →ₗ[ZMod 2] ZMod 2, ∀ i : ι, f (v i) = t i := by
  let S : Submodule (ZMod 2) K := Submodule.span (ZMod 2) (Set.range v)
  let b : Module.Basis ι (ZMod 2) S := Module.Basis.span hli
  let fS : S →ₗ[ZMod 2] ZMod 2 := b.constr (ZMod 2) t
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  let proj : K →ₗ[ZMod 2] S := Submodule.projectionOnto S W hW
  refine ⟨fS.comp proj, fun i => ?_⟩
  have hmem : v i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have hproj : proj (v i) = ⟨v i, hmem⟩ := Submodule.projectionOnto_apply_left hW ⟨v i, hmem⟩
  simp only [LinearMap.comp_apply, hproj, fS]
  have hbi : b i = ⟨v i, hmem⟩ := Module.Basis.span_apply hli i
  rw [← hbi, Module.Basis.constr_basis]

private noncomputable def vLabel {k p q : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K)
    (hp : 3 ≤ p) (h2m : 2 * (p + q - 1) ≤ k) (v : Fin p ⊕ Fin q) : K :=
  match vIdx hp v with
  | none => 0
  | some r => basis ⟨r.val, by omega⟩

private theorem repr_vLabel {k p q : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K)
    (hp : 3 ≤ p) (h2m : 2 * (p + q - 1) ≤ k) (v : Fin p ⊕ Fin q) (x : Fin k) :
    basis.repr (vLabel basis hp h2m v) x = if x ∈ vSupp hp h2m v then 1 else 0 := by
  unfold vLabel vSupp
  cases h : vIdx hp v with
  | none =>
    simp
  | some r =>
    simp only [Module.Basis.repr_self, Finset.mem_singleton]
    by_cases hx : x = ⟨r.val, by omega⟩
    · subst hx
      simp
    · simp [hx]

private theorem repr_vLabel_add {k p q : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K)
    (hp : 3 ≤ p) (h2m : 2 * (p + q - 1) ≤ k) {u v : Fin p ⊕ Fin q} (huv : u ≠ v) (x : Fin k) :
    basis.repr (vLabel basis hp h2m u + vLabel basis hp h2m v) x =
      if x ∈ vSupp hp h2m u ∪ vSupp hp h2m v then 1 else 0 := by
  rw [map_add, Finsupp.add_apply, repr_vLabel, repr_vLabel]
  have hdisj := vSupp_disjoint hp h2m huv
  by_cases hu : x ∈ vSupp hp h2m u
  · have hv : x ∉ vSupp hp h2m v := Finset.disjoint_left.1 hdisj hu
    simp [hu, hv]
  · by_cases hv : x ∈ vSupp hp h2m v
    · simp [hu, hv]
    · simp [hu, hv]

private theorem vLabel_add_ne_zero {k p q : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K)
    (hp : 3 ≤ p) (h2m : 2 * (p + q - 1) ≤ k) {u v : Fin p ⊕ Fin q} (huv : u ≠ v) :
    vLabel basis hp h2m u + vLabel basis hp h2m v ≠ 0 := by
  intro h
  have hunion : (vSupp hp h2m u ∪ vSupp hp h2m v).Nonempty := by
    by_cases hu : vIdx hp u = none
    · have hv : vIdx hp v ≠ none := by
        intro hv
        exact huv (((vIdx_none_iff hp u).1 hu).trans ((vIdx_none_iff hp v).1 hv).symm)
      cases hv' : vIdx hp v with
      | none => exact (hv hv').elim
      | some rv =>
        exact ⟨⟨rv.val, by omega⟩, Finset.mem_union_right _ (by simp [vSupp, hv'])⟩
    · cases hu' : vIdx hp u with
      | none => exact (hu hu').elim
      | some ru =>
        exact ⟨⟨ru.val, by omega⟩, Finset.mem_union_left _ (by simp [vSupp, hu'])⟩
  rcases hunion with ⟨x, hx⟩
  have hx0 := congrArg (fun a => basis.repr a x) h
  rw [repr_vLabel_add basis hp h2m huv x] at hx0
  simp only [hx, ↓reduceIte, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hx0
  exact one_ne_zero hx0

private theorem vLabel_add_unordered_inj {k p q : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K)
    (hp : 3 ≤ p) (h2m : 2 * (p + q - 1) ≤ k)
    {u1 v1 u2 v2 : Fin p ⊕ Fin q} (h1 : u1 ≠ v1) (h2 : u2 ≠ v2)
    (heq : vLabel basis hp h2m u1 + vLabel basis hp h2m v1 =
           vLabel basis hp h2m u2 + vLabel basis hp h2m v2) :
    (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2) := by
  have hsupp : vSupp hp h2m u1 ∪ vSupp hp h2m v1 = vSupp hp h2m u2 ∪ vSupp hp h2m v2 := by
    ext x
    have hx := congrArg (fun a => basis.repr a x) heq
    rw [repr_vLabel_add basis hp h2m h1 x, repr_vLabel_add basis hp h2m h2 x] at hx
    by_cases hL : x ∈ vSupp hp h2m u1 ∪ vSupp hp h2m v1 <;>
    by_cases hR : x ∈ vSupp hp h2m u2 ∪ vSupp hp h2m v2
    · simp [hL, hR]
    · simp [hL, hR] at hx
    · simp [hL, hR] at hx
    · simp [hL, hR]
  have pair_eq : ∀ (a b : Fin k), ({a} : Finset (Fin k)) ∪ {b} = {a, b} := by
    intro a b
    ext z
    simp
  cases hu1 : vIdx hp u1 with
  | none =>
    have hu1_eq : u1 = Sum.inl ⟨0, by omega⟩ := (vIdx_none_iff hp u1).1 hu1
    cases hv1 : vIdx hp v1 with
    | none =>
      exact (h1 (hu1_eq.trans ((vIdx_none_iff hp v1).1 hv1).symm)).elim
    | some rv1 =>
      have hL : vSupp hp h2m u1 ∪ vSupp hp h2m v1 = {⟨rv1.val, by omega⟩} := by
        simp [vSupp, hu1, hv1]
      rw [hL] at hsupp
      cases hu2 : vIdx hp u2 with
      | none =>
        have hu2_eq : u2 = Sum.inl ⟨0, by omega⟩ := (vIdx_none_iff hp u2).1 hu2
        cases hv2 : vIdx hp v2 with
        | none =>
          exact (h2 (hu2_eq.trans ((vIdx_none_iff hp v2).1 hv2).symm)).elim
        | some rv2 =>
          have hR : vSupp hp h2m u2 ∪ vSupp hp h2m v2 = {⟨rv2.val, by omega⟩} := by
            simp [vSupp, hu2, hv2]
          rw [hR] at hsupp
          have hr : rv1 = rv2 := Fin.ext (congrArg (Fin.val : Fin k → ℕ) (Finset.singleton_injective hsupp))
          rw [hr] at hv1
          exact Or.inl ⟨hu1_eq.trans hu2_eq.symm, vIdx_some_inj hp hv1 hv2⟩
      | some ru2 =>
        cases hv2 : vIdx hp v2 with
        | none =>
          have hv2_eq : v2 = Sum.inl ⟨0, by omega⟩ := (vIdx_none_iff hp v2).1 hv2
          have hR : vSupp hp h2m u2 ∪ vSupp hp h2m v2 = {⟨ru2.val, by omega⟩} := by
            simp [vSupp, hu2, hv2]
          rw [hR] at hsupp
          have hr : rv1 = ru2 := Fin.ext (congrArg (Fin.val : Fin k → ℕ) (Finset.singleton_injective hsupp))
          rw [hr] at hv1
          exact Or.inr ⟨hu1_eq.trans hv2_eq.symm, vIdx_some_inj hp hv1 hu2⟩
        | some rv2 =>
          have hcard := congrArg Finset.card hsupp
          have hne : (⟨ru2.val, by omega⟩ : Fin k) ≠ ⟨rv2.val, by omega⟩ := by
            intro h
            have hr : ru2 = rv2 := Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
            rw [hr] at hu2
            exact h2 (vIdx_some_inj hp hu2 hv2)
          have hR : vSupp hp h2m u2 ∪ vSupp hp h2m v2 = {⟨ru2.val, by omega⟩, ⟨rv2.val, by omega⟩} := by
            simp only [vSupp, hu2, hv2, pair_eq]
          rw [hR, Finset.card_singleton, Finset.card_pair hne] at hcard
          omega
  | some ru1 =>
    cases hv1 : vIdx hp v1 with
    | none =>
      have hv1_eq : v1 = Sum.inl ⟨0, by omega⟩ := (vIdx_none_iff hp v1).1 hv1
      have hL : vSupp hp h2m u1 ∪ vSupp hp h2m v1 = {⟨ru1.val, by omega⟩} := by
        simp [vSupp, hu1, hv1]
      rw [hL] at hsupp
      cases hu2 : vIdx hp u2 with
      | none =>
        have hu2_eq : u2 = Sum.inl ⟨0, by omega⟩ := (vIdx_none_iff hp u2).1 hu2
        cases hv2 : vIdx hp v2 with
        | none =>
          exact (h2 (hu2_eq.trans ((vIdx_none_iff hp v2).1 hv2).symm)).elim
        | some rv2 =>
          have hR : vSupp hp h2m u2 ∪ vSupp hp h2m v2 = {⟨rv2.val, by omega⟩} := by
            simp [vSupp, hu2, hv2]
          rw [hR] at hsupp
          have hr : ru1 = rv2 := Fin.ext (congrArg (Fin.val : Fin k → ℕ) (Finset.singleton_injective hsupp))
          rw [hr] at hu1
          exact Or.inr ⟨vIdx_some_inj hp hu1 hv2, hv1_eq.trans hu2_eq.symm⟩
      | some ru2 =>
        cases hv2 : vIdx hp v2 with
        | none =>
          have hv2_eq : v2 = Sum.inl ⟨0, by omega⟩ := (vIdx_none_iff hp v2).1 hv2
          have hR : vSupp hp h2m u2 ∪ vSupp hp h2m v2 = {⟨ru2.val, by omega⟩} := by
            simp [vSupp, hu2, hv2]
          rw [hR] at hsupp
          have hr : ru1 = ru2 := Fin.ext (congrArg (Fin.val : Fin k → ℕ) (Finset.singleton_injective hsupp))
          rw [hr] at hu1
          exact Or.inl ⟨vIdx_some_inj hp hu1 hu2, hv1_eq.trans hv2_eq.symm⟩
        | some rv2 =>
          have hcard := congrArg Finset.card hsupp
          have hne : (⟨ru2.val, by omega⟩ : Fin k) ≠ ⟨rv2.val, by omega⟩ := by
            intro h
            have hr : ru2 = rv2 := Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
            rw [hr] at hu2
            exact h2 (vIdx_some_inj hp hu2 hv2)
          have hR : vSupp hp h2m u2 ∪ vSupp hp h2m v2 = {⟨ru2.val, by omega⟩, ⟨rv2.val, by omega⟩} := by
            simp only [vSupp, hu2, hv2, pair_eq]
          rw [hR, Finset.card_singleton, Finset.card_pair hne] at hcard
          omega
    | some rv1 =>
      have hne1 : (⟨ru1.val, by omega⟩ : Fin k) ≠ ⟨rv1.val, by omega⟩ := by
        intro h
        have hr : ru1 = rv1 := Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
        rw [hr] at hu1
        exact h1 (vIdx_some_inj hp hu1 hv1)
      have hL : vSupp hp h2m u1 ∪ vSupp hp h2m v1 = {⟨ru1.val, by omega⟩, ⟨rv1.val, by omega⟩} := by
        simp only [vSupp, hu1, hv1, pair_eq]
      rw [hL] at hsupp
      cases hu2 : vIdx hp u2 with
      | none =>
        cases hv2 : vIdx hp v2 with
        | none =>
          have hcard := congrArg Finset.card hsupp
          simp [vSupp, hu2, hv2, Finset.card_pair hne1] at hcard
        | some rv2 =>
          have hcard := congrArg Finset.card hsupp
          simp [vSupp, hu2, hv2, Finset.card_pair hne1] at hcard
      | some ru2 =>
        cases hv2 : vIdx hp v2 with
        | none =>
          have hcard := congrArg Finset.card hsupp
          simp [vSupp, hu2, hv2, Finset.card_pair hne1] at hcard
        | some rv2 =>
          have hR : vSupp hp h2m u2 ∪ vSupp hp h2m v2 = {⟨ru2.val, by omega⟩, ⟨rv2.val, by omega⟩} := by
            simp only [vSupp, hu2, hv2, pair_eq]
          rw [hR] at hsupp
          have hmem1 : (⟨ru1.val, by omega⟩ : Fin k) ∈ ({⟨ru2.val, by omega⟩, ⟨rv2.val, by omega⟩} : Finset (Fin k)) := by
            rw [← hsupp]; simp
          have hmem2 : (⟨rv1.val, by omega⟩ : Fin k) ∈ ({⟨ru2.val, by omega⟩, ⟨rv2.val, by omega⟩} : Finset (Fin k)) := by
            rw [← hsupp]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
          rcases hmem1 with h1u | h1v <;> rcases hmem2 with h2u | h2v
          · exact (hne1 (h1u.trans h2u.symm)).elim
          · have hru : ru1 = ru2 := Fin.ext (congrArg (Fin.val : Fin k → ℕ) h1u)
            have hrv : rv1 = rv2 := Fin.ext (congrArg (Fin.val : Fin k → ℕ) h2v)
            rw [hru] at hu1
            rw [hrv] at hv1
            exact Or.inl ⟨vIdx_some_inj hp hu1 hu2, vIdx_some_inj hp hv1 hv2⟩
          · have hru : ru1 = rv2 := Fin.ext (congrArg (Fin.val : Fin k → ℕ) h1v)
            have hrv : rv1 = ru2 := Fin.ext (congrArg (Fin.val : Fin k → ℕ) h2u)
            rw [hru] at hu1
            rw [hrv] at hv1
            exact Or.inr ⟨vIdx_some_inj hp hu1 hv2, vIdx_some_inj hp hv1 hu2⟩
          · exact (hne1 (h1v.trans h2v.symm)).elim

private def servesAlg (Z : Finset K) : Prop :=
  ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
    ∀ z ∈ Z,
      let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2) := fun i j => f i (z⁻¹ * u j)
      let sub := fun (J : Finset (Fin 1 × Fin 2)) =>
        Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val)
      ∃ U : Finset (Fin 1), U.Nonempty ∧
        (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
          (fun J => J.image Prod.fst = U)), Matrix.det (sub J)) ≠ 0

private theorem main_alg {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K)
    (p q : ℕ) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1)
    (h2m : 2 * (p + q - 1) ≤ k) :
    ∃ Z : Finset K, (0 : K) ∉ Z ∧ Z.card = p * q + p + q ∧
      ¬ servesAlg Z ∧ ∀ Y : Finset K, Y ⊂ Z → servesAlg Y := by
  classical
  have : NeZero p := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  let α : (Fin p ⊕ Fin q) → K := vLabel basis hp3 h2m
  let edgeSum : EdgeIdx p q → K := fun e => α (endpoints e).1 + α (endpoints e).2
  let edgeInv : EdgeIdx p q → K := fun e => (edgeSum e)⁻¹
  have hedgeSum_ne : ∀ e : EdgeIdx p q, edgeSum e ≠ 0 := fun e =>
    vLabel_add_ne_zero basis hp3 h2m (endpoints_ne hp3 hq3 e)
  have hedgeInv_ne : ∀ e : EdgeIdx p q, edgeInv e ≠ 0 := fun e =>
    inv_ne_zero (hedgeSum_ne e)
  have hedgeInv_inj : Function.Injective edgeInv := by
    intro e1 e2 h
    have hsum : edgeSum e1 = edgeSum e2 := inv_injective h
    have hunord := vLabel_add_unordered_inj basis hp3 h2m
      (endpoints_ne hp3 hq3 e1) (endpoints_ne hp3 hq3 e2) hsum
    exact endpoints_unordered_inj hp3 hq3 e1 e2 hunord
  let Z : Finset K := Finset.univ.image edgeInv
  refine ⟨Z, ?_, ?_, ?_, ?_⟩
  · intro h0
    rcases Finset.mem_image.1 h0 with ⟨e, _, he⟩
    exact hedgeInv_ne e he
  · rw [Finset.card_image_of_injective _ hedgeInv_inj, Finset.card_univ]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · rintro ⟨u, f, hf⟩
    let φ : K → Word4 := fun w =>
      ![f (0, 0) (w * u (0, 0)), f (0, 0) (w * u (0, 1)),
        f (0, 1) (w * u (0, 0)), f (0, 1) (w * u (0, 1))]
    have hφ_add : ∀ w1 w2 : K, φ (w1 + w2) = φ w1 + φ w2 := by
      intro w1 w2
      funext idx
      fin_cases idx <;> simp [φ, add_mul, map_add]
    have hφ_edge : ∀ e : EdgeIdx p q,
        adj4 (φ (α (endpoints e).1)) (φ (α (endpoints e).2)) = true := by
      intro e
      have hz := hf (edgeInv e) (Finset.mem_image_of_mem _ (Finset.mem_univ e))
      have hquad := (minorSum_one_iff (fun i j => f i ((edgeInv e)⁻¹ * u j))).1 hz
      have hinv : (edgeInv e)⁻¹ = edgeSum e := inv_inv _
      simp only [hinv] at hquad
      have hvec : ![f (0, 0) (edgeSum e * u (0, 0)), f (0, 0) (edgeSum e * u (0, 1)),
                    f (0, 1) (edgeSum e * u (0, 0)), f (0, 1) (edgeSum e * u (0, 1))] =
                  φ (α (endpoints e).1) + φ (α (endpoints e).2) := by
        exact hφ_add (α (endpoints e).1) (α (endpoints e).2)
      rw [hvec] at hquad
      exact decide_eq_true hquad
    let fA : Fin p → Word4 := fun i => φ (α (Sum.inl i))
    let fB : Fin q → Word4 := fun j => φ (α (Sum.inr j))
    have hA_cyc : ∀ i : Fin p, adj4 (fA i) (fA (i + 1)) = true := fun i =>
      hφ_edge (Sum.inr (Sum.inl i))
    have hB_cyc : ∀ j : Fin q, adj4 (fB j) (fB (j + 1)) = true := fun j =>
      hφ_edge (Sum.inr (Sum.inr j))
    have hAB : ∀ a ∈ Finset.univ.image fA, ∀ b ∈ Finset.univ.image fB, adj4 a b = true := by
      intro a ha b hb
      rcases Finset.mem_image.1 ha with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 hb with ⟨j, _, rfl⟩
      exact hφ_edge (Sum.inl (i, j))
    rcases no_nonbip_join (Finset.univ.image fA) (Finset.univ.image fB) hAB with hAbip | hBbip
    · exact not_isBip_odd_cycle hpodd fA hA_cyc hAbip
    · exact not_isBip_odd_cycle hqodd fB hB_cyc hBbip
  · intro Y hYZ
    rcases Finset.exists_of_ssubset hYZ with ⟨z0, hz0Z, hz0Y⟩
    rcases Finset.mem_image.1 hz0Z with ⟨e0, _, rfl⟩
    rcases exists_five_coloring hp3 hq3 e0 with ⟨col, hcol0, hcol_adj⟩
    rcases exists_disjoint_mul basis (by omega : 1 ≤ p + q - 1) h2m with ⟨u1, _, hli⟩
    let colOfIdx : Fin (p + q - 1) → Fin 5 := fun r =>
      if h : r.val < p - 1 then col (Sum.inl ⟨r.val + 1, by omega⟩)
      else col (Sum.inr ⟨r.val - (p - 1), by omega⟩)
    have hcolOfIdx : ∀ (v : Fin p ⊕ Fin q) (r : Fin (p + q - 1)),
        vIdx hp3 v = some r → colOfIdx r = col v := by
      intro v r hv
      rcases v with i | j
      · simp only [vIdx] at hv
        by_cases hi : i.val = 0
        · rw [dite_eq_left hi] at hv; cases hv
        · rw [dite_eq_right hi] at hv
          have hr : r.val = i.val - 1 :=
            congrArg (Fin.val : Fin (p + q - 1) → ℕ) (Option.some.inj hv.symm)
          have hlt : r.val < p - 1 := by omega
          simp only [colOfIdx, dite_eq_left hlt]
          have hi_eq : (⟨r.val + 1, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
          rw [hi_eq]
      · simp only [vIdx] at hv
        have hr : r.val = (p - 1) + j.val :=
          congrArg (Fin.val : Fin (p + q - 1) → ℕ) (Option.some.inj hv.symm)
        have hlt : ¬ r.val < p - 1 := by omega
        simp only [colOfIdx, dite_eq_right hlt]
        have hj_eq : (⟨r.val - (p - 1), by omega⟩ : Fin q) = j := Fin.ext (by dsimp only; omega)
        rw [hj_eq]
    let t0 : Fin (p + q - 1) ⊕ Fin (p + q - 1) → ZMod 2
      | Sum.inl r => k5 (colOfIdx r) 0
      | Sum.inr r => k5 (colOfIdx r) 1
    let t1 : Fin (p + q - 1) ⊕ Fin (p + q - 1) → ZMod 2
      | Sum.inl r => k5 (colOfIdx r) 2
      | Sum.inr r => k5 (colOfIdx r) 3
    rcases exists_linear_map_on_li hli t0 with ⟨f0, hf0⟩
    rcases exists_linear_map_on_li hli t1 with ⟨f1, hf1⟩
    let u : Fin 1 × Fin 2 → K := fun idx => if idx.2 = 0 then 1 else u1
    let f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2) := fun idx => if idx.2 = 0 then f0 else f1
    have hval : ∀ v : Fin p ⊕ Fin q,
        ![f (0, 0) (α v * u (0, 0)), f (0, 0) (α v * u (0, 1)),
          f (0, 1) (α v * u (0, 0)), f (0, 1) (α v * u (0, 1))] = k5 (col v) := by
      intro v
      cases hv : vIdx hp3 v with
      | none =>
        have hv0 : v = Sum.inl ⟨0, by omega⟩ := (vIdx_none_iff hp3 v).1 hv
        rw [hv0, hcol0, k5_zero]
        have hα0 : α (Sum.inl ⟨0, by omega⟩) = 0 := by
          simp [α, vLabel, vIdx]
        rw [hα0]
        funext idx
        fin_cases idx <;> simp
      | some r =>
        have hαr : α v = basis ⟨r.val, by omega⟩ := by
          simp [α, vLabel, hv]
        have hcr : colOfIdx r = col v := hcolOfIdx v r hv
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have hu0 : u (0, 0) = 1 := by simp [u]
        have hu1 : u (0, 1) = u1 := by simp [u, h10]
        have hf0' : f (0, 0) = f0 := by simp [f]
        have hf1' : f (0, 1) = f1 := by simp [f, h10]
        rw [hαr, hu0, hu1, hf0', hf1', mul_one, mul_comm (basis ⟨r.val, by omega⟩) u1]
        have h0 := hf0 (Sum.inl r)
        have h1 := hf0 (Sum.inr r)
        have h2 := hf1 (Sum.inl r)
        have h3 := hf1 (Sum.inr r)
        simp only [Sum.elim_inl, Sum.elim_inr, t0, t1, hcr] at h0 h1 h2 h3
        funext idx
        fin_cases idx
        · exact h0
        · exact h1
        · exact h2
        · exact h3
    refine ⟨u, f, fun z hz => ?_⟩
    have hzZ : z ∈ Z := hYZ.1 hz
    rcases Finset.mem_image.1 hzZ with ⟨e, _, rfl⟩
    have he_ne : e ≠ e0 := by
      intro h
      rw [h] at hz
      exact hz0Y hz
    refine (minorSum_one_iff (fun i j => f i ((edgeInv e)⁻¹ * u j))).2 ?_
    have hinv : (edgeInv e)⁻¹ = edgeSum e := inv_inv _
    simp only [hinv]
    have hadd : ![f (0, 0) (edgeSum e * u (0, 0)), f (0, 0) (edgeSum e * u (0, 1)),
                  f (0, 1) (edgeSum e * u (0, 0)), f (0, 1) (edgeSum e * u (0, 1))] =
                k5 (col (endpoints e).1) + k5 (col (endpoints e).2) := by
      rw [← hval (endpoints e).1, ← hval (endpoints e).2]
      funext idx
      fin_cases idx <;> simp [edgeSum, add_mul, map_add]
    rw [hadd]
    exact k5_adj _ _ (hcol_adj e he_ne)

end FieldConstruction

end PEqualNP.Outside.L_meta_59050

theorem PEqualNP.Outside.L_meta_59050 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    (k : ℕ) (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  let serves := fun (s : ℕ) (Z : Finset K) =>
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)

  k % 2 = 1 → ∀ p q : ℕ, 3 ≤ p → 3 ≤ q → p % 2 = 1 → q % 2 = 1 →
    2*(p+q-1) ≤ k → ∃ Z : Finset K, (0 : K) ∉ Z ∧ Z.card = p*q+p+q ∧
      ¬ serves 1 Z ∧ ∀ Y : Finset K, Y ⊂ Z → serves 1 Y) := by
  intro nonlinear depths fits F K _ _ _ k basis bit hbit n point mult residual serves hodd p q hp3 hq3 hpodd hqodd h2m
  rcases PEqualNP.Outside.L_meta_59050.main_alg basis p q hp3 hq3 hpodd hqodd h2m with
    ⟨Z, h0Z, hcard, hnot, hsub⟩
  have hbridge := PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1
  refine ⟨Z, h0Z, hcard, ?_, ?_⟩
  · intro hserv
    exact hnot ((hbridge Z h0Z).1 hserv)
  · intro Y hYZ
    have h0Y : (0 : K) ∉ Y := fun h => h0Z (hYZ.1 h)
    exact (hbridge Y h0Y).2 (hsub Y hYZ)
