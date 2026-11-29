import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_meta_61182

theorem emb_fix {α : Type*} [Fintype α] {m : ℕ} (p : α → Prop) [DecidablePred p]
    (hs : (Finset.univ.filter p).card ≤ m) (a : α) (ha : p a) (b : Fin m) :
    ∃ g : (i : α) → p i → Fin m, (∀ i hi j hj, g i hi = g j hj → i = j) ∧ g a ha = b := by
  obtain ⟨e⟩ : Nonempty ({i // p i} ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_subtype, Fintype.card_fin]; exact hs)
  refine ⟨fun i hi => Equiv.swap (e ⟨a, ha⟩) b (e ⟨i, hi⟩), ?_, ?_⟩
  · intro i hi j hj h
    have := e.injective ((Equiv.swap _ _).injective h)
    exact congrArg Subtype.val this
  · exact Equiv.swap_apply_left _ _

theorem emb_free {α : Type*} [Fintype α] {m : ℕ} (p : α → Prop) [DecidablePred p]
    (hs : (Finset.univ.filter p).card ≤ m) :
    ∃ g : (i : α) → p i → Fin m, (∀ i hi j hj, g i hi = g j hj → i = j) := by
  obtain ⟨e⟩ : Nonempty ({i // p i} ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_subtype, Fintype.card_fin]; exact hs)
  refine ⟨fun i hi => e ⟨i, hi⟩, ?_⟩
  intro i hi j hj h
  exact congrArg Subtype.val (e.injective h)

noncomputable def sig {P I : Type*} (cap : P → ℕ) (T : I → Finset P)
    (σ : (v : P) → (i : I) → v ∈ T i → Fin (cap v)) (f : I → Bool) (v : P) (t : Fin (cap v)) :
    Fin 3 := by
  classical
  exact if h : ∃ i, ∃ hi : v ∈ T i, σ v i hi = t then (if f h.choose then 1 else 0) else 0

theorem sig_at {P I : Type*} (cap : P → ℕ) (T : I → Finset P)
    (σ : (v : P) → (i : I) → v ∈ T i → Fin (cap v))
    (hinj : ∀ v i hi j hj, σ v i hi = σ v j hj → i = j) (f : I → Bool) (v : P) (i : I)
    (hi : v ∈ T i) : sig cap T σ f v (σ v i hi) = if f i then 1 else 0 := by
  unfold sig
  have h : ∃ j, ∃ hj : v ∈ T j, σ v j hj = σ v i hi := ⟨i, hi, rfl⟩
  rw [dif_pos h]
  obtain ⟨hj, hjeq⟩ := h.choose_spec
  rw [hinj v _ _ _ _ hjeq]

theorem sig_lt {P I : Type*} (cap : P → ℕ) (T : I → Finset P)
    (σ : (v : P) → (i : I) → v ∈ T i → Fin (cap v)) (f : I → Bool) (v : P) (t : Fin (cap v)) :
    (sig cap T σ f v t).val < 2 := by
  unfold sig
  split_ifs <;> decide

end PEqualNP.Outside.L_meta_61182

theorem PEqualNP.Outside.L_meta_61182 :
letI : ∀ X : Prop, Decidable X := Classical.propDecidable
∀ n k : Nat, let P := Fin n
  let I := Fin k
  ∀ (G : SimpleGraph P) (cap : P → Nat) (L B : I → P)
    (leftPort : (i : I) → Fin (cap (L i))) (rightPort : (i : I) → Fin (cap (B i))),
    Function.Injective (Sum.elim L B) →
    let Label := fun v : P => Fin (cap v) → Fin 3
    let H := (v : P) → Label v
    let left := fun (x : H) i => (x (L i) (leftPort i)).val
    let right := fun (x : H) i => (x (B i) (rightPort i)).val
    (∃ (A : (v : P) → Label v → Prop) (R : (u v : P) → Label u → Label v → Prop)
      (op : (v : P) → Fin (cap v) → Fin 3 → Fin 3 → Fin 3 → Fin 3),
      let ok := fun x : H => (∀ v, A v (x v)) ∧ (∀ u v, G.Adj u v → R u v (x u) (x v))
      (∀ v t a b, op v t a a b = a ∧ op v t a b a = a ∧ op v t b a a = a) ∧
      (∀ x y z, ok x → ok y → ok z →
        ok (fun v t => op v t (x v t) (y v t) (z v t))) ∧
      (∃ x, ok x) ∧
      (∀ x, ok x → ∀ i, left x i < 2 ∧ right x i = left x i) ∧
      (∀ i (a : Bool), ∃ x, ok x ∧ left x i = a.toNat) ∧
      (∀ i j, i ≠ j → ∀ a b : Bool, ∃ x, ok x ∧ left x i = a.toNat ∧ left x j = b.toNat)) ↔
    ∃ T : I → Finset P,
      (∀ v, (Finset.univ.filter (fun i => v ∈ T i)).card ≤ cap v) ∧
      ∀ i, L i ∈ T i ∧ B i ∈ T i ∧
        ∀ U : Finset P, L i ∈ U → B i ∉ U →
          ∃ u ∈ T i, ∃ v ∈ T i, u ∈ U ∧ v ∉ U ∧ G.Adj u v := by
  classical
  intro n k
  dsimp only
  intro G cap L B lp rp hinj
  constructor
  · rintro ⟨A, R, op, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨OK, hOK⟩ : ∃ OK : ((v : Fin n) → Fin (cap v) → Fin 3) → Prop,
        ∀ x, OK x ↔ ((∀ v, A v (x v)) ∧ ∀ u v, G.Adj u v → R u v (x u) (x v)) :=
      ⟨_, fun _ => Iff.rfl⟩
    have c2 : ∀ x y z, OK x → OK y → OK z → OK (fun v t => op v t (x v t) (y v t) (z v t)) :=
      fun x y z hx hy hz => (hOK _).2 (h2 x y z ((hOK x).1 hx) ((hOK y).1 hy) ((hOK z).1 hz))
    have c4 : ∀ x, OK x → ∀ i, (x (L i) (lp i)).val < 2 ∧
        (x (B i) (rp i)).val = (x (L i) (lp i)).val := fun x hx => h4 x ((hOK x).1 hx)
    have c5 : ∀ i (a : Bool), ∃ x, OK x ∧ (x (L i) (lp i)).val = a.toNat := fun i a => by
      obtain ⟨x, hx, e⟩ := h5 i a
      exact ⟨x, (hOK x).2 hx, e⟩
    have c6 : ∀ i j, i ≠ j → ∀ a b : Bool, ∃ x, OK x ∧ (x (L i) (lp i)).val = a.toNat ∧
        (x (L j) (lp j)).val = b.toNat := fun i j hij a b => by
      obtain ⟨x, hx, e, e'⟩ := h6 i j hij a b
      exact ⟨x, (hOK x).2 hx, e, e'⟩
    obtain ⟨rd, hrd⟩ : ∃ rd : Fin k → (v : Fin n) → Fin (cap v) → Prop, ∀ i v t, rd i v t ↔
        ∀ y y', OK y → OK y' → y v t = y' v t → (y (L i) (lp i)).val = (y' (L i) (lp i)).val :=
      ⟨_, fun _ _ _ => Iff.rfl⟩
    have key : ∀ i, ∃ x0 x1, OK x0 ∧ OK x1 ∧ (x0 (L i) (lp i)).val = 0 ∧
        (x1 (L i) (lp i)).val = 1 ∧ ∀ v t, ¬ rd i v t → x0 v t = x1 v t := by
      intro i
      have hex : ∃ m, ∃ x0 x1, OK x0 ∧ OK x1 ∧ (x0 (L i) (lp i)).val = 0 ∧
          (x1 (L i) (lp i)).val = 1 ∧
          (Finset.univ.filter (fun c : (Σ v, Fin (cap v)) => x0 c.1 c.2 ≠ x1 c.1 c.2)).card = m := by
        obtain ⟨y0, hy0, e0⟩ := c5 i false
        obtain ⟨y1, hy1, e1⟩ := c5 i true
        exact ⟨_, y0, y1, hy0, hy1, e0, e1, rfl⟩
      obtain ⟨x0, x1, hx0, hx1, e0, e1, hm⟩ := Nat.find_spec hex
      refine ⟨x0, x1, hx0, hx1, e0, e1, ?_⟩
      intro v t hnr
      by_contra hne
      have main : ∀ y y', OK y → OK y' → y v t = y' v t → (y (L i) (lp i)).val = 0 →
          (y' (L i) (lp i)).val = 1 → False := by
        intro y y' hy hy' hyy b0 b1
        have hg := c2 y y' x0 hy hy' hx0
        have hh := c2 y y' x1 hy hy' hx1
        have g0 : ((fun v t => op v t (y v t) (y' v t) (x0 v t)) (L i) (lp i)).val = 0 := by
          show (op (L i) (lp i) (y (L i) (lp i)) (y' (L i) (lp i)) (x0 (L i) (lp i))).val = 0
          have hq : y (L i) (lp i) = x0 (L i) (lp i) := Fin.ext (by rw [b0, e0])
          rw [hq, (h1 (L i) (lp i) _ _).2.1]
          exact e0
        have g1 : ((fun v t => op v t (y v t) (y' v t) (x1 v t)) (L i) (lp i)).val = 1 := by
          show (op (L i) (lp i) (y (L i) (lp i)) (y' (L i) (lp i)) (x1 (L i) (lp i))).val = 1
          have hq : y' (L i) (lp i) = x1 (L i) (lp i) := Fin.ext (by rw [b1, e1])
          rw [hq, (h1 (L i) (lp i) _ _).2.2]
          exact e1
        have hle := Nat.find_min' hex ⟨_, _, hg, hh, g0, g1, rfl⟩
        have hsub : (Finset.univ.filter (fun c : (Σ v, Fin (cap v)) =>
            op c.1 c.2 (y c.1 c.2) (y' c.1 c.2) (x0 c.1 c.2) ≠
              op c.1 c.2 (y c.1 c.2) (y' c.1 c.2) (x1 c.1 c.2))) ⊆
            Finset.univ.filter (fun c : (Σ v, Fin (cap v)) => x0 c.1 c.2 ≠ x1 c.1 c.2) := by
          intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          intro heq
          apply hc
          rw [heq]
        have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
          ⟨⟨v, t⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hne, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
            rw [← hyy, (h1 v t _ _).1, (h1 v t _ _).1]⟩)
        omega
      rw [hrd] at hnr
      push_neg at hnr
      obtain ⟨y, y', hy, hy', hyy, hb⟩ := hnr
      have ly := (c4 y hy i).1
      have ly' := (c4 y' hy' i).1
      rcases (show ((y (L i) (lp i)).val = 0 ∧ (y' (L i) (lp i)).val = 1) ∨
          ((y (L i) (lp i)).val = 1 ∧ (y' (L i) (lp i)).val = 0) by omega) with ⟨b0, b1⟩ | ⟨b1, b0⟩
      · exact main y y' hy hy' hyy b0 b1
      · exact main y' y hy' hy hyy.symm b0 b1
    have memT : ∀ i v, v ∈ Finset.univ.filter (fun v => ∃ t, rd i v t) ↔ ∃ t, rd i v t := by
      intro i v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i => Finset.univ.filter (fun v => ∃ t, rd i v t), ?_, ?_⟩
    · intro v
      simp only [memT]
      rw [← Fintype.card_subtype]
      refine le_trans ?_ (Fintype.card_fin (cap v)).le
      refine Fintype.card_le_of_injective (fun i => i.2.choose) ?_
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      dsimp only at hij
      by_contra hne'
      have hne : i ≠ j := fun h => hne' (Subtype.ext h)
      have ri := hi.choose_spec
      have rj := hj.choose_spec
      rw [hij] at ri
      have hw : ∀ ab : Bool × Bool, ∃ x, OK x ∧ (x (L i) (lp i)).val = ab.1.toNat ∧
          (x (L j) (lp j)).val = ab.2.toNat := fun ab => c6 i j hne ab.1 ab.2
      choose w hwok hw1 hw2 using hw
      obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun ab => w ab v hj.choose) (by simp)
      have e1 := (hrd _ _ _).1 ri (w a) (w b) (hwok a) (hwok b) heq
      have e2 := (hrd _ _ _).1 rj (w a) (w b) (hwok a) (hwok b) heq
      rw [hw1, hw1] at e1
      rw [hw2, hw2] at e2
      apply hab
      refine Prod.ext ?_ ?_
      · revert e1
        cases a.1 <;> cases b.1 <;> simp
      · revert e2
        cases a.2 <;> cases b.2 <;> simp
    · intro i
      have mL : L i ∈ Finset.univ.filter (fun v => ∃ t, rd i v t) :=
        (memT i (L i)).2 ⟨lp i, (hrd _ _ _).2 fun y y' _ _ e => by rw [e]⟩
      have mB : B i ∈ Finset.univ.filter (fun v => ∃ t, rd i v t) :=
        (memT i (B i)).2 ⟨rp i, (hrd _ _ _).2 fun y y' hy hy' e => by
          rw [← (c4 y hy i).2, ← (c4 y' hy' i).2, e]⟩
      refine ⟨mL, mB, ?_⟩
      intro U hLU hBU
      by_contra hno
      obtain ⟨x0, x1, hx0, hx1, e0, e1, hsame⟩ := key i
      have same : ∀ v, v ∉ Finset.univ.filter (fun v => ∃ t, rd i v t) → x0 v = x1 v :=
        fun v hv => funext fun t => hsame v t (fun hr => hv ((memT i v).2 ⟨t, hr⟩))
      have hz : OK (fun v => if v ∈ U then x0 v else x1 v) := by
        rw [hOK] at hx0 hx1 ⊢
        refine ⟨fun v => ?_, fun u v huv => ?_⟩
        · show A v (if v ∈ U then x0 v else x1 v)
          split_ifs
          exacts [hx0.1 v, hx1.1 v]
        · show R u v (if u ∈ U then x0 u else x1 u) (if v ∈ U then x0 v else x1 v)
          by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
          · rw [if_pos hu, if_pos hv]
            exact hx0.2 u v huv
          · rw [if_pos hu, if_neg hv]
            by_cases hTu : u ∈ Finset.univ.filter (fun v => ∃ t, rd i v t)
            · by_cases hTv : v ∈ Finset.univ.filter (fun v => ∃ t, rd i v t)
              · exact absurd ⟨u, hTu, v, hTv, hu, hv, huv⟩ hno
              · rw [← same v hTv]
                exact hx0.2 u v huv
            · rw [same u hTu]
              exact hx1.2 u v huv
          · rw [if_neg hu, if_pos hv]
            by_cases hTu : u ∈ Finset.univ.filter (fun v => ∃ t, rd i v t)
            · by_cases hTv : v ∈ Finset.univ.filter (fun v => ∃ t, rd i v t)
              · exact absurd ⟨v, hTv, u, hTu, hv, hu, huv.symm⟩ hno
              · rw [same v hTv]
                exact hx1.2 u v huv
            · rw [← same u hTu]
              exact hx0.2 u v huv
          · rw [if_neg hu, if_neg hv]
            exact hx1.2 u v huv
      have hc := (c4 _ hz i).2
      simp only [hLU, hBU, if_true, if_false] at hc
      rw [(c4 x1 hx1 i).2, e0, e1] at hc
      exact absurd hc (by decide)
  · rintro ⟨T, hcap, hT⟩
    have hσ : ∀ v, ∃ g : (i : Fin k) → v ∈ T i → Fin (cap v),
        (∀ i hi j hj, g i hi = g j hj → i = j) ∧
        (∀ i (h : L i = v) hi, g i hi = Fin.cast (congrArg cap h) (lp i)) ∧
        (∀ i (h : B i = v) hi, g i hi = Fin.cast (congrArg cap h) (rp i)) := by
      intro v
      by_cases hL : ∃ i, L i = v
      · obtain ⟨i0, rfl⟩ := hL
        obtain ⟨g, hg, hga⟩ := L_meta_61182.emb_fix (fun i => L i0 ∈ T i) (by convert hcap (L i0)) i0 (hT i0).1 (lp i0)
        refine ⟨g, hg, ?_, ?_⟩
        · intro i h hi
          have h2 : i = i0 := Sum.inl_injective (hinj (a₁ := Sum.inl i) (a₂ := Sum.inl i0) h)
          subst h2
          rw [hga]
          exact Fin.ext (by simp)
        · intro i h hi
          exact absurd (hinj (a₁ := Sum.inr i) (a₂ := Sum.inl i0) h) (by simp)
      · by_cases hB : ∃ i, B i = v
        · obtain ⟨i0, rfl⟩ := hB
          obtain ⟨g, hg, hga⟩ := L_meta_61182.emb_fix (fun i => B i0 ∈ T i) (by convert hcap (B i0)) i0 (hT i0).2.1 (rp i0)
          refine ⟨g, hg, ?_, ?_⟩
          · intro i h hi
            exact absurd (hinj (a₁ := Sum.inl i) (a₂ := Sum.inr i0) h) (by simp)
          · intro i h hi
            have h2 : i = i0 := Sum.inr_injective (hinj (a₁ := Sum.inr i) (a₂ := Sum.inr i0) h)
            subst h2
            rw [hga]
            exact Fin.ext (by simp)
        · obtain ⟨g, hg⟩ := L_meta_61182.emb_free (fun i => v ∈ T i) (by convert hcap v)
          exact ⟨g, hg, fun i h _ => absurd ⟨i, h⟩ hL, fun i h _ => absurd ⟨i, h⟩ hB⟩
    choose σ hσinj hσL hσB using hσ
    have hL' : ∀ i hi, σ (L i) i hi = lp i := fun i hi => by
      rw [hσL (L i) i rfl hi]
      exact Fin.ext (by simp)
    have hB' : ∀ i hi, σ (B i) i hi = rp i := fun i hi => by
      rw [hσB (B i) i rfl hi]
      exact Fin.ext (by simp)
    have hreal : ∀ f : Fin k → Bool, ∃ x : (v : Fin n) → Fin (cap v) → Fin 3,
        ((∀ v t, (x v t).val < 2) ∧
          ∀ u v, G.Adj u v → ∀ i (hu : u ∈ T i) (hv : v ∈ T i), x u (σ u i hu) = x v (σ v i hv)) ∧
        ∀ i, (x (L i) (lp i)).val = (f i).toNat := by
      intro f
      refine ⟨L_meta_61182.sig cap T σ f, ⟨L_meta_61182.sig_lt cap T σ f, ?_⟩, ?_⟩
      · intro u v _ i hu hv
        rw [L_meta_61182.sig_at cap T σ hσinj, L_meta_61182.sig_at cap T σ hσinj]
      · intro i
        rw [← hL' i (hT i).1, L_meta_61182.sig_at cap T σ hσinj]
        cases f i <;> rfl
    refine ⟨fun v lab => ∀ t, (lab t).val < 2,
      fun u v lu lv => ∀ i (hu : u ∈ T i) (hv : v ∈ T i), lu (σ u i hu) = lv (σ v i hv),
      fun _ _ a b c => if a = b then a else c, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v t a b
      refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> split_ifs <;> simp_all
    · rintro x y z ⟨hxA, hxR⟩ ⟨hyA, hyR⟩ ⟨hzA, hzR⟩
      refine ⟨fun v t => ?_, fun u v huv i hu hv => ?_⟩
      · dsimp only
        split_ifs
        exacts [hxA v t, hzA v t]
      · dsimp only
        rw [hxR u v huv i hu hv, hyR u v huv i hu hv, hzR u v huv i hu hv]
    · exact ⟨fun _ _ => 0, fun _ _ => by simp, fun _ _ _ _ _ _ => rfl⟩
    · rintro x ⟨hA, hR⟩ i
      refine ⟨hA _ _, ?_⟩
      have hLi := (hT i).1
      have hBi := (hT i).2.1
      have key : x (B i) (σ (B i) i hBi) = x (L i) (σ (L i) i hLi) := by
        by_contra hne
        obtain ⟨u, hu, w, hw, huU, hwU, hadj⟩ := (hT i).2.2
          (Finset.univ.filter (fun w => ∃ h : w ∈ T i, x w (σ w i h) = x (L i) (σ (L i) i hLi)))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLi, rfl⟩)
          (by intro hB; obtain ⟨_, h⟩ := (Finset.mem_filter.mp hB).2; exact hne h)
        obtain ⟨hu', hxu⟩ := (Finset.mem_filter.mp huU).2
        exact hwU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, (hR u w hadj i hu hw).symm.trans hxu⟩)
      rw [hL', hB'] at key
      rw [key]
    · intro i a
      obtain ⟨x, hx, hl⟩ := hreal (fun _ => a)
      exact ⟨x, hx, hl i⟩
    · intro i j hij a b
      obtain ⟨x, hx, hl⟩ := hreal (fun l => if l = i then a else b)
      exact ⟨x, hx, by rw [hl i, if_pos rfl], by rw [hl j, if_neg (Ne.symm hij)]⟩
