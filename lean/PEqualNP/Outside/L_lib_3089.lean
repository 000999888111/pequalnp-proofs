import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3089_aux

open Finset

def edge {V : Type*} (D : Finset (V × V)) (u v : V ⊕ V) : Prop :=
  ∃ e ∈ D, u = .inl e.1 ∧ v = .inr e.2

abbrev Connected {V : Type*} (D : Finset (V × V)) := Relation.EqvGen (edge D)

def Good {V : Type*} (D : Finset (V × V)) (s t : V) : Prop :=
  ∃ (c p : Fin 3) (l r : V → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧
    (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ e ∈ D, l e.1 ≠ r e.2

private theorem opposite : ∀ (c p u v : Fin 3), c ≠ p → u ≠ c → v ≠ c →
    u ≠ v → (u = p ↔ v ≠ p) := by decide

theorem good_iff {V : Type*} (D : Finset (V × V)) (s t : V) :
    Good D s t ↔ ¬Connected D (.inl s) (.inr t) := by
  classical
  constructor
  · rintro ⟨c, p, l, r, hcp, hs, ht, hc, hd⟩ h
    let phase : V ⊕ V → Prop := Sum.elim (fun u => l u = p) (fun v => r v ≠ p)
    have preserves {u v} (hv : Connected D u v) : phase u ↔ phase v := by
      induction hv with
      | rel u v e =>
        obtain ⟨⟨i, j⟩, he, rfl, rfl⟩ := e
        exact opposite c p (l i) (r j) hcp (hc i).1 (hc j).2 (hd _ he)
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    exact hs ((preserves h).mpr ht)
  · intro disconnected
    let reach := Connected D (.inl s)
    let l : V → Fin 3 := fun u => if reach (.inl u) then 2 else 1
    let r : V → Fin 3 := fun v => if reach (.inr v) then 1 else 2
    have here : reach (.inl s) := .refl _
    refine ⟨0, 1, l, r, by decide, by simp [l, here], by simp [r, reach, disconnected], ?_, ?_⟩
    · intro u
      constructor <;> simp [l, r] <;> split <;> decide
    · rintro ⟨i, j⟩ he
      have link : Connected D (.inl i) (.inr j) := .rel _ _ ⟨(i, j), he, rfl, rfl⟩
      have hiff : reach (.inl i) ↔ reach (.inr j) :=
        ⟨fun h => .trans _ _ _ h link, fun h => .trans _ _ _ h (.symm _ _ link)⟩
      unfold l r
      by_cases h : reach (.inl i) <;> simp_all

def Along {V : Type*} (u v : V ⊕ V) (e : V × V) : Prop :=
  (u = .inl e.1 ∧ v = .inr e.2) ∨ (u = .inr e.2 ∧ v = .inl e.1)

def Adj {V : Type*} (D : Finset (V × V)) (u v : V ⊕ V) : Prop :=
  ∃ e ∈ D, Along u v e

lemma adj_sym {V : Type*} {D : Finset (V × V)} {u v : V ⊕ V} (h : Adj D u v) : Adj D v u := by
  obtain ⟨e, he, h1⟩ := h
  exact ⟨e, he, h1.elim (fun a => Or.inr ⟨a.2, a.1⟩) (fun a => Or.inl ⟨a.2, a.1⟩)⟩

lemma adj_connected {V : Type*} {D : Finset (V × V)} {u v : V ⊕ V} (h : Adj D u v) :
    Connected D u v := by
  obtain ⟨e, he, h1⟩ := h
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .rel _ _ ⟨e, he, rfl, rfl⟩
  · exact .symm _ _ (.rel _ _ ⟨e, he, rfl, rfl⟩)

lemma along_endpoints {V : Type*} {u v u' v' : V ⊕ V} {e : V × V}
    (h : Along u v e) (h' : Along u' v' e) :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

lemma step_injective {V : Type*} {L : ℕ}
    (walk : Fin 2 × Fin (L + 1) → V ⊕ V)
    (unique : Function.Injective walk)
    (step : Fin 2 × Fin L → V × V)
    (joins : ∀ (p : Fin 2) (i : Fin L), Along (walk (p, i.castSucc)) (walk (p, i.succ)) (step (p, i))) :
    Function.Injective step := by
  rintro ⟨p, i⟩ ⟨q, j⟩ h
  have h₁ := joins p i
  rw [h] at h₁
  rcases along_endpoints h₁ (joins q j) with ⟨l, r⟩ | ⟨l, r⟩
  · have eq := unique l
    simp only [Prod.mk.injEq] at eq
    exact Prod.ext eq.1 (Fin.ext (congrArg (fun z : Fin (L + 1) => z.val) eq.2))
  · have one := congrArg (fun z : Fin 2 × Fin (L + 1) => z.2.val) (unique l)
    have two := congrArg (fun z : Fin 2 × Fin (L + 1) => z.2.val) (unique r)
    simp at one two
    omega

lemma paths_connected_iff {V : Type*} {L : ℕ}
    (walk : Fin 2 × Fin (L + 1) → V ⊕ V)
    (unique : Function.Injective walk)
    (D : Finset (V × V))
    (hD : ∀ e ∈ D, ∃ (p : Fin 2) (i : Fin L), Along (walk (p, i.castSucc)) (walk (p, i.succ)) e)
    (hstep : ∀ (p : Fin 2) (i : Fin L), Adj D (walk (p, i.castSucc)) (walk (p, i.succ)))
    (p q : Fin 2) (i j : Fin (L + 1)) :
    Connected D (walk (p, i)) (walk (q, j)) ↔ p = q := by
  constructor
  · intro h
    let onPath : V ⊕ V → Prop := fun u => ∃ z : Fin (L + 1), walk (p, z) = u
    have edge_preserves {v w} (hvw : edge D v w) : onPath v ↔ onPath w := by
      obtain ⟨e, he, rfl, rfl⟩ := hvw
      obtain ⟨r, i0, hr⟩ := hD e he
      have eqPath (a b : Fin (L + 1)) : onPath (walk (r, a)) ↔ onPath (walk (r, b)) := by
        constructor <;> rintro ⟨z, hz⟩
        · have eq : p = r := congrArg Prod.fst (unique hz)
          exact ⟨b, by rw [eq]⟩
        · have eq : p = r := congrArg Prod.fst (unique hz)
          exact ⟨a, by rw [eq]⟩
      rcases hr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [← ha, ← hb] <;> apply eqPath
    have stable {u v} (hc : Connected D u v) : onPath u ↔ onPath v := by
      induction hc with
      | rel _ _ he => exact edge_preserves he
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    obtain ⟨z, hz⟩ := (stable h).mp ⟨i, rfl⟩
    exact congrArg Prod.fst (unique hz)
  · rintro rfl
    have from_zero (idx : Fin (L + 1)) :
        Connected D (walk (p, 0)) (walk (p, idx)) := by
      induction idx using Fin.induction with
      | zero => exact .refl _
      | succ k ih => exact .trans _ _ _ ih (adj_connected (hstep p k))
    exact .trans _ _ _ (.symm _ _ (from_zero i)) (from_zero j)

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def near {n : ℕ} (B : Edges n) (r : Fin n) : Finset (Fin n) :=
  univ.filter fun l => (l, r) ∈ B

lemma mem_near {n} {B : Edges n} {l r : Fin n} : l ∈ near B r ↔ (l, r) ∈ B := by
  simp [near]

lemma near_sum {n} (B : Edges n) : ∑ r : Fin n, (near B r).card = B.card := by
  classical
  let f (r : Fin n) (l : Fin n) : Fin n × Fin n := (l, r)
  have h (r : Fin n) : Function.Injective (f r) := fun _ _ e => congrArg Prod.fst e
  have eq : (univ : Finset (Fin n)).biUnion (fun r => (near B r).image (f r)) = B := by
    ext ⟨l, r⟩
    simp [f, mem_near]
  conv_rhs => rw [← eq]
  rw [card_biUnion]
  · exact (sum_congr rfl fun r _ => card_image_of_injective _ (h r)).symm
  · intro a _ b _ different
    rw [Function.onFun, disjoint_left]
    rintro e ha hb
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, same⟩ := mem_image.mp hb
    exact different (congrArg Prod.snd same).symm

def avoid {n} (G : Edges n) (L R : Finset (Fin n)) : Edges n :=
  G.filter (fun e => e.1 ∉ L ∧ e.2 ∉ R)

lemma mem_avoid {n} {G : Edges n} {L R : Finset (Fin n)} {l r : Fin n} :
    (l, r) ∈ avoid G L R ↔ (l, r) ∈ G ∧ l ∉ L ∧ r ∉ R := by simp [avoid]

lemma avoid_card {n} (G : Edges n) (L R : Finset (Fin n)) :
    G.card ≤ (avoid G L R).card + (L.card + R.card) * n := by
  classical
  let gone : Edges n := G \ avoid G L R
  have incl : gone ⊆ L ×ˢ univ ∪ univ ×ˢ R := by
    intro e h
    rcases e with ⟨l, r⟩
    obtain ⟨inG, notIn⟩ := mem_sdiff.mp h
    by_cases hl : l ∈ L
    · exact mem_union_left _ (mem_product.mpr ⟨hl, mem_univ _⟩)
    · have hr : r ∈ R := by
        by_contra no
        exact notIn (mem_avoid.mpr ⟨inG, hl, no⟩)
      exact mem_union_right _ (mem_product.mpr ⟨mem_univ _, hr⟩)
  have goneCard := (card_le_card incl).trans (card_union_le _ _)
  rw [card_product, card_product, card_univ, Fintype.card_fin, mul_comm n R.card, ← add_mul] at goneCard
  have sep : (avoid G L R).card + gone.card = G.card := by
    have sub : avoid G L R ⊆ G := filter_subset _ _
    unfold gone
    rw [card_sdiff_of_subset sub]
    exact Nat.add_sub_of_le (card_le_card sub)
  omega

lemma dense_avoid {n q : ℕ} (G : Edges n) (hG : n * n ≤ (2 * q) * G.card)
    (L R : Finset (Fin n)) (budget : 4 * q * (L.card + R.card) ≤ n) :
    n * n ≤ (4 * q) * (avoid G L R).card := by
  have lost := Nat.mul_le_mul_right n budget
  have whole := avoid_card G L R
  have h1 : (4 * q) * G.card ≤ (4 * q) * (avoid G L R).card + (4 * q) * ((L.card + R.card) * n) := by
    calc (4 * q) * G.card ≤ (4 * q) * ((avoid G L R).card + (L.card + R.card) * n) :=
          Nat.mul_le_mul_left _ whole
      _ = _ := by ring
  have h2 : (4 * q) * ((L.card + R.card) * n) = 4 * q * (L.card + R.card) * n := by ring
  have h3 : 2 * (n * n) ≤ (4 * q) * G.card := by
    calc 2 * (n * n) ≤ 2 * ((2 * q) * G.card) := Nat.mul_le_mul_left 2 hG
      _ = (4 * q) * G.card := by ring
  nlinarith

def rich {n : ℕ} (q : ℕ) (B : Edges n) : Finset (Fin n) :=
  univ.filter (fun r => n ≤ (8 * q) * (near B r).card)

lemma rich_mem {n q} {B : Edges n} {r : Fin n} : r ∈ rich q B ↔ n ≤ (8 * q) * (near B r).card := by
  simp [rich]

lemma rich_many {n q : ℕ} (_hq : 0 < q) (B : Edges n) (dense : n * n ≤ (4 * q) * B.card) :
    n ≤ (8 * q) * (rich q B).card := by
  classical
  have nearLe (r : Fin n) : (near B r).card ≤ n := by
    simpa using card_le_card (subset_univ (near B r))
  have upper : ∀ r : Fin n,
      (8 * q) * (near B r).card ≤ n + (if r ∈ rich q B then (8 * q) * n else 0) := by
    intro r
    by_cases yes : r ∈ rich q B
    · simp only [yes, ite_true]
      exact Nat.le_add_left_of_le (Nat.mul_le_mul_left _ (nearLe r))
    · simp only [yes, ite_false, add_zero]
      exact le_of_not_ge (fun h => yes (rich_mem.mpr h))
  have h := sum_le_sum (s := univ) (fun r (_ : r ∈ univ) => upper r)
  rw [← mul_sum, near_sum, sum_add_distrib] at h
  have term : (∑ r : Fin n, if r ∈ rich q B then (8 * q) * n else 0) = (rich q B).card * ((8 * q) * n) := by
    rw [← sum_filter]
    simp
  rw [term] at h
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  have h2 : 2 * (n * n) ≤ (8 * q) * B.card := by
    calc 2 * (n * n) ≤ 2 * ((4 * q) * B.card) := Nat.mul_le_mul_left 2 dense
      _ = (8 * q) * B.card := by ring
  by_contra! bad
  by_cases hn : n = 0
  · subst hn; omega
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have strict := Nat.mul_lt_mul_of_pos_right bad hpos
  nlinarith

lemma overlap_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (N : β → Finset α) (H : Finset β) (m : ℕ)
    (hH : H.card ≤ m) (small : ∀ a b, a ≠ b → ((N a) ∩ (N b)).card ≤ 1) :
    (∑ r ∈ H, (N r).card) ≤ (H.biUnion N).card + m * H.card := by
  classical
  induction H using Finset.induction_on with
  | empty => simp
  | insert a H absent ih =>
    have smaller : H.card ≤ m := by rw [card_insert_of_notMem absent] at hH; omega
    have meet : N a ∩ H.biUnion N = H.biUnion (fun b => N a ∩ N b) := by
      ext x
      simp only [mem_inter, mem_biUnion]
      constructor
      · rintro ⟨ha, b, hb, hn⟩; exact ⟨b, hb, ha, hn⟩
      · rintro ⟨b, hb, ha, hn⟩; exact ⟨ha, b, hb, hn⟩
    have cardMeet : (N a ∩ H.biUnion N).card ≤ H.card := by
      rw [meet]
      refine card_biUnion_le.trans ?_
      simpa using sum_le_sum (fun b hb => small a b (fun eq => absent (eq ▸ hb)))
    have stepUnion : (N a).card + (H.biUnion N).card = (N a ∪ H.biUnion N).card + (N a ∩ H.biUnion N).card :=
      (card_union_add_card_inter _ _).symm
    have unionEq : (insert a H).biUnion N = N a ∪ H.biUnion N := by rw [biUnion_insert]
    rw [sum_insert absent, unionEq, card_insert_of_notMem absent]
    have rest := ih smaller
    nlinarith

lemma has_rectangle {n q : ℕ} (hq : 0 < q) (large : 512 * q * q ≤ n)
    (B : Edges n) (dense : n * n ≤ (4 * q) * B.card) :
    ∃ a b x y : Fin n, a ≠ b ∧ x ≠ y ∧ (a, x) ∈ B ∧ (a, y) ∈ B ∧ (b, x) ∈ B ∧ (b, y) ∈ B := by
  classical
  by_contra missing
  have small (x y : Fin n) (different : x ≠ y) : (near B x ∩ near B y).card ≤ 1 := by
    by_contra! h
    rcases Finset.one_lt_card.mp h with ⟨a, ha, b, hb, ne⟩
    exact missing ⟨a, b, x, y, ne, different, mem_near.mp (mem_inter.mp ha).1,
      mem_near.mp (mem_inter.mp ha).2, mem_near.mp (mem_inter.mp hb).1, mem_near.mp (mem_inter.mp hb).2⟩
  have hrich := rich_many hq B dense
  have h16 : 16 * q ≤ (rich q B).card := by
    have hmul : (16 * q) * (8 * q) ≤ (rich q B).card * (8 * q) := by
      calc (16 * q) * (8 * q) = 128 * q * q := by ring
        _ ≤ n := by nlinarith
        _ ≤ (8 * q) * (rich q B).card := hrich
        _ = (rich q B).card * (8 * q) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  obtain ⟨H, hsub, hc⟩ := exists_subset_card_eq (s := rich q B) h16
  have rows := overlap_bound (near B) H (16 * q) hc.le small
  have univLe : (H.biUnion (near B)).card ≤ n := by
    simpa using card_le_card (subset_univ (H.biUnion (near B)))
  have lower : ∑ _r ∈ H, n ≤ ∑ r ∈ H, (8 * q) * (near B r).card :=
    sum_le_sum fun r hr => rich_mem.mp (hsub hr)
  rw [← mul_sum] at lower
  simp only [sum_const, smul_eq_mul, hc] at lower
  have hupper : (8 * q) * (∑ r ∈ H, (near B r).card) ≤ (8 * q) * (n + (16 * q) * (16 * q)) :=
    Nat.mul_le_mul_left _ (rows.trans (by rw [hc]; exact Nat.add_le_add univLe le_rfl))
  have hcombined : (16 * q) * n ≤ (8 * q) * (n + (16 * q) * (16 * q)) := lower.trans hupper
  have hle : (8 * q) * n ≤ (8 * q) * (256 * q * q) := by nlinarith
  have hnle : n ≤ 256 * q * q := Nat.le_of_mul_le_mul_left hle (by omega)
  nlinarith

lemma snoc_ports {α : Type*} {r : ℕ} {f : Fin r → Bool → α} {g : Bool → α}
    (old : Function.Injective (fun x : Fin r × Bool => f x.1 x.2))
    (two : Function.Injective g) (fresh : ∀ i b c, f i b ≠ g c) :
    Function.Injective (fun x : Fin (r + 1) × Bool => ((Fin.snoc f g) : Fin (r + 1) → Bool → α) x.1 x.2) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ same
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact Prod.ext rfl (two (by simpa using same))
    | cast j => exact (fresh j c b (by simpa using same.symm)).elim
  | cast i =>
    cases j using Fin.lastCases with
    | last => exact (fresh i b c (by simpa using same)).elim
    | cast j =>
      have h : (i, b) = (j, c) := old (by simpa using same)
      have hc : b = c := congrArg (fun z : Fin r × Bool => z.2) h
      exact Prod.ext (congrArg Fin.castSucc (congrArg Prod.fst h)) hc

lemma reserve_rects {n q r : ℕ} (hq : 0 < q) (large : 512 * q * q ≤ n) (B : Edges n)
    (dense : n * n ≤ (2 * q) * B.card)
    (L R : Finset (Fin n)) (room : 4 * q * (L.card + R.card + 4 * r) ≤ n) :
    ∃ (l rports : Fin r → Bool → Fin n), Function.Injective (fun x : Fin r × Bool => l x.1 x.2) ∧
      Function.Injective (fun x : Fin r × Bool => rports x.1 x.2) ∧
      (∀ i b, l i b ∉ L ∧ rports i b ∉ R) ∧ (∀ i b c, (l i b, rports i c) ∈ B) := by
  classical
  induction r with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun x => x.1.elim0, fun x => x.1.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨l, rp, il, ir, safe, edges⟩ := ih (by
      have h1 : 4 * q * (L.card + R.card + 4 * r) ≤ 4 * q * (L.card + R.card + 4 * (r + 1)) := by nlinarith
      exact h1.trans room)
    let FL := L ∪ univ.image (fun x : Fin r × Bool => l x.1 x.2)
    let FR := R ∪ univ.image (fun x : Fin r × Bool => rp x.1 x.2)
    have leftCard : FL.card ≤ L.card + 2 * r := by
      apply (card_union_le _ _).trans
      apply Nat.add_le_add_left
      refine card_image_le.trans ?_
      simp [mul_comm]
    have rightCard : FR.card ≤ R.card + 2 * r := by
      apply (card_union_le _ _).trans
      apply Nat.add_le_add_left
      refine card_image_le.trans ?_
      simp [mul_comm]
    have hbudget : 4 * q * (FL.card + FR.card) ≤ n := by
      have hsum : FL.card + FR.card ≤ L.card + R.card + 4 * r := by omega
      exact (Nat.mul_le_mul_left (4 * q) hsum).trans (by nlinarith)
    have ample := dense_avoid B dense FL FR hbudget
    obtain ⟨a, b, x, y, dab, dxy, ax, ay, bx, byy⟩ := has_rectangle hq large (avoid B FL FR) ample
    let ml (c : Bool) := bif c then b else a
    let mr (c : Bool) := bif c then y else x
    have hrect (j c : Bool) : (ml j, mr c) ∈ avoid B FL FR := by
      cases j <;> cases c <;> simp_all [ml, mr]
    have lnew (c : Bool) : ml c ∉ FL := (mem_avoid.mp (hrect c false)).2.1
    have rnew (c : Bool) : mr c ∉ FR := (mem_avoid.mp (hrect false c)).2.2
    have iln : Function.Injective ml := by intro p q h; cases p <;> cases q <;> simp_all [ml]
    have irn : Function.Injective mr := by intro p q h; cases p <;> cases q <;> simp_all [mr]
    refine ⟨Fin.snoc l ml, Fin.snoc rp mr, snoc_ports il iln ?_, snoc_ports ir irn ?_, ?_, ?_⟩
    · intro i j c same
      exact lnew c (mem_union_right _ (mem_image.mpr ⟨(i, j), mem_univ _, same⟩))
    · intro i j c same
      exact rnew c (mem_union_right _ (mem_image.mpr ⟨(i, j), mem_univ _, same⟩))
    · intro i c
      cases i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact ⟨fun h => lnew c (mem_union_left _ h), fun h => rnew c (mem_union_left _ h)⟩
      | cast i => simpa using safe i c
    · intro i b c
      cases i using Fin.lastCases with
      | last => simpa using (mem_avoid.mp (hrect b c)).1
      | cast i => simpa using edges i b c

lemma snoc_inj {α : Type*} {r : ℕ} {f : Fin r → α} {x : α}
    (inj : Function.Injective f) (fresh : ∀ a, f a ≠ x) : Function.Injective (Fin.snoc f x) := by
  intro a b equal
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => rfl
    | cast b =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at equal
      exact (fresh b equal.symm).elim
  | cast a =>
    cases b using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at equal
      exact (fresh a equal).elim
    | cast b =>
      simp only [Fin.snoc_castSucc] at equal
      exact congrArg Fin.castSucc (inj equal)

abbrev Pairing (n r : ℕ) := Fin r → Fin n × Fin n

def legal {n r} (A : Edges n) (L R : Finset (Fin n)) (u : Pairing n r) : Prop :=
  Function.Injective (fun i => (u i).1) ∧ Function.Injective (fun i => (u i).2) ∧
  ∀ i, u i ∈ avoid A L R

noncomputable def pairings {n} (A : Edges n) (L R : Finset (Fin n)) (r : ℕ) : Finset (Pairing n r) := by
  classical exact univ.filter (legal A L R)

lemma mem_pairings {n r} {A : Edges n} {L R : Finset (Fin n)} {u : Pairing n r} :
    u ∈ pairings A L R r ↔ legal A L R u := by
  classical simp [pairings]

def usedL {n r} (L : Finset (Fin n)) (u : Pairing n r) : Finset (Fin n) :=
  L ∪ univ.image (fun i => (u i).1)

def usedR {n r} (R : Finset (Fin n)) (u : Pairing n r) : Finset (Fin n) :=
  R ∪ univ.image (fun i => (u i).2)

lemma usedL_card {n r} (L : Finset (Fin n)) (u : Pairing n r) : (usedL L u).card ≤ L.card + r := by
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)

lemma usedR_card {n r} (R : Finset (Fin n)) (u : Pairing n r) : (usedR R u).card ≤ R.card + r := by
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)

lemma extension_legal {n r} {A : Edges n} {L R : Finset (Fin n)}
    {u : Pairing n r} {e : Fin n × Fin n} (lu : legal A L R u)
    (le : e ∈ avoid A (usedL L u) (usedR R u)) : legal A L R (Fin.snoc u e) := by
  rcases e with ⟨l, s⟩
  obtain ⟨le, lf, rf⟩ := mem_avoid.mp le
  have hleft : (fun i => (((Fin.snoc u (l, s)) : Pairing n (r + 1)) i).1) = Fin.snoc (fun i => (u i).1) l := by
    funext i; cases i using Fin.lastCases <;> simp
  have hright : (fun i => (((Fin.snoc u (l, s)) : Pairing n (r + 1)) i).2) = Fin.snoc (fun i => (u i).2) s := by
    funext i; cases i using Fin.lastCases <;> simp
  refine ⟨hleft.symm ▸ snoc_inj lu.1 ?_, hright.symm ▸ snoc_inj lu.2.1 ?_, ?_⟩
  · intro i hi
    exact lf (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, hi⟩))
  · intro i hi
    exact rf (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, hi⟩))
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact mem_avoid.mpr ⟨le, fun h => lf (mem_union_left _ h), fun h => rf (mem_union_left _ h)⟩
    | cast i => simpa using lu.2.2 i

lemma pairing_step {n q r} (A : Edges n) (hA : n * n ≤ (2 * q) * A.card)
    (L R : Finset (Fin n)) (room : 4 * q * (L.card + R.card + 2 * r) ≤ n) :
    (pairings A L R r).card * (n * n) ≤ (4 * q) * (pairings A L R (r + 1)).card := by
  classical
  let choose (u : Pairing n r) := avoid A (usedL L u) (usedR R u)
  let extensions := (pairings A L R r).sigma choose
  let append : (Σ _u : Pairing n r, Fin n × Fin n) → Pairing n (r + 1) := fun a => Fin.snoc a.1 a.2
  have injective : Function.Injective append := by
    rintro ⟨u, e⟩ ⟨v, f⟩ eq
    have he : e = f := by simpa [append] using congrFun eq (Fin.last r)
    have hu : u = v := by
      funext i
      simpa [append] using congrFun eq (Fin.castSucc i)
    subst u; subst e; rfl
  have valid : extensions.image append ⊆ pairings A L R (r + 1) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    obtain ⟨inPrev, inNext⟩ := mem_sigma.mp ha
    exact mem_pairings.mpr (extension_legal (mem_pairings.mp inPrev) inNext)
  have bound := card_le_card valid
  rw [card_image_of_injective _ injective, show extensions.card = ∑ u ∈ pairings A L R r, (choose u).card from card_sigma _ _] at bound
  have enough (u : Pairing n r) : n * n ≤ (4 * q) * (choose u).card := by
    apply dense_avoid A hA
    have hl := usedL_card L u
    have hr := usedR_card R u
    have hsum : (usedL L u).card + (usedR R u).card ≤ L.card + R.card + 2 * r := by omega
    exact (Nat.mul_le_mul_left (4 * q) hsum).trans room
  calc
    _ = ∑ _ ∈ pairings A L R r, n * n := by simp
    _ ≤ ∑ u ∈ pairings A L R r, (4 * q) * (choose u).card := sum_le_sum fun u _ => enough u
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left (4 * q) bound

lemma many_pairings {n q} (A : Edges n) (hA : n * n ≤ (2 * q) * A.card)
    (L R : Finset (Fin n)) (r : ℕ) (room : 4 * q * (L.card + R.card + 2 * r) ≤ n) :
    (n * n) ^ r ≤ (4 * q) ^ r * (pairings A L R r).card := by
  classical
  induction r with
  | zero =>
    have existsEmpty : (pairings A L R 0).Nonempty := ⟨Fin.elim0, mem_pairings.mpr
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
    simpa using card_pos.mpr existsEmpty
  | succ r ih =>
    have smaller : 4 * q * (L.card + R.card + 2 * r) ≤ n := by
      have h1 : L.card + R.card + 2 * r ≤ L.card + R.card + 2 * (r + 1) := by omega
      exact (Nat.mul_le_mul_left (4 * q) h1).trans room
    rw [pow_succ, pow_succ]
    calc
      _ ≤ ((4 * q) ^ r * (pairings A L R r).card) * (n * n) := Nat.mul_le_mul_right _ (ih smaller)
      _ = (4 * q) ^ r * ((pairings A L R r).card * (n * n)) := by ac_rfl
      _ ≤ (4 * q) ^ r * ((4 * q) * (pairings A L R (r + 1)).card) := Nat.mul_le_mul_left _ (pairing_step A hA L R smaller)
      _ = _ := by ac_rfl

def perm4 {k : ℕ} (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin 4 × Fin k) where
  toFun p := (p.1, if p.1.val < 2 then π p.2 else π.symm p.2)
  invFun p := (p.1, if p.1.val < 2 then π.symm p.2 else π p.2)
  left_inv p := by rcases p with ⟨b, i⟩; dsimp; split_ifs <;> simp
  right_inv p := by rcases p with ⟨b, i⟩; dsimp; split_ifs <;> simp

def reindex4 {k : ℕ} (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (4 * k)) :=
  finProdFinEquiv.symm.trans ((perm4 π).trans finProdFinEquiv)

lemma reindex4_at {k} (π : Equiv.Perm (Fin k)) (b : Fin 4) (i : Fin k) :
    reindex4 π (finProdFinEquiv (b, i)) =
      finProdFinEquiv (b, if b.val < 2 then π i else π.symm i) := by
  simp [reindex4, perm4]

def shifted {n r} (p : Equiv.Perm (Fin r)) : Equiv.Perm (Pairing n r) where
  toFun u i := ((u i).1, (u (p i)).2)
  invFun u i := ((u i).1, (u (p.symm i)).2)
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp

noncomputable def family {n k} (A : Edges n) (L R : Finset (Fin n)) (u : Pairing n (4 * k)) :
    Finset (Equiv.Perm (Fin k)) := by
  classical
  exact univ.filter (fun p => legal A L R (shifted (reindex4 p) u))

lemma family_mem {n k} {A : Edges n} {L R : Finset (Fin n)} {u : Pairing n (4 * k)}
    {π : Equiv.Perm (Fin k)} : π ∈ family A L R u ↔ legal A L R (shifted (reindex4 π) u) := by
  classical
  simp [family]

noncomputable def movedPairings {n r} (A : Edges n) (L R : Finset (Fin n)) (p : Equiv.Perm (Fin r)) :
    Finset (Pairing n r) := by
  classical
  exact univ.filter fun u => legal A L R (shifted p u)

lemma count_shifted {n r} (A : Edges n) (L R : Finset (Fin n)) (p : Equiv.Perm (Fin r)) :
    (movedPairings A L R p).card = (pairings A L R r).card := by
  classical
  unfold movedPairings
  refine card_bij (fun u _ => shifted p u) ?_ ?_ ?_
  · intro u h; exact mem_pairings.mpr (mem_filter.mp h).2
  · intro a _ b _ same; exact (shifted p).injective same
  · intro u h
    refine ⟨(shifted p).symm u, mem_filter.mpr ⟨mem_univ _, ?_⟩, (shifted p).apply_symm_apply u⟩
    simpa using mem_pairings.mp h

lemma average_family {n q k} (_hq : 0 < q) (pos : 0 < n) (A : Edges n) (hA : n * n ≤ (2 * q) * A.card)
    (L R : Finset (Fin n)) (room : 4 * q * (L.card + R.card + 2 * (4 * k)) ≤ n) :
    ∃ u : Pairing n (4 * k), k.factorial ≤ (4 * q) ^ (4 * k) * (family A L R u).card := by
  classical
  have totals : (∑ u : Pairing n (4 * k), (family A L R u).card) =
      (Fintype.card (Equiv.Perm (Fin k))) * (pairings A L R (4 * k)).card := by
    calc
      _ = ∑ u : Pairing n (4 * k), ∑ p : Equiv.Perm (Fin k),
           if legal A L R (shifted (reindex4 p) u) then 1 else 0 := by
        apply sum_congr rfl
        intro u _
        simp [family, sum_boole]
      _ = ∑ p : Equiv.Perm (Fin k), ∑ u : Pairing n (4 * k),
           if legal A L R (shifted (reindex4 p) u) then 1 else 0 := Finset.sum_comm
      _ = ∑ _p : Equiv.Perm (Fin k), (pairings A L R (4 * k)).card := by
        refine sum_congr rfl fun p _ => ?_
        rw [sum_boole]
        simpa [movedPairings] using count_shifted A L R (reindex4 p)
      _ = _ := by simp
  have fcard : Fintype.card (Equiv.Perm (Fin k)) = k.factorial := by simp [Fintype.card_perm]
  have lc : Fintype.card (Pairing n (4 * k)) ≤ (4 * q) ^ (4 * k) * (pairings A L R (4 * k)).card := by
    have hc := many_pairings A hA L R (4 * k) room
    simpa [Fintype.card_fun, Fintype.card_prod] using hc
  by_contra! lack
  have some : (univ : Finset (Pairing n (4 * k))).Nonempty := ⟨fun _ => (⟨0, pos⟩, ⟨0, pos⟩), mem_univ _⟩
  have strict := sum_lt_sum_of_nonempty (s := univ) some
    (fun (u : Pairing n (4 * k)) _ => lack u)
  rw [← mul_sum, totals, fcard] at strict
  simp only [sum_const, card_univ, smul_eq_mul] at strict
  have hmul := Nat.mul_le_mul_right k.factorial lc
  have rearrange : ((4 * q) ^ (4 * k) * (pairings A L R (4 * k)).card) * k.factorial =
      (4 * q) ^ (4 * k) * (k.factorial * (pairings A L R (4 * k)).card) := by ac_rfl
  rw [rearrange] at hmul
  omega

lemma sender_labels {n q k} (hq : 0 < q) (pos : 0 < n) (A : Edges n) (hA : n * n ≤ (2 * q) * A.card)
    (L R : Finset (Fin n)) (room : 4 * q * (L.card + R.card + 2 * (4 * k)) ≤ n) :
    ∃ (l r : (Fin 4 × Fin k) ↪ Fin n) (F : Finset (Equiv.Perm (Fin k))),
      F ≠ ∅ ∧ k.factorial ≤ (4 * q) ^ (8 * k) * F.card ∧
      (∀ b i, l (b, i) ∉ L ∧ r (b, i) ∉ R) ∧
      (∀ π ∈ F, ∀ b : Fin 4, ∀ i : Fin k,
        (l (b, i), r (b, if b.val < 2 then π i else π.symm i)) ∈ A) := by
  classical
  obtain ⟨u, bound⟩ := average_family hq pos A hA L R room
  let F := family A L R u
  have positive : 0 < F.card := by
    by_contra! zero
    have hzero : F.card = 0 := by omega
    change k.factorial ≤ (4 * q) ^ (4 * k) * F.card at bound
    rw [hzero, mul_zero] at bound
    have := Nat.factorial_pos k
    omega
  have fne : F ≠ ∅ := Finset.card_pos.mp positive |>.ne_empty
  have bound8 : k.factorial ≤ (4 * q) ^ (8 * k) * F.card := by
    have h4q : 1 ≤ 4 * q := by omega
    have hpow : (4 * q) ^ (4 * k) ≤ (4 * q) ^ (8 * k) := Nat.pow_le_pow_right h4q (by omega)
    exact bound.trans (Nat.mul_le_mul_right _ hpow)
  obtain ⟨p, hp⟩ := card_pos.mp positive
  have legalP := family_mem.mp hp
  have left (x : Fin (4 * k)) : (u x).1 ∉ L := (mem_avoid.mp (legalP.2.2 x)).2.1
  have right (x : Fin (4 * k)) : (u x).2 ∉ R := by
    have h := (mem_avoid.mp (legalP.2.2 ((reindex4 p).symm x))).2.2
    simpa [shifted] using h
  have leftI : Function.Injective (fun x => (u x).1) := legalP.1
  have rightI : Function.Injective (fun x => (u x).2) := by
    intro a b eq
    have pinj : Function.Injective (fun x => (shifted (reindex4 p) u x).2) := legalP.2.1
    have h := @pinj ((reindex4 p).symm a) ((reindex4 p).symm b) (by simpa [shifted] using eq)
    exact (reindex4 p).symm.injective h
  let l := finProdFinEquiv.toEmbedding.trans ⟨fun x => (u x).1, leftI⟩
  let r := finProdFinEquiv.toEmbedding.trans ⟨fun x => (u x).2, rightI⟩
  refine ⟨l, r, F, fne, bound8, fun b i => ⟨left _, right _⟩, ?_⟩
  intro π hπ b i
  have h := (mem_avoid.mp ((family_mem.mp hπ).2.2 (finProdFinEquiv (b, i)))).1
  simpa [l, r, shifted, reindex4_at] using h

abbrev GroupBankPort (k : ℕ) := Fin k × Fin 14

def gbSw1 {k : ℕ} (x : Fin k) (p : Fin 4) : GroupBankPort k := (x, ⟨p.val, by omega⟩)
def gbPerm1 {k : ℕ} (x : Fin k) (c : Fin 2) : GroupBankPort k := (x, ⟨4 + c.val, by omega⟩)
def gbSwY {k : ℕ} (j : Fin k) (c : Fin 2) : GroupBankPort k := (j, ⟨6 + c.val, by omega⟩)
def gbPerm2 {k : ℕ} (x : Fin k) (c : Fin 2) : GroupBankPort k := (x, ⟨8 + c.val, by omega⟩)
def gbSw2 {k : ℕ} (x : Fin k) (p : Fin 4) : GroupBankPort k := (x, ⟨10 + p.val, by omega⟩)

lemma card_groupBankPort (k : ℕ) : Fintype.card (GroupBankPort k) = 14 * k := by
  simp [GroupBankPort, Fintype.card_prod]
  ring

def fin4ToPair (p : Fin 4) : Fin 2 × Bool :=
  (⟨p.val / 2, by omega⟩, decide (p.val % 2 = 1))

lemma fin4ToPair_inj : Function.Injective fin4ToPair := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [fin4ToPair]

def groupBranchTag (s : Fin 14) : Fin 5 :=
  if s.val < 4 then 0
  else if s.val < 6 then 1
  else if s.val < 8 then 2
  else if s.val < 10 then 3
  else 4

lemma reserve_one_group {n q k : ℕ} (hq : 0 < q) (hn : 0 < n) (large : 512 * q * q ≤ n)
    (Bsrc Bdst : Edges n)
    (hsrc : n * n ≤ (2 * q) * Bsrc.card) (hdst : n * n ≤ (2 * q) * Bdst.card)
    (L R : Finset (Fin n)) (room : 4 * q * (L.card + R.card + 28 * k) ≤ n) :
    ∃ (G : Finset (Equiv.Perm (Fin k))) (embL embR : GroupBankPort k ↪ Fin n),
      G ≠ ∅ ∧ k.factorial ≤ (4 * q) ^ (8 * k) * G.card ∧
      (∀ u, embL u ∉ L ∧ embR u ∉ R) ∧
      (∀ x : Fin k, ∀ p q' : Fin 4, p.val / 2 = q'.val / 2 →
        (embL (gbSw1 x p), embR (gbSw1 x q')) ∈ Bdst) ∧
      (∀ j : Fin k, ∀ c c' : Fin 2,
        (embL (gbSwY j c), embR (gbSwY j c')) ∈ Bdst) ∧
      (∀ x : Fin k, ∀ p q' : Fin 4, p.val / 2 = q'.val / 2 →
        (embL (gbSw2 x p), embR (gbSw2 x q')) ∈ Bdst) ∧
      (∀ π ∈ G, ∀ x : Fin k, ∀ c : Fin 2,
        (embL (gbPerm1 x c), embR (gbPerm1 (π x) c)) ∈ Bsrc ∧
        (embL (gbPerm2 (π x) c), embR (gbPerm2 x c)) ∈ Bsrc) := by
  classical
  have r1_room : 4 * q * (L.card + R.card + 4 * (2 * k)) ≤ n := by
    have h1 : L.card + R.card + 4 * (2 * k) ≤ L.card + R.card + 28 * k := by omega
    exact (Nat.mul_le_mul_left (4 * q) h1).trans room
  obtain ⟨r1L, r1R, hr1Li, hr1Ri, hr1free, hr1edge⟩ := reserve_rects hq large Bdst hdst L R r1_room
  let L1 := L ∪ univ.image (fun z : Fin (2 * k) × Bool => r1L z.1 z.2)
  let R1 := R ∪ univ.image (fun z : Fin (2 * k) × Bool => r1R z.1 z.2)
  have hL1 : L1.card ≤ L.card + 4 * k := by
    refine (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans ?_) _)
    simp; omega
  have hR1 : R1.card ≤ R.card + 4 * k := by
    refine (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans ?_) _)
    simp; omega
  have rY_room : 4 * q * (L1.card + R1.card + 4 * k) ≤ n := by
    have h1 : L1.card + R1.card + 4 * k ≤ L.card + R.card + 28 * k := by omega
    exact (Nat.mul_le_mul_left (4 * q) h1).trans room
  obtain ⟨rYL, rYR, hrYLi, hrYRi, hrYfree, hrYedge⟩ := reserve_rects hq large Bdst hdst L1 R1 rY_room
  let L2 := L1 ∪ univ.image (fun z : Fin k × Bool => rYL z.1 z.2)
  let R2 := R1 ∪ univ.image (fun z : Fin k × Bool => rYR z.1 z.2)
  have hL2 : L2.card ≤ L.card + 6 * k := by
    refine (card_union_le _ _).trans ?_
    have hci : (univ.image (fun z : Fin k × Bool => rYL z.1 z.2)).card ≤ 2 * k := by
      refine card_image_le.trans ?_; simp; omega
    omega
  have hR2 : R2.card ≤ R.card + 6 * k := by
    refine (card_union_le _ _).trans ?_
    have hci : (univ.image (fun z : Fin k × Bool => rYR z.1 z.2)).card ≤ 2 * k := by
      refine card_image_le.trans ?_; simp; omega
    omega
  have r2_room : 4 * q * (L2.card + R2.card + 4 * (2 * k)) ≤ n := by
    have h1 : L2.card + R2.card + 4 * (2 * k) ≤ L.card + R.card + 28 * k := by omega
    exact (Nat.mul_le_mul_left (4 * q) h1).trans room
  obtain ⟨r2L, r2R, hr2Li, hr2Ri, hr2free, hr2edge⟩ := reserve_rects hq large Bdst hdst L2 R2 r2_room
  let L3 := L2 ∪ univ.image (fun z : Fin (2 * k) × Bool => r2L z.1 z.2)
  let R3 := R2 ∪ univ.image (fun z : Fin (2 * k) × Bool => r2R z.1 z.2)
  have hL3 : L3.card ≤ L.card + 10 * k := by
    refine (card_union_le _ _).trans ?_
    have hci : (univ.image (fun z : Fin (2 * k) × Bool => r2L z.1 z.2)).card ≤ 4 * k := by
      refine card_image_le.trans ?_; simp; omega
    omega
  have hR3 : R3.card ≤ R.card + 10 * k := by
    refine (card_union_le _ _).trans ?_
    have hci : (univ.image (fun z : Fin (2 * k) × Bool => r2R z.1 z.2)).card ≤ 4 * k := by
      refine card_image_le.trans ?_; simp; omega
    omega
  have p_room : 4 * q * (L3.card + R3.card + 2 * (4 * k)) ≤ n := by
    have h1 : L3.card + R3.card + 2 * (4 * k) ≤ L.card + R.card + 28 * k := by omega
    exact (Nat.mul_le_mul_left (4 * q) h1).trans room
  obtain ⟨pL, pR, G, hGne, hGcard, hpfree, hpedge⟩ := sender_labels hq hn Bsrc hsrc L3 R3 p_room
  let mapF (f1 : Fin (2 * k) → Bool → Fin n) (fY : Fin k → Bool → Fin n)
      (f2 : Fin (2 * k) → Bool → Fin n) (fp : (Fin 4 × Fin k) ↪ Fin n) : GroupBankPort k → Fin n :=
    fun ⟨x, s⟩ =>
      if h1 : s.val < 4 then
        let pr := fin4ToPair ⟨s.val, h1⟩
        f1 (finProdFinEquiv (pr.1, x)) pr.2
      else if h2 : s.val < 6 then
        fp (⟨s.val - 4, by omega⟩, x)
      else if h3 : s.val < 8 then
        fY x (decide (s.val = 7))
      else if h4 : s.val < 10 then
        fp (⟨s.val - 6, by omega⟩, x)
      else
        let pr := fin4ToPair ⟨s.val - 10, by omega⟩
        f2 (finProdFinEquiv (pr.1, x)) pr.2
  have mapInj (f1 : Fin (2 * k) → Bool → Fin n) (fY : Fin k → Bool → Fin n)
      (f2 : Fin (2 * k) → Bool → Fin n) (fp : (Fin 4 × Fin k) ↪ Fin n)
      (h1i : Function.Injective (fun z : Fin (2 * k) × Bool => f1 z.1 z.2))
      (hYi : Function.Injective (fun z : Fin k × Bool => fY z.1 z.2))
      (h2i : Function.Injective (fun z : Fin (2 * k) × Bool => f2 z.1 z.2))
      (disj1Y : ∀ a b c d, f1 a b ≠ fY c d)
      (disj12 : ∀ a b c d, f1 a b ≠ f2 c d)
      (disj1p : ∀ a b c d, f1 a b ≠ fp (c, d))
      (disjY2 : ∀ a b c d, fY a b ≠ f2 c d)
      (disjYp : ∀ a b c d, fY a b ≠ fp (c, d))
      (disj2p : ∀ a b c d, f2 a b ≠ fp (c, d)) :
      Function.Injective (mapF f1 fY f2 fp) := by
    rintro ⟨x1, s1⟩ ⟨x2, s2⟩ huv
    have htag1 : ∀ (x : Fin k) (s : Fin 14),
        (s.val < 4 → ∃ a b, mapF f1 fY f2 fp (x, s) = f1 a b) ∧
        (4 ≤ s.val ∧ s.val < 6 → ∃ c, c.val < 2 ∧ mapF f1 fY f2 fp (x, s) = fp (c, x)) ∧
        (6 ≤ s.val ∧ s.val < 8 → ∃ b, mapF f1 fY f2 fp (x, s) = fY x b) ∧
        (8 ≤ s.val ∧ s.val < 10 → ∃ c, 2 ≤ c.val ∧ mapF f1 fY f2 fp (x, s) = fp (c, x)) ∧
        (10 ≤ s.val → ∃ a b, mapF f1 fY f2 fp (x, s) = f2 a b) := by
      intro x s
      refine ⟨fun hs => ⟨finProdFinEquiv ((fin4ToPair ⟨s.val, hs⟩).1, x), (fin4ToPair ⟨s.val, hs⟩).2, by simp [mapF, hs]⟩,
        fun ⟨h4, h6⟩ => ⟨⟨s.val - 4, by omega⟩, by dsimp; omega, by simp [mapF, show ¬ s.val < 4 by omega, h6]⟩,
        fun ⟨h6, h8⟩ => ⟨decide (s.val = 7), by simp [mapF, show ¬ s.val < 4 by omega, show ¬ s.val < 6 by omega, h8]⟩,
        fun ⟨h8, h10⟩ => ⟨⟨s.val - 6, by omega⟩, by dsimp; omega, by simp [mapF, show ¬ s.val < 4 by omega, show ¬ s.val < 6 by omega, show ¬ s.val < 8 by omega, h10]⟩,
        fun h10 => ⟨finProdFinEquiv ((fin4ToPair ⟨s.val - 10, by omega⟩).1, x), (fin4ToPair ⟨s.val - 10, by omega⟩).2,
          by simp [mapF, show ¬ s.val < 4 by omega, show ¬ s.val < 6 by omega, show ¬ s.val < 8 by omega, show ¬ s.val < 10 by omega]⟩⟩
    by_cases a1 : s1.val < 4
    · by_cases a2 : s2.val < 4
      · simp only [mapF, a1, a2, dite_true] at huv
        have h := @h1i (_, _) (_, _) huv
        have h12 : ((fin4ToPair ⟨s1.val, a1⟩).1, x1) = ((fin4ToPair ⟨s2.val, a2⟩).1, x2) :=
          finProdFinEquiv.injective (Prod.ext_iff.mp h).1
        have hp : fin4ToPair ⟨s1.val, a1⟩ = fin4ToPair ⟨s2.val, a2⟩ :=
          Prod.ext (Prod.ext_iff.mp h12).1 (Prod.ext_iff.mp h).2
        have hx : x1 = x2 := (Prod.ext_iff.mp h12).2
        have hv : (⟨s1.val, a1⟩ : Fin 4).val = (⟨s2.val, a2⟩ : Fin 4).val := congrArg Fin.val (fin4ToPair_inj hp)
        exact Prod.ext hx (Fin.ext hv)
      · obtain ⟨u, v, hu⟩ := (htag1 x1 s1).1 a1
        rw [hu] at huv
        by_cases b2 : s2.val < 6
        · obtain ⟨c, _, hv⟩ := (htag1 x2 s2).2.1 ⟨by omega, b2⟩; rw [hv] at huv; exact (disj1p _ _ _ _ huv).elim
        · by_cases c2 : s2.val < 8
          · obtain ⟨b, hv⟩ := (htag1 x2 s2).2.2.1 ⟨by omega, c2⟩; rw [hv] at huv; exact (disj1Y _ _ _ _ huv).elim
          · by_cases d2 : s2.val < 10
            · obtain ⟨c, _, hv⟩ := (htag1 x2 s2).2.2.2.1 ⟨by omega, d2⟩; rw [hv] at huv; exact (disj1p _ _ _ _ huv).elim
            · obtain ⟨a', b', hv⟩ := (htag1 x2 s2).2.2.2.2 (by omega); rw [hv] at huv; exact (disj12 _ _ _ _ huv).elim
    · by_cases b1 : s1.val < 6
      · by_cases a2 : s2.val < 4
        · obtain ⟨c, _, hu⟩ := (htag1 x1 s1).2.1 ⟨by omega, b1⟩
          obtain ⟨a', b', hv⟩ := (htag1 x2 s2).1 a2
          rw [hu, hv] at huv; exact (disj1p _ _ _ _ huv.symm).elim
        · by_cases b2 : s2.val < 6
          · simp only [mapF, a1, a2, b1, b2, dite_false, dite_true] at huv
            have h := fp.injective huv
            exact Prod.ext (Prod.ext_iff.mp h).2 (Fin.ext (by
              have heq := congrArg Fin.val (Prod.ext_iff.mp h).1
              dsimp only at heq ⊢
              omega))
          · by_cases c2 : s2.val < 8
            · obtain ⟨c, _, hu⟩ := (htag1 x1 s1).2.1 ⟨by omega, b1⟩
              obtain ⟨b, hv⟩ := (htag1 x2 s2).2.2.1 ⟨by omega, c2⟩
              rw [hu, hv] at huv; exact (disjYp _ _ _ _ huv.symm).elim
            · by_cases d2 : s2.val < 10
              · obtain ⟨c, hc, hu⟩ := (htag1 x1 s1).2.1 ⟨by omega, b1⟩
                obtain ⟨c', hc', hv⟩ := (htag1 x2 s2).2.2.2.1 ⟨by omega, d2⟩
                rw [hu, hv] at huv
                have heq := congrArg Fin.val (Prod.ext_iff.mp (fp.injective huv)).1
                dsimp only at heq
                omega
              · obtain ⟨c, _, hu⟩ := (htag1 x1 s1).2.1 ⟨by omega, b1⟩
                obtain ⟨a', b', hv⟩ := (htag1 x2 s2).2.2.2.2 (by omega)
                rw [hu, hv] at huv; exact (disj2p _ _ _ _ huv.symm).elim
      · by_cases c1 : s1.val < 8
        · by_cases a2 : s2.val < 4
          · obtain ⟨b, hu⟩ := (htag1 x1 s1).2.2.1 ⟨by omega, c1⟩
            obtain ⟨a', b', hv⟩ := (htag1 x2 s2).1 a2
            rw [hu, hv] at huv; exact (disj1Y _ _ _ _ huv.symm).elim
          · by_cases b2 : s2.val < 6
            · obtain ⟨b, hu⟩ := (htag1 x1 s1).2.2.1 ⟨by omega, c1⟩
              obtain ⟨c, _, hv⟩ := (htag1 x2 s2).2.1 ⟨by omega, b2⟩
              rw [hu, hv] at huv; exact (disjYp _ _ _ _ huv).elim
            · by_cases c2 : s2.val < 8
              · simp only [mapF, a1, a2, b1, b2, c1, c2, dite_false, dite_true] at huv
                have h := @hYi (_, _) (_, _) huv
                have hb := (Prod.ext_iff.mp h).2
                have hs : s1 = s2 := by
                  have h1 : s1.val = 6 ∨ s1.val = 7 := by omega
                  have h2 : s2.val = 6 ∨ s2.val = 7 := by omega
                  rcases h1 with ha | ha <;> rcases h2 with hb' | hb' <;> simp_all [Fin.ext_iff]
                exact Prod.ext (Prod.ext_iff.mp h).1 hs
              · by_cases d2 : s2.val < 10
                · obtain ⟨b, hu⟩ := (htag1 x1 s1).2.2.1 ⟨by omega, c1⟩
                  obtain ⟨c, _, hv⟩ := (htag1 x2 s2).2.2.2.1 ⟨by omega, d2⟩
                  rw [hu, hv] at huv; exact (disjYp _ _ _ _ huv).elim
                · obtain ⟨b, hu⟩ := (htag1 x1 s1).2.2.1 ⟨by omega, c1⟩
                  obtain ⟨a', b', hv⟩ := (htag1 x2 s2).2.2.2.2 (by omega)
                  rw [hu, hv] at huv; exact (disjY2 _ _ _ _ huv).elim
        · by_cases d1 : s1.val < 10
          · by_cases a2 : s2.val < 4
            · obtain ⟨c, _, hu⟩ := (htag1 x1 s1).2.2.2.1 ⟨by omega, d1⟩
              obtain ⟨a', b', hv⟩ := (htag1 x2 s2).1 a2
              rw [hu, hv] at huv; exact (disj1p _ _ _ _ huv.symm).elim
            · by_cases b2 : s2.val < 6
              · obtain ⟨c, hc, hu⟩ := (htag1 x1 s1).2.2.2.1 ⟨by omega, d1⟩
                obtain ⟨c', hc', hv⟩ := (htag1 x2 s2).2.1 ⟨by omega, b2⟩
                rw [hu, hv] at huv
                have heq := congrArg Fin.val (Prod.ext_iff.mp (fp.injective huv)).1
                dsimp only at heq
                omega
              · by_cases c2 : s2.val < 8
                · obtain ⟨c, _, hu⟩ := (htag1 x1 s1).2.2.2.1 ⟨by omega, d1⟩
                  obtain ⟨b, hv⟩ := (htag1 x2 s2).2.2.1 ⟨by omega, c2⟩
                  rw [hu, hv] at huv; exact (disjYp _ _ _ _ huv.symm).elim
                · by_cases d2 : s2.val < 10
                  · simp only [mapF, a1, a2, b1, b2, c1, c2, d1, d2, dite_false, dite_true] at huv
                    have h := fp.injective huv
                    exact Prod.ext (Prod.ext_iff.mp h).2 (Fin.ext (by
                      have heq := congrArg Fin.val (Prod.ext_iff.mp h).1
                      dsimp only at heq ⊢
                      omega))
                  · obtain ⟨c, _, hu⟩ := (htag1 x1 s1).2.2.2.1 ⟨by omega, d1⟩
                    obtain ⟨a', b', hv⟩ := (htag1 x2 s2).2.2.2.2 (by omega)
                    rw [hu, hv] at huv; exact (disj2p _ _ _ _ huv.symm).elim
          · by_cases a2 : s2.val < 4
            · obtain ⟨a', b', hu⟩ := (htag1 x1 s1).2.2.2.2 (by omega)
              obtain ⟨a'', b'', hv⟩ := (htag1 x2 s2).1 a2
              rw [hu, hv] at huv; exact (disj12 _ _ _ _ huv.symm).elim
            · by_cases b2 : s2.val < 6
              · obtain ⟨a', b', hu⟩ := (htag1 x1 s1).2.2.2.2 (by omega)
                obtain ⟨c, _, hv⟩ := (htag1 x2 s2).2.1 ⟨by omega, b2⟩
                rw [hu, hv] at huv; exact (disj2p _ _ _ _ huv).elim
              · by_cases c2 : s2.val < 8
                · obtain ⟨a', b', hu⟩ := (htag1 x1 s1).2.2.2.2 (by omega)
                  obtain ⟨b, hv⟩ := (htag1 x2 s2).2.2.1 ⟨by omega, c2⟩
                  rw [hu, hv] at huv; exact (disjY2 _ _ _ _ huv.symm).elim
                · by_cases d2 : s2.val < 10
                  · obtain ⟨a', b', hu⟩ := (htag1 x1 s1).2.2.2.2 (by omega)
                    obtain ⟨c, _, hv⟩ := (htag1 x2 s2).2.2.2.1 ⟨by omega, d2⟩
                    rw [hu, hv] at huv; exact (disj2p _ _ _ _ huv).elim
                  · simp only [mapF, a1, a2, b1, b2, c1, c2, d1, d2, dite_false] at huv
                    have h := @h2i (_, _) (_, _) huv
                    have h12 : ((fin4ToPair ⟨s1.val - 10, by omega⟩).1, x1) = ((fin4ToPair ⟨s2.val - 10, by omega⟩).1, x2) :=
                      finProdFinEquiv.injective (Prod.ext_iff.mp h).1
                    have hp : fin4ToPair ⟨s1.val - 10, by omega⟩ = fin4ToPair ⟨s2.val - 10, by omega⟩ :=
                      Prod.ext (Prod.ext_iff.mp h12).1 (Prod.ext_iff.mp h).2
                    have hx : x1 = x2 := (Prod.ext_iff.mp h12).2
                    have hs : s1 = s2 := Fin.ext (by have heq := congrArg Fin.val (fin4ToPair_inj hp); dsimp only at heq ⊢; omega)
                    exact Prod.ext hx hs
  have embL_inj : Function.Injective (mapF r1L rYL r2L pL) := by
    apply mapInj _ _ _ _ hr1Li hrYLi hr2Li
    · intro a b c d heq
      exact (hrYfree c d).1 (mem_union_right _ (mem_image.mpr ⟨(a, b), mem_univ _, heq⟩))
    · intro a b c d heq
      exact (hr2free c d).1 (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(a, b), mem_univ _, heq⟩)))
    · intro a b c d heq
      exact (hpfree c d).1 (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(a, b), mem_univ _, heq⟩))))
    · intro a b c d heq
      exact (hr2free c d).1 (mem_union_right _ (mem_image.mpr ⟨(a, b), mem_univ _, heq⟩))
    · intro a b c d heq
      exact (hpfree c d).1 (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(a, b), mem_univ _, heq⟩)))
    · intro a b c d heq
      exact (hpfree c d).1 (mem_union_right _ (mem_image.mpr ⟨(a, b), mem_univ _, heq⟩))
  have embR_inj : Function.Injective (mapF r1R rYR r2R pR) := by
    apply mapInj _ _ _ _ hr1Ri hrYRi hr2Ri
    · intro a b c d heq
      exact (hrYfree c d).2 (mem_union_right _ (mem_image.mpr ⟨(a, b), mem_univ _, heq⟩))
    · intro a b c d heq
      exact (hr2free c d).2 (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(a, b), mem_univ _, heq⟩)))
    · intro a b c d heq
      exact (hpfree c d).2 (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(a, b), mem_univ _, heq⟩))))
    · intro a b c d heq
      exact (hr2free c d).2 (mem_union_right _ (mem_image.mpr ⟨(a, b), mem_univ _, heq⟩))
    · intro a b c d heq
      exact (hpfree c d).2 (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(a, b), mem_univ _, heq⟩)))
    · intro a b c d heq
      exact (hpfree c d).2 (mem_union_right _ (mem_image.mpr ⟨(a, b), mem_univ _, heq⟩))
  let embL : GroupBankPort k ↪ Fin n := ⟨mapF r1L rYL r2L pL, embL_inj⟩
  let embR : GroupBankPort k ↪ Fin n := ⟨mapF r1R rYR r2R pR, embR_inj⟩
  refine ⟨G, embL, embR, hGne, hGcard, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, s⟩
    dsimp [embL, embR, mapF]
    split_ifs
    · exact hr1free _ _
    · exact ⟨fun h => (hpfree _ _).1 (mem_union_left _ (mem_union_left _ (mem_union_left _ h))),
             fun h => (hpfree _ _).2 (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))⟩
    · exact ⟨fun h => (hrYfree _ _).1 (mem_union_left _ h), fun h => (hrYfree _ _).2 (mem_union_left _ h)⟩
    · exact ⟨fun h => (hpfree _ _).1 (mem_union_left _ (mem_union_left _ (mem_union_left _ h))),
             fun h => (hpfree _ _).2 (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))⟩
    · exact ⟨fun h => (hr2free _ _).1 (mem_union_left _ (mem_union_left _ h)),
             fun h => (hr2free _ _).2 (mem_union_left _ (mem_union_left _ h))⟩
  · intro x p q' hpq
    dsimp [embL, embR, mapF, gbSw1]
    simp only [p.isLt, q'.isLt, dite_true]
    have hfst : (fin4ToPair p).1 = (fin4ToPair q').1 := Fin.ext hpq
    have eqidx : finProdFinEquiv ((fin4ToPair ⟨p.val, p.isLt⟩).1, x) =
        finProdFinEquiv ((fin4ToPair ⟨q'.val, q'.isLt⟩).1, x) :=
      congrArg (fun a => finProdFinEquiv (a, x)) hfst
    rw [eqidx]
    exact hr1edge _ _ _
  · intro j c c'
    dsimp [embL, embR, mapF, gbSwY]
    have h6c : ¬ (6 + c.val < 4) := by omega
    have h6c2 : ¬ (6 + c.val < 6) := by omega
    have h6c3 : 6 + c.val < 8 := by omega
    have h6c' : ¬ (6 + c'.val < 4) := by omega
    have h6c'2 : ¬ (6 + c'.val < 6) := by omega
    have h6c'3 : 6 + c'.val < 8 := by omega
    simp only [h6c, h6c2, h6c3, h6c', h6c'2, h6c'3, dite_false, dite_true]
    exact hrYedge j _ _
  · intro x p q' hpq
    dsimp [embL, embR, mapF, gbSw2]
    have h10p1 : ¬ (10 + p.val < 4) := by omega
    have h10p2 : ¬ (10 + p.val < 6) := by omega
    have h10p3 : ¬ (10 + p.val < 8) := by omega
    have h10p4 : ¬ (10 + p.val < 10) := by omega
    have h10q1 : ¬ (10 + q'.val < 4) := by omega
    have h10q2 : ¬ (10 + q'.val < 6) := by omega
    have h10q3 : ¬ (10 + q'.val < 8) := by omega
    have h10q4 : ¬ (10 + q'.val < 10) := by omega
    simp only [h10p1, h10p2, h10p3, h10p4, h10q1, h10q2, h10q3, h10q4, dite_false]
    have hfst : (fin4ToPair ⟨10 + p.val - 10, by omega⟩).1 =
        (fin4ToPair ⟨10 + q'.val - 10, by omega⟩).1 := by
      apply Fin.ext; dsimp [fin4ToPair]; omega
    have eqidx : finProdFinEquiv ((fin4ToPair ⟨10 + p.val - 10, by omega⟩).1, x) =
        finProdFinEquiv ((fin4ToPair ⟨10 + q'.val - 10, by omega⟩).1, x) :=
      congrArg (fun a => finProdFinEquiv (a, x)) hfst
    rw [eqidx]
    exact hr2edge _ _ _
  · intro π hπ x c
    constructor
    · dsimp [embL, embR, mapF, gbPerm1]
      have h4a : ¬ (4 + c.val < 4) := by omega
      have h4b : 4 + c.val < 6 := by omega
      simp only [h4a, h4b, dite_false, dite_true]
      have h := hpedge π hπ ⟨4 + c.val - 4, by omega⟩ x
      have hlt : (⟨4 + c.val - 4, by omega⟩ : Fin 4).val < 2 := by dsimp; omega
      simp only [hlt, ite_true] at h
      exact h
    · dsimp [embL, embR, mapF, gbPerm2]
      have h8a : ¬ (8 + c.val < 4) := by omega
      have h8b : ¬ (8 + c.val < 6) := by omega
      have h8c : ¬ (8 + c.val < 8) := by omega
      have h8d : 8 + c.val < 10 := by omega
      simp only [h8a, h8b, h8c, h8d, dite_false, dite_true]
      have h := hpedge π hπ ⟨8 + c.val - 6, by omega⟩ (π x)
      have hnot : ¬ (⟨8 + c.val - 6, by omega⟩ : Fin 4).val < 2 := by dsimp; omega
      simp only [hnot, ite_false, Equiv.symm_apply_apply] at h
      have hidx : (⟨8 + c.val - 6, by omega⟩ : Fin 4) = ⟨c.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      simpa [hidx] using h

lemma pack_groups {n q k r : ℕ} (hq : 0 < q) (hn : 0 < n) (large : 512 * q * q ≤ n)
    (bank : Fin n × Fin n → Fin q)
    (dense : ∀ j, n * n ≤ (2 * q) * (univ.filter (fun e => bank e = j)).card)
    (src dst : Fin r → Fin q)
    (L R : Finset (Fin n)) (room : 4 * q * (L.card + R.card + 28 * r * k) ≤ n) :
    ∃ (G : Fin r → Finset (Equiv.Perm (Fin k)))
      (embL embR : (Fin r × GroupBankPort k) ↪ Fin n),
      (∀ i, G i ≠ ∅ ∧ k.factorial ≤ (4 * q) ^ (8 * k) * (G i).card) ∧
      (∀ u, embL u ∉ L ∧ embR u ∉ R) ∧
      (∀ i x p q', p.val / 2 = q'.val / 2 →
        bank (embL (i, gbSw1 x p), embR (i, gbSw1 x q')) = dst i) ∧
      (∀ i j c c',
        bank (embL (i, gbSwY j c), embR (i, gbSwY j c')) = dst i) ∧
      (∀ i x p q', p.val / 2 = q'.val / 2 →
        bank (embL (i, gbSw2 x p), embR (i, gbSw2 x q')) = dst i) ∧
      (∀ i, ∀ π ∈ G i, ∀ x c,
        bank (embL (i, gbPerm1 x c), embR (i, gbPerm1 (π x) c)) = src i ∧
        bank (embL (i, gbPerm2 (π x) c), embR (i, gbPerm2 x c)) = src i) := by
  classical
  induction r with
  | zero =>
    exact ⟨fun i => i.elim0,
      ⟨fun u => u.1.elim0, fun u => u.1.elim0⟩,
      ⟨fun u => u.1.elim0, fun u => u.1.elim0⟩,
      fun i => i.elim0, fun u => u.1.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ r ih =>
    have roomPrev : 4 * q * (L.card + R.card + 28 * r * k) ≤ n := by
      have h1 : 28 * r * k ≤ 28 * (r + 1) * k := by nlinarith
      exact (Nat.mul_le_mul_left (4 * q) (by omega)).trans room
    obtain ⟨Gp, eLp, eRp, hGp, hfp, hs1p, hsYp, hs2p, hpp⟩ :=
      ih (fun i => src i.castSucc) (fun i => dst i.castSucc) roomPrev
    let Lcur := L ∪ univ.image eLp
    let Rcur := R ∪ univ.image eRp
    have hLcur : Lcur.card ≤ L.card + 14 * r * k := by
      refine (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans ?_) _)
      simp [Fintype.card_prod]; ring_nf; exact le_rfl
    have hRcur : Rcur.card ≤ R.card + 14 * r * k := by
      refine (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans ?_) _)
      simp [Fintype.card_prod]; ring_nf; exact le_rfl
    have roomLast : 4 * q * (Lcur.card + Rcur.card + 28 * k) ≤ n := by
      have h1 : Lcur.card + Rcur.card + 28 * k ≤ L.card + R.card + 28 * (r + 1) * k := by
        calc Lcur.card + Rcur.card + 28 * k
            ≤ (L.card + 14 * r * k) + (R.card + 14 * r * k) + 28 * k := by omega
          _ = L.card + R.card + 28 * (r + 1) * k := by ring
      exact (Nat.mul_le_mul_left (4 * q) h1).trans room
    let Bsrc := univ.filter (fun e : Fin n × Fin n => bank e = src (Fin.last r))
    let Bdst := univ.filter (fun e : Fin n × Fin n => bank e = dst (Fin.last r))
    obtain ⟨Gl, eLl, eRl, hGlne, hGlcard, hfl, hs1l, hsYl, hs2l, hpl⟩ :=
      reserve_one_group hq hn large Bsrc Bdst (dense _) (dense _) Lcur Rcur roomLast
    let comb (ep : (Fin r × GroupBankPort k) ↪ Fin n) (el : GroupBankPort k ↪ Fin n) :
        Fin (r + 1) × GroupBankPort k → Fin n := fun z =>
      Fin.lastCases (el z.2) (fun i => ep (i, z.2)) z.1
    have combInj (ep : (Fin r × GroupBankPort k) ↪ Fin n) (el : GroupBankPort k ↪ Fin n)
        (hfresh : ∀ u v, el u ≠ ep v) : Function.Injective (comb ep el) := by
      rintro ⟨i, u⟩ ⟨j, v⟩ h
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => exact Prod.ext rfl (el.injective (by simpa [comb] using h))
        | cast j => exact (hfresh u (j, v) (by simpa [comb] using h)).elim
      | cast i =>
        cases j using Fin.lastCases with
        | last => exact (hfresh v (i, u) (by simpa [comb] using h.symm)).elim
        | cast j =>
          dsimp only [comb] at h
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at h
          have h0 : (i, u) = (j, v) := ep.injective h
          rcases Prod.ext_iff.mp h0 with ⟨rfl, rfl⟩
          rfl
    let eL : (Fin (r + 1) × GroupBankPort k) ↪ Fin n :=
      ⟨comb eLp eLl, combInj eLp eLl fun u v eq => (hfl u).1 (mem_union_right _ (mem_image.mpr ⟨v, mem_univ _, eq.symm⟩))⟩
    let eR : (Fin (r + 1) × GroupBankPort k) ↪ Fin n :=
      ⟨comb eRp eRl, combInj eRp eRl fun u v eq => (hfl u).2 (mem_union_right _ (mem_image.mpr ⟨v, mem_univ _, eq.symm⟩))⟩
    let G : Fin (r + 1) → Finset (Equiv.Perm (Fin k)) := Fin.lastCases Gl Gp
    refine ⟨G, eL, eR, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; cases i using Fin.lastCases with
      | last => simpa [G] using And.intro hGlne hGlcard
      | cast i => simpa [G] using hGp i
    · rintro ⟨i, u⟩; cases i using Fin.lastCases with
      | last =>
        simpa [eL, eR, comb] using And.intro
          (fun h => (hfl u).1 (mem_union_left _ h)) (fun h => (hfl u).2 (mem_union_left _ h))
      | cast i => simpa [eL, eR, comb] using hfp (i, u)
    · intro i x p q' hpq; cases i using Fin.lastCases with
      | last => simpa [eL, eR, comb] using (mem_filter.mp (hs1l x p q' hpq)).2
      | cast i => simpa [eL, eR, comb] using hs1p i x p q' hpq
    · intro i j c c'; cases i using Fin.lastCases with
      | last => simpa [eL, eR, comb] using (mem_filter.mp (hsYl j c c')).2
      | cast i => simpa [eL, eR, comb] using hsYp i j c c'
    · intro i x p q' hpq; cases i using Fin.lastCases with
      | last => simpa [eL, eR, comb] using (mem_filter.mp (hs2l x p q' hpq)).2
      | cast i => simpa [eL, eR, comb] using hs2p i x p q' hpq
    · intro i π hπ x c; cases i using Fin.lastCases with
      | last =>
        have h := hpl π (by simpa [G] using hπ) x c
        simpa [eL, eR, comb] using And.intro (mem_filter.mp h.1).2 (mem_filter.mp h.2).2
      | cast i =>
        have h := hpp i π (by simpa [G] using hπ) x c
        simpa [eL, eR, comb] using h

abbrev Port (g k padLen : ℕ) := Fin (30 * (g * k) + 10 + 2 * padLen)

lemma card_port (g k padLen : ℕ) :
    Fintype.card (Port g k padLen) = 30 * (g * k) + 10 + 2 * padLen :=
  Fintype.card_fin _

def pTerm {g k padLen : ℕ} : Fin 4 → Port g k padLen
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨4 + 14 * (g * k), by omega⟩
  | 2 => ⟨1, by omega⟩
  | 3 => ⟨5 + 14 * (g * k), by omega⟩

def pExit {g k padLen : ℕ} (b : Bool) : Port g k padLen :=
  ⟨2 + b.toNat, by cases b <;> simp <;> omega⟩

def pBank {g k padLen : ℕ} (i : Fin g) (x : Fin k) (s : Fin 14) : Port g k padLen :=
  let t := finProdFinEquiv (i, x)
  ⟨4 + 14 * t.val + s.val, by have := t.isLt; have := s.isLt; omega⟩

def pSw1 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (p : Fin 4) : Port g k padLen :=
  pBank i x ⟨p.val, by omega⟩

def pPerm1 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (c : Fin 2) : Port g k padLen :=
  pBank i x ⟨4 + c.val, by omega⟩

def pSwY {g k padLen : ℕ} (i : Fin g) (j : Fin k) (c : Fin 2) : Port g k padLen :=
  pBank i j ⟨6 + c.val, by omega⟩

def pPerm2 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (c : Fin 2) : Port g k padLen :=
  pBank i x ⟨8 + c.val, by omega⟩

def pSw2 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (p : Fin 4) : Port g k padLen :=
  pBank i x ⟨10 + p.val, by omega⟩

def pCap {g k padLen : ℕ} : Port g k padLen :=
  ⟨6 + 14 * (g * k), by omega⟩

def pBypass {g k padLen : ℕ} (t : Fin (g * k)) (b : Fin 3) (c : Fin 2) : Port g k padLen :=
  ⟨7 + 14 * (g * k) + 6 * t.val + 2 * b.val + c.val, by
    have := t.isLt; have := b.isLt; have := c.isLt; omega⟩

def pTail {g k padLen : ℕ} (u : Fin (10 * (g * k) + 3)) : Port g k padLen :=
  ⟨7 + 20 * (g * k) + u.val, by have := u.isLt; omega⟩

def pPad {g k padLen : ℕ} (b : Bool) (j : Fin padLen) : Port g k padLen :=
  ⟨10 + 30 * (g * k) + 2 * j.val + b.toNat, by have := j.isLt; cases b <;> simp <;> omega⟩

def portTag {g k padLen : ℕ} (v : Port g k padLen) : Fin 11 :=
  if v.val < 2 then 0
  else if v.val < 4 then 1
  else if v.val < 4 + 14 * (g * k) then
    let r := (v.val - 4) % 14
    if r < 4 then 2
    else if r < 6 then 3
    else if r < 8 then 4
    else if r < 10 then 5
    else 6
  else if v.val < 6 + 14 * (g * k) then 0
  else if v.val = 6 + 14 * (g * k) then 8
  else if v.val < 7 + 20 * (g * k) then 7
  else if v.val < 10 + 30 * (g * k) then 9
  else 10

lemma portTag_pTerm {g k padLen : ℕ} (p : Fin 4) : @portTag g k padLen (pTerm p) = 0 := by
  fin_cases p <;> simp only [portTag, pTerm]
  · simp
  · have h1 : ¬ (4 + 14 * (g * k) < 2) := by omega
    have h2 : ¬ (4 + 14 * (g * k) < 4) := by omega
    have h4 : 4 + 14 * (g * k) < 6 + 14 * (g * k) := by omega
    simp [h1, h2, h4]
  · simp
  · have h1 : ¬ (5 + 14 * (g * k) < 2) := by omega
    have h2 : ¬ (5 + 14 * (g * k) < 4) := by omega
    have h3 : ¬ (5 + 14 * (g * k) < 4 + 14 * (g * k)) := by omega
    have h4 : 5 + 14 * (g * k) < 6 + 14 * (g * k) := by omega
    simp [h1, h2, h3, h4]

lemma portTag_pExit {g k padLen : ℕ} (b : Bool) : @portTag g k padLen (pExit b) = 1 := by
  cases b <;> simp [portTag, pExit]

lemma portTag_pBank {g k padLen : ℕ} (i : Fin g) (x : Fin k) (s : Fin 14) :
    @portTag g k padLen (pBank i x s) =
      if s.val < 4 then 2 else if s.val < 6 then 3 else if s.val < 8 then 4 else if s.val < 10 then 5 else 6 := by
  unfold portTag pBank
  dsimp only
  have ht := (finProdFinEquiv (i, x)).isLt
  have hs := s.isLt
  have h1 : ¬ (4 + 14 * (finProdFinEquiv (i, x)).val + s.val < 2) := by omega
  have h2 : ¬ (4 + 14 * (finProdFinEquiv (i, x)).val + s.val < 4) := by omega
  have h3 : 4 + 14 * (finProdFinEquiv (i, x)).val + s.val < 4 + 14 * (g * k) := by nlinarith
  have hmod : (4 + 14 * (finProdFinEquiv (i, x)).val + s.val - 4) % 14 = s.val := by omega
  simp only [h1, h2, h3, hmod, ite_false, ite_true]

lemma portTag_pSw1 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (p : Fin 4) :
    @portTag g k padLen (pSw1 i x p) = 2 := by
  simp [pSw1, portTag_pBank, p.isLt]

lemma portTag_pPerm1 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (c : Fin 2) :
    @portTag g k padLen (pPerm1 i x c) = 3 := by
  rw [pPerm1, portTag_pBank]
  have hc := c.isLt
  simp [show ¬ (4 + c.val < 4) by omega, show 4 + c.val < 6 by omega]

lemma portTag_pSwY {g k padLen : ℕ} (i : Fin g) (j : Fin k) (c : Fin 2) :
    @portTag g k padLen (pSwY i j c) = 4 := by
  rw [pSwY, portTag_pBank]
  have hc := c.isLt
  simp [show ¬ (6 + c.val < 4) by omega, show ¬ (6 + c.val < 6) by omega, show 6 + c.val < 8 by omega]

lemma portTag_pPerm2 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (c : Fin 2) :
    @portTag g k padLen (pPerm2 i x c) = 5 := by
  rw [pPerm2, portTag_pBank]
  have hc := c.isLt
  simp [show ¬ (8 + c.val < 4) by omega, show ¬ (8 + c.val < 6) by omega,
    show ¬ (8 + c.val < 8) by omega, show 8 + c.val < 10 by omega]

lemma portTag_pSw2 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (p : Fin 4) :
    @portTag g k padLen (pSw2 i x p) = 6 := by
  rw [pSw2, portTag_pBank]
  simp [show ¬ (10 + p.val < 4) by omega, show ¬ (10 + p.val < 6) by omega,
    show ¬ (10 + p.val < 8) by omega, show ¬ (10 + p.val < 10) by omega]

lemma portTag_pCap {g k padLen : ℕ} : @portTag g k padLen pCap = 8 := by
  simp only [portTag, pCap]
  have h1 : ¬ (6 + 14 * (g * k) < 2) := by omega
  have h2 : ¬ (6 + 14 * (g * k) < 4) := by omega
  have h3 : ¬ (6 + 14 * (g * k) < 4 + 14 * (g * k)) := by omega
  simp [h1, h2, h3]

lemma portTag_pBypass {g k padLen : ℕ} (t : Fin (g * k)) (b : Fin 3) (c : Fin 2) :
    @portTag g k padLen (pBypass t b c) = 7 := by
  simp only [portTag, pBypass]
  have ht := t.isLt; have hb := b.isLt; have hc := c.isLt
  have h1 : ¬ (7 + 14 * (g * k) + 6 * t.val + 2 * b.val + c.val < 2) := by omega
  have h2 : ¬ (7 + 14 * (g * k) + 6 * t.val + 2 * b.val + c.val < 4) := by omega
  have h3 : ¬ (7 + 14 * (g * k) + 6 * t.val + 2 * b.val + c.val < 4 + 14 * (g * k)) := by omega
  have h4 : ¬ (7 + 14 * (g * k) + 6 * t.val + 2 * b.val + c.val < 6 + 14 * (g * k)) := by omega
  have h5 : ¬ (7 + 14 * (g * k) + 6 * t.val + 2 * b.val + c.val = 6 + 14 * (g * k)) := by omega
  have h6 : 7 + 14 * (g * k) + 6 * t.val + 2 * b.val + c.val < 7 + 20 * (g * k) := by omega
  simp [h1, h2, h3, h4, h5, h6]

lemma portTag_pTail {g k padLen : ℕ} (u : Fin (10 * (g * k) + 3)) :
    @portTag g k padLen (pTail u) = 9 := by
  simp only [portTag, pTail]
  have hu := u.isLt
  have h1 : ¬ (7 + 20 * (g * k) + u.val < 2) := by omega
  have h2 : ¬ (7 + 20 * (g * k) + u.val < 4) := by omega
  have h3 : ¬ (7 + 20 * (g * k) + u.val < 4 + 14 * (g * k)) := by omega
  have h4 : ¬ (7 + 20 * (g * k) + u.val < 6 + 14 * (g * k)) := by omega
  have h5 : ¬ (7 + 20 * (g * k) + u.val = 6 + 14 * (g * k)) := by omega
  have h6 : ¬ (7 + 20 * (g * k) + u.val < 7 + 20 * (g * k)) := by omega
  have h7 : 7 + 20 * (g * k) + u.val < 10 + 30 * (g * k) := by omega
  simp [h1, h2, h3, h4, h5, h6, h7]

lemma portTag_pPad {g k padLen : ℕ} (b : Bool) (j : Fin padLen) :
    @portTag g k padLen (pPad b j) = 10 := by
  simp only [portTag, pPad]
  have h1 : ¬ (10 + 30 * (g * k) + 2 * j.val + b.toNat < 2) := by omega
  have h2 : ¬ (10 + 30 * (g * k) + 2 * j.val + b.toNat < 4) := by omega
  have h3 : ¬ (10 + 30 * (g * k) + 2 * j.val + b.toNat < 4 + 14 * (g * k)) := by omega
  have h4 : ¬ (10 + 30 * (g * k) + 2 * j.val + b.toNat < 6 + 14 * (g * k)) := by omega
  have h5 : ¬ (10 + 30 * (g * k) + 2 * j.val + b.toNat = 6 + 14 * (g * k)) := by omega
  have h6 : ¬ (10 + 30 * (g * k) + 2 * j.val + b.toNat < 7 + 20 * (g * k)) := by omega
  have h7 : ¬ (10 + 30 * (g * k) + 2 * j.val + b.toNat < 10 + 30 * (g * k)) := by omega
  simp [h1, h2, h3, h4, h5, h6, h7]

lemma pTerm_inj {g k padLen : ℕ} : Function.Injective (@pTerm g k padLen) := by
  intro a b h
  have hv := congrArg Fin.val h
  fin_cases a <;> fin_cases b <;> simp [pTerm] at hv ⊢ <;> omega

lemma pExit_inj {g k padLen : ℕ} : Function.Injective (@pExit g k padLen) := by
  intro a b h
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp [pExit] at hv ⊢

lemma pBank_inj {g k padLen : ℕ} {i i' : Fin g} {x x' : Fin k} {s s' : Fin 14} :
    (@pBank g k padLen i x s = pBank i' x' s') ↔ i = i' ∧ x = x' ∧ s = s' := by
  constructor
  · intro h
    have hv : 4 + 14 * (finProdFinEquiv (i, x)).val + s.val =
        4 + 14 * (finProdFinEquiv (i', x')).val + s'.val := by simpa [pBank] using congrArg Fin.val h
    have hs := s.isLt; have hs' := s'.isLt
    have ht : finProdFinEquiv (i, x) = finProdFinEquiv (i', x') := Fin.ext (by omega)
    have hix := finProdFinEquiv.injective ht
    exact ⟨(Prod.ext_iff.mp hix).1, (Prod.ext_iff.mp hix).2, Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma pSw1_inj {g k padLen : ℕ} {i i' : Fin g} {x x' : Fin k} {p p' : Fin 4} :
    (@pSw1 g k padLen i x p = pSw1 i' x' p') ↔ i = i' ∧ x = x' ∧ p = p' := by
  dsimp only [pSw1]
  rw [pBank_inj]
  constructor
  · rintro ⟨hi, hx, hp⟩; refine ⟨hi, hx, Fin.ext ?_⟩; have := congrArg Fin.val hp; dsimp at this; omega
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

lemma pPerm1_inj {g k padLen : ℕ} {i i' : Fin g} {x x' : Fin k} {c c' : Fin 2} :
    (@pPerm1 g k padLen i x c = pPerm1 i' x' c') ↔ i = i' ∧ x = x' ∧ c = c' := by
  dsimp only [pPerm1]
  rw [pBank_inj]
  constructor
  · rintro ⟨hi, hx, hc⟩; refine ⟨hi, hx, Fin.ext ?_⟩; have := congrArg Fin.val hc; dsimp at this; omega
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

lemma pSwY_inj {g k padLen : ℕ} {i i' : Fin g} {j j' : Fin k} {c c' : Fin 2} :
    (@pSwY g k padLen i j c = pSwY i' j' c') ↔ i = i' ∧ j = j' ∧ c = c' := by
  dsimp only [pSwY]
  rw [pBank_inj]
  constructor
  · rintro ⟨hi, hj, hc⟩; refine ⟨hi, hj, Fin.ext ?_⟩; have := congrArg Fin.val hc; dsimp at this; omega
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

lemma pPerm2_inj {g k padLen : ℕ} {i i' : Fin g} {x x' : Fin k} {c c' : Fin 2} :
    (@pPerm2 g k padLen i x c = pPerm2 i' x' c') ↔ i = i' ∧ x = x' ∧ c = c' := by
  dsimp only [pPerm2]
  rw [pBank_inj]
  constructor
  · rintro ⟨hi, hx, hc⟩; refine ⟨hi, hx, Fin.ext ?_⟩; have := congrArg Fin.val hc; dsimp at this; omega
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

lemma pSw2_inj {g k padLen : ℕ} {i i' : Fin g} {x x' : Fin k} {p p' : Fin 4} :
    (@pSw2 g k padLen i x p = pSw2 i' x' p') ↔ i = i' ∧ x = x' ∧ p = p' := by
  dsimp only [pSw2]
  rw [pBank_inj]
  constructor
  · rintro ⟨hi, hx, hp⟩; refine ⟨hi, hx, Fin.ext ?_⟩; have := congrArg Fin.val hp; dsimp at this; omega
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

lemma pBypass_inj {g k padLen : ℕ} {t t' : Fin (g * k)} {b b' : Fin 3} {c c' : Fin 2} :
    (@pBypass g k padLen t b c = pBypass t' b' c') ↔ t = t' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have hv : 7 + 14 * (g * k) + 6 * t.val + 2 * b.val + c.val =
        7 + 14 * (g * k) + 6 * t'.val + 2 * b'.val + c'.val := by
      simpa [pBypass] using congrArg Fin.val h
    have hb := b.isLt; have hb' := b'.isLt; have hc := c.isLt; have hc' := c'.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma pTail_inj {g k padLen : ℕ} {u u' : Fin (10 * (g * k) + 3)} :
    (@pTail g k padLen u = pTail u') ↔ u = u' := by
  constructor
  · intro h
    have hv : 7 + 20 * (g * k) + u.val = 7 + 20 * (g * k) + u'.val := by
      simpa [pTail] using congrArg Fin.val h
    exact Fin.ext (by omega)
  · rintro rfl; rfl

lemma pPad_inj {g k padLen : ℕ} {b b' : Bool} {j j' : Fin padLen} :
    (@pPad g k padLen b j = pPad b' j') ↔ b = b' ∧ j = j' := by
  constructor
  · intro h
    have hv : 10 + 30 * (g * k) + 2 * j.val + b.toNat =
        10 + 30 * (g * k) + 2 * j'.val + b'.toNat := by
      simpa [pPad] using congrArg Fin.val h
    cases b <;> cases b' <;> simp at hv ⊢
    · exact Fin.ext (by omega)
    · omega
    · omega
    · exact Fin.ext (by omega)
  · rintro ⟨rfl, rfl⟩; rfl

def swapX (xbit : Bool) (p : Fin 4) : Fin 4 :=
  if xbit then p else ![1, 0, 3, 2] p

lemma swapX_invol (xbit : Bool) (p : Fin 4) : swapX xbit (swapX xbit p) = p := by
  cases xbit <;> fin_cases p <;> rfl

lemma swapX_inj (xbit : Bool) : Function.Injective (swapX xbit) :=
  Function.LeftInverse.injective (swapX_invol xbit)

def swap02 (ybit : Bool) (p : Fin 4) : Fin 4 :=
  if ybit then ![2, 1, 0, 3] p else p

lemma swap02_invol (ybit : Bool) (p : Fin 4) : swap02 ybit (swap02 ybit p) = p := by
  cases ybit <;> fin_cases p <;> rfl

def stepLane (xbit ybit : Bool) (p : Fin 4) : Fin 4 :=
  swapX xbit (swap02 ybit (swapX xbit p))

lemma stepLane_invol (xbit ybit : Bool) (p : Fin 4) :
    stepLane xbit ybit (stepLane xbit ybit p) = p := by
  cases xbit <;> cases ybit <;> fin_cases p <;> rfl

lemma stepLane_inj (xbit ybit : Bool) : Function.Injective (stepLane xbit ybit) :=
  Function.LeftInverse.injective (stepLane_invol xbit ybit)

lemma stepLane_02 (xbit ybit : Bool) (p : Fin 4) :
    stepLane xbit ybit p =
      if xbit && ybit then ![2, 1, 0, 3] p
      else if !xbit && ybit then ![0, 3, 2, 1] p
      else p := by
  cases xbit <;> cases ybit <;> fin_cases p <;> rfl

def gi {g k : ℕ} (t : Fin (g * k)) : Fin g := (finProdFinEquiv.symm t).1
def gx {g k : ℕ} (t : Fin (g * k)) : Fin k := (finProdFinEquiv.symm t).2

lemma gi_gx_inj {g k : ℕ} : Function.Injective (fun t : Fin (g * k) => (gi t, gx t)) := by
  intro a b h
  exact finProdFinEquiv.symm.injective (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

def laneAt {g k : ℕ} (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) : ℕ → Equiv.Perm (Fin 4)
  | 0 => 1
  | t + 1 =>
    if h : t < g * k then
      let s : Fin (g * k) := ⟨t, h⟩
      let xbit := decide (gx s ∈ (z (gi s)).1)
      let ybit := decide (π (gi s) (gx s) ∈ (z (gi s)).2)
      let stepP : Equiv.Perm (Fin 4) :=
        ⟨stepLane xbit ybit, stepLane xbit ybit, stepLane_invol xbit ybit, stepLane_invol xbit ybit⟩
      (laneAt π z t).trans stepP
    else laneAt π z t

lemma laneAt_succ {g k : ℕ} (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) (t : Fin (g * k)) (p : Fin 4) :
    laneAt π z (t.val + 1) p =
      stepLane (decide (gx t ∈ (z (gi t)).1)) (decide (π (gi t) (gx t) ∈ (z (gi t)).2))
        (laneAt π z t.val p) := by
  simp [laneAt, t.isLt]

def hitsAt {g k : ℕ} (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    hitsAt π z t +
      if h : t < g * k then
        let s : Fin (g * k) := ⟨t, h⟩
        if gx s ∈ (z (gi s)).1 ∧ π (gi s) (gx s) ∈ (z (gi s)).2 then 1 else 0
      else 0

lemma laneAt_0_2 {g k : ℕ} (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) (t : ℕ) :
    (laneAt π z t 0 = if hitsAt π z t % 2 = 0 then 0 else 2) ∧
    (laneAt π z t 2 = if hitsAt π z t % 2 = 0 then 2 else 0) := by
  induction t with
  | zero => simp [laneAt, hitsAt]
  | succ t ih =>
    by_cases ht : t < g * k
    · let s : Fin (g * k) := ⟨t, ht⟩
      have hs0 := laneAt_succ π z s 0
      have hs2 := laneAt_succ π z s 2
      change laneAt π z (t + 1) 0 = _ at hs0
      change laneAt π z (t + 1) 2 = _ at hs2
      rw [hs0, hs2, ih.1, ih.2]
      rcases Nat.mod_two_eq_zero_or_one (hitsAt π z t) with hm | hm <;>
      by_cases hx : gx s ∈ (z (gi s)).1 <;> by_cases hy : π (gi s) (gx s) ∈ (z (gi s)).2
      all_goals
        have hsum : hitsAt π z (t + 1) = hitsAt π z t + (if gx s ∈ (z (gi s)).1 ∧ π (gi s) (gx s) ∈ (z (gi s)).2 then 1 else 0) := by
          simp [hitsAt, ht, s]
        rw [hsum]
        simp [hm, hx, hy, stepLane_02]
        try omega
    · simp [laneAt, hitsAt, ht, ih.1, ih.2]

lemma laneAt_3_of_1 {g k : ℕ} (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) (t : ℕ) :
    (laneAt π z t 1 = 1 ∧ laneAt π z t 3 = 3) ∨
    (laneAt π z t 1 = 3 ∧ laneAt π z t 3 = 1) := by
  induction t with
  | zero => simp [laneAt]
  | succ t ih =>
    by_cases ht : t < g * k
    · let s : Fin (g * k) := ⟨t, ht⟩
      have hs1 := laneAt_succ π z s 1
      have hs3 := laneAt_succ π z s 3
      change laneAt π z (t + 1) 1 = _ at hs1
      change laneAt π z (t + 1) 3 = _ at hs3
      rw [hs1, hs3, stepLane_02, stepLane_02]
      rcases ih with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> rw [h1, h3] <;> split_ifs <;> simp
    · simp [laneAt, ht, ih]

lemma hitsAt_total {g k : ℕ} (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) :
    hitsAt π z (g * k) = ∑ i : Fin g, ((z i).1.image (π i) ∩ (z i).2).card := by
  classical
  have hrec (m : ℕ) (hm : m ≤ g * k) :
      hitsAt π z m = ((Finset.univ : Finset (Fin (g * k))).filter
        (fun s => s.val < m ∧ gx s ∈ (z (gi s)).1 ∧ π (gi s) (gx s) ∈ (z (gi s)).2)).card := by
    induction m with
    | zero => simp [hitsAt]
    | succ m ih =>
      have hm0 : m < g * k := by omega
      let s0 : Fin (g * k) := ⟨m, hm0⟩
      rw [hitsAt, ih (by omega)]
      simp only [hm0, dite_true]
      by_cases hcond : gx s0 ∈ (z (gi s0)).1 ∧ π (gi s0) (gx s0) ∈ (z (gi s0)).2
      · have hcond' := hcond; dsimp only [s0] at hcond'
        simp only [hcond', and_self, ite_true]
        have heq : (univ : Finset (Fin (g * k))).filter
            (fun s => s.val < m + 1 ∧ gx s ∈ (z (gi s)).1 ∧ π (gi s) (gx s) ∈ (z (gi s)).2) =
            insert s0 ((univ : Finset (Fin (g * k))).filter
            (fun s => s.val < m ∧ gx s ∈ (z (gi s)).1 ∧ π (gi s) (gx s) ∈ (z (gi s)).2)) := by
          ext s
          simp only [mem_filter, mem_univ, true_and, mem_insert]
          constructor
          · rintro ⟨hlt, h2⟩
            by_cases hs : s.val = m
            · left; exact Fin.ext hs
            · right; exact ⟨by omega, h2⟩
          · rintro (rfl | ⟨hlt, h2⟩)
            · exact ⟨by dsimp [s0]; omega, hcond⟩
            · exact ⟨by omega, h2⟩
        have hnot : s0 ∉ (univ : Finset (Fin (g * k))).filter
            (fun s => s.val < m ∧ gx s ∈ (z (gi s)).1 ∧ π (gi s) (gx s) ∈ (z (gi s)).2) := by
          simp [s0]
        rw [heq, card_insert_of_notMem hnot]
      · have hcond' := hcond; dsimp only [s0] at hcond'
        simp only [hcond', ite_false, add_zero]
        apply congrArg Finset.card
        ext s
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hlt, h2⟩
          exact ⟨by omega, h2⟩
        · rintro ⟨hlt, h2⟩
          have hne : s.val ≠ m := by
            intro eq
            have : s = s0 := Fin.ext eq
            rw [this] at h2
            exact hcond h2
          exact ⟨by omega, h2⟩
  rw [hrec (g * k) le_rfl]
  have h1 : (univ.filter (fun s : Fin (g * k) =>
      s.val < g * k ∧ gx s ∈ (z (gi s)).1 ∧ π (gi s) (gx s) ∈ (z (gi s)).2)).card =
      (univ.filter (fun p : Fin g × Fin k => p.2 ∈ (z p.1).1 ∧ π p.1 p.2 ∈ (z p.1).2)).card := by
    refine card_bij (fun s _ => (gi s, gx s)) ?_ ?_ ?_
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      exact hs.2
    · intro a _ b _ eq
      exact gi_gx_inj eq
    · rintro ⟨i, x⟩ hp
      simp only [mem_filter, mem_univ, true_and] at hp
      refine ⟨finProdFinEquiv (i, x), mem_filter.mpr ⟨mem_univ _, (finProdFinEquiv (i, x)).isLt, ?_⟩, ?_⟩
      · simpa [gi, gx] using hp
      · simp [gi, gx]
  rw [h1]
  have h2 : (univ.filter (fun p : Fin g × Fin k => p.2 ∈ (z p.1).1 ∧ π p.1 p.2 ∈ (z p.1).2)) =
      (univ : Finset (Fin g)).biUnion (fun i =>
        ((univ : Finset (Fin k)).filter (fun x => x ∈ (z i).1 ∧ π i x ∈ (z i).2)).image (fun x => (i, x))) := by
    ext ⟨i, x⟩
    simp
  rw [h2, card_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
    refine card_bij (fun x _ => π i x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      exact mem_inter.mpr ⟨mem_image_of_mem _ hx.1, hx.2⟩
    · intro a _ b _ eq
      exact (π i).injective eq
    · intro y hy
      rcases mem_inter.mp hy with ⟨hy1, hy2⟩
      rcases mem_image.mp hy1 with ⟨x, hx, rfl⟩
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx, hy2⟩, rfl⟩
  · intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    rintro ⟨i, x⟩ ha hb
    simp only [mem_image] at ha hb
    obtain ⟨_, _, h1⟩ := ha
    obtain ⟨_, _, h2⟩ := hb
    exact hab ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)

def absP {g k padLen : ℕ} (i : Fin g) (π : Equiv.Perm (Fin k)) :
    Finset (Port g k padLen × Port g k padLen) :=
  (univ : Finset (Fin k × Fin 2)).image (fun z => (pPerm1 i z.1 z.2, pPerm1 i (π z.1) z.2)) ∪
  (univ : Finset (Fin k × Fin 2)).image (fun z => (pPerm2 i (π z.1) z.2, pPerm2 i z.1 z.2))

lemma absP_card {g k padLen : ℕ} (i : Fin g) (π : Equiv.Perm (Fin k)) :
    (absP (padLen := padLen) i π).card ≤ 4 * k := by
  refine (card_union_le _ _).trans ?_
  have h1 : (((univ : Finset (Fin k × Fin 2)).image
      (fun z => (@pPerm1 g k padLen i z.1 z.2, @pPerm1 g k padLen i (π z.1) z.2))) :
      Finset (Port g k padLen × Port g k padLen)).card ≤ 2 * k := by
    refine card_image_le.trans ?_; simp; omega
  have h2 : (((univ : Finset (Fin k × Fin 2)).image
      (fun z => (@pPerm2 g k padLen i (π z.1) z.2, @pPerm2 g k padLen i z.1 z.2))) :
      Finset (Port g k padLen × Port g k padLen)).card ≤ 2 * k := by
    refine card_image_le.trans ?_; simp; omega
  omega

lemma absP_inj {g k padLen : ℕ} (i : Fin g) :
    Function.Injective (@absP g k padLen i) := by
  intro π₁ π₂ heq
  apply Equiv.ext
  intro x
  have hmem : (pPerm1 i x 0, pPerm1 i (π₁ x) 0) ∈ absP (padLen := padLen) i π₂ := by
    rw [← heq]
    exact mem_union_left _ (mem_image_of_mem _ (mem_univ (x, (0 : Fin 2))))
  rcases mem_union.mp hmem with h1 | h2
  · obtain ⟨w, _, h⟩ := mem_image.mp h1
    have hfst : w.1 = x := (pPerm1_inj.mp (Prod.ext_iff.mp h).1).2.1
    have hsnd : π₂ w.1 = π₁ x := (pPerm1_inj.mp (Prod.ext_iff.mp h).2).2.1
    rw [hfst] at hsnd
    exact hsnd.symm
  · obtain ⟨_, _, h⟩ := mem_image.mp h2
    have ht := congrArg portTag (Prod.ext_iff.mp h).1
    rw [portTag_pPerm2, portTag_pPerm1] at ht
    exact absurd ht (by decide)

def absQ {g k padLen : ℕ} (i : Fin g) (z : Finset (Fin k) × Finset (Fin k)) :
    Finset (Port g k padLen × Port g k padLen) :=
  (univ : Finset (Fin k × Fin 4)).image
    (fun w => (pSw1 i w.1 w.2, pSw1 i w.1 (swapX (decide (w.1 ∈ z.1)) w.2))) ∪
  (univ : Finset (Fin k × Fin 2)).image
    (fun w => (pSwY i w.1 w.2, pSwY i w.1 (if w.1 ∈ z.2 then (if w.2 = 0 then 1 else 0) else w.2))) ∪
  (univ : Finset (Fin k × Fin 4)).image
    (fun w => (pSw2 i w.1 w.2, pSw2 i w.1 (swapX (decide (w.1 ∈ z.1)) w.2)))

lemma swapX_pair (b : Bool) (p : Fin 4) : p.val / 2 = (swapX b p).val / 2 := by
  cases b <;> fin_cases p <;> rfl

lemma absQ_card {g k padLen : ℕ} (i : Fin g) (z : Finset (Fin k) × Finset (Fin k)) :
    (absQ (padLen := padLen) i z).card ≤ 10 * k := by
  have h1 : (((univ : Finset (Fin k × Fin 4)).image
      (fun w => (@pSw1 g k padLen i w.1 w.2, @pSw1 g k padLen i w.1 (swapX (decide (w.1 ∈ z.1)) w.2)))) :
      Finset (Port g k padLen × Port g k padLen)).card ≤ 4 * k := by
    refine card_image_le.trans ?_; simp; omega
  have h2 : (((univ : Finset (Fin k × Fin 2)).image
      (fun w => (@pSwY g k padLen i w.1 w.2, @pSwY g k padLen i w.1 (if w.1 ∈ z.2 then (if w.2 = 0 then 1 else 0) else w.2)))) :
      Finset (Port g k padLen × Port g k padLen)).card ≤ 2 * k := by
    refine card_image_le.trans ?_; simp; omega
  have h3 : (((univ : Finset (Fin k × Fin 4)).image
      (fun w => (@pSw2 g k padLen i w.1 w.2, @pSw2 g k padLen i w.1 (swapX (decide (w.1 ∈ z.1)) w.2)))) :
      Finset (Port g k padLen × Port g k padLen)).card ≤ 4 * k := by
    refine card_image_le.trans ?_; simp; omega
  unfold absQ
  refine (card_union_le _ _).trans ?_
  have h12 := (card_union_le _ _).trans (Nat.add_le_add h1 h2)
  omega

lemma absQ_inj {g k padLen : ℕ} (i : Fin g) :
    Function.Injective (@absQ g k padLen i) := by
  intro z₁ z₂ heq
  apply Prod.ext
  · ext x
    have hmem : (pSw1 i x 0, pSw1 i x (swapX (decide (x ∈ z₁.1)) 0)) ∈
        absQ (padLen := padLen) i z₂ := by
      rw [← heq]
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ (x, (0 : Fin 4)))))
    rcases mem_union.mp hmem with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · obtain ⟨w, _, h⟩ := mem_image.mp h1
        have hfst := pSw1_inj.mp (Prod.ext_iff.mp h).1
        have hsnd := pSw1_inj.mp (Prod.ext_iff.mp h).2
        have hw1 : w.1 = x := hfst.2.1
        have hw2 : w.2 = 0 := hfst.2.2
        have heqswap := hsnd.2.2
        rw [hw1, hw2] at heqswap
        by_cases h1x : x ∈ z₁.1 <;> by_cases h2x : x ∈ z₂.1 <;> simp_all [swapX]
      · obtain ⟨_, _, h⟩ := mem_image.mp h2
        have ht := congrArg portTag (Prod.ext_iff.mp h).1
        rw [portTag_pSwY, portTag_pSw1] at ht
        exact absurd ht (by decide)
    · obtain ⟨_, _, h⟩ := mem_image.mp h3
      have ht := congrArg portTag (Prod.ext_iff.mp h).1
      rw [portTag_pSw2, portTag_pSw1] at ht
      exact absurd ht (by decide)
  · ext j
    have hmem : (pSwY i j 0, pSwY i j (if j ∈ z₁.2 then 1 else 0)) ∈
        absQ (padLen := padLen) i z₂ := by
      rw [← heq]
      exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ (j, (0 : Fin 2)))))
    rcases mem_union.mp hmem with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · obtain ⟨_, _, h⟩ := mem_image.mp h1
        have ht := congrArg portTag (Prod.ext_iff.mp h).1
        rw [portTag_pSw1, portTag_pSwY] at ht
        exact absurd ht (by decide)
      · obtain ⟨w, _, h⟩ := mem_image.mp h2
        have hfst := pSwY_inj.mp (Prod.ext_iff.mp h).1
        have hsnd := pSwY_inj.mp (Prod.ext_iff.mp h).2
        have hw1 : w.1 = j := hfst.2.1
        have hw2 : w.2 = 0 := hfst.2.2
        have heqc := hsnd.2.2
        rw [hw1, hw2] at heqc
        by_cases h1j : j ∈ z₁.2 <;> by_cases h2j : j ∈ z₂.2 <;> simp_all
    · obtain ⟨_, _, h⟩ := mem_image.mp h3
      have ht := congrArg portTag (Prod.ext_iff.mp h).1
      rw [portTag_pSw2, portTag_pSwY] at ht
      exact absurd ht (by decide)

def absBase (g k padLen : ℕ) (hM : 0 < g * k) :
    Finset (Port g k padLen × Port g k padLen) :=
  let tLast : Fin (g * k) := ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩
  let termEdges : Finset (Port g k padLen × Port g k padLen) :=
    {(pTerm 0, pTerm 0), (pTerm 2, pTerm 2), (pTerm 1, pCap), (pTerm 3, pCap),
     (pTerm 1, pTerm 1), (pTerm 3, pTerm 3)} ∪
    (univ : Finset (Fin 4)).image (fun p => (pSw1 (gi (⟨0, hM⟩ : Fin (g * k))) (gx ⟨0, hM⟩) p, pTerm p))
  let linkEdges : Finset (Port g k padLen × Port g k padLen) :=
    (univ : Finset (Fin (g * k - 1) × Fin 4)).image (fun ⟨t, p⟩ =>
      (pSw1 (@gi g k ⟨t.val + 1, by have := t.isLt; omega⟩) (@gx g k ⟨t.val + 1, by have := t.isLt; omega⟩) p,
       pSw2 (@gi g k ⟨t.val, by have := t.isLt; omega⟩) (@gx g k ⟨t.val, by have := t.isLt; omega⟩) p))
  let activeEdges : Finset (Port g k padLen × Port g k padLen) :=
    (univ : Finset (Fin (g * k) × Fin 2)).image (fun ⟨t, c⟩ =>
      (pPerm1 (gi t) (gx t) c, pSw1 (gi t) (gx t) ⟨2 * c.val, by omega⟩)) ∪
    (univ : Finset (Fin (g * k) × Fin 2)).image (fun ⟨t, c⟩ =>
      (pSwY (gi t) (gx t) c, pPerm1 (gi t) (gx t) c)) ∪
    (univ : Finset (Fin (g * k) × Fin 2)).image (fun ⟨t, c⟩ =>
      (pPerm2 (gi t) (gx t) c, pSwY (gi t) (gx t) c)) ∪
    (univ : Finset (Fin (g * k) × Fin 2)).image (fun ⟨t, c⟩ =>
      (pSw2 (gi t) (gx t) ⟨2 * c.val, by omega⟩, pPerm2 (gi t) (gx t) c))
  let bypassEdges : Finset (Port g k padLen × Port g k padLen) :=
    (univ : Finset (Fin (g * k) × Fin 2)).image (fun ⟨t, c⟩ =>
      (pBypass t 0 c, pSw1 (gi t) (gx t) ⟨2 * c.val + 1, by omega⟩)) ∪
    (univ : Finset (Fin (g * k) × Fin 2)).image (fun ⟨t, c⟩ => (pBypass t 0 c, pBypass t 0 c)) ∪
    (univ : Finset (Fin (g * k) × Fin 2)).image (fun ⟨t, c⟩ => (pBypass t 1 c, pBypass t 0 c)) ∪
    (univ : Finset (Fin (g * k) × Fin 2)).image (fun ⟨t, c⟩ => (pBypass t 1 c, pBypass t 1 c)) ∪
    (univ : Finset (Fin (g * k) × Fin 2)).image (fun ⟨t, c⟩ => (pBypass t 2 c, pBypass t 1 c)) ∪
    (univ : Finset (Fin (g * k) × Fin 2)).image (fun ⟨t, c⟩ => (pBypass t 2 c, pBypass t 2 c)) ∪
    (univ : Finset (Fin (g * k) × Fin 2)).image (fun ⟨t, c⟩ =>
      (pSw2 (gi t) (gx t) ⟨2 * c.val + 1, by omega⟩, pBypass t 2 c))
  let capEdges : Finset (Port g k padLen × Port g k padLen) :=
    {(pCap, pSw2 (gi tLast) (gx tLast) 0), (pCap, pSw2 (gi tLast) (gx tLast) 1)}
  let tailEdges : Finset (Port g k padLen × Port g k padLen) :=
    {(pTail 0, pSw2 (gi tLast) (gx tLast) 2)} ∪
    (univ : Finset (Fin (10 * (g * k) + 3))).image (fun u => (pTail u, pTail u)) ∪
    (univ : Finset (Fin (10 * (g * k) + 2))).image (fun u => (pTail u.succ, pTail u.castSucc))
  let padStart (b : Bool) : Port g k padLen :=
    if b then pTail (Fin.last (10 * (g * k) + 2)) else pSw2 (gi tLast) (gx tLast) 3
  let padExitIn (b : Bool) : Port g k padLen :=
    if h : 0 < padLen then pPad b ⟨padLen - 1, Nat.sub_lt h zero_lt_one⟩ else padStart b
  let padInner : Finset (Port g k padLen × Port g k padLen) :=
    if h : 0 < padLen then
      {(pPad false ⟨0, h⟩, padStart false), (pPad true ⟨0, h⟩, padStart true)} ∪
      (univ : Finset (Bool × Fin padLen)).image (fun ⟨b, j⟩ => (pPad b j, pPad b j)) ∪
      (univ : Finset (Bool × Fin (padLen - 1))).image (fun ⟨b, j⟩ =>
        (pPad b ⟨j.val + 1, by have := j.isLt; omega⟩, pPad b ⟨j.val, by have := j.isLt; omega⟩))
    else ∅
  let padEdges : Finset (Port g k padLen × Port g k padLen) :=
    padInner ∪
    {(pExit false, padExitIn false), (pExit true, padExitIn true),
     (pExit false, pExit false), (pExit true, pExit true)}
  termEdges ∪ linkEdges ∪ activeEdges ∪ bypassEdges ∪ capEdges ∪ tailEdges ∪ padEdges

lemma absBase_card (g k padLen : ℕ) (hM : 0 < g * k) :
    (absBase g k padLen hM).card ≤ 46 * (g * k) + 4 * padLen + 18 := by
  unfold absBase
  set M := g * k
  have hterm1 : ({(@pTerm g k padLen 0, @pTerm g k padLen 0), (@pTerm g k padLen 2, @pTerm g k padLen 2),
      (@pTerm g k padLen 1, @pCap g k padLen), (@pTerm g k padLen 3, @pCap g k padLen),
      (@pTerm g k padLen 1, @pTerm g k padLen 1), (@pTerm g k padLen 3, @pTerm g k padLen 3)} :
      Finset (Port g k padLen × Port g k padLen)).card ≤ 6 := by
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))))))))
  have hterm2 : (((univ : Finset (Fin 4)).image (fun p =>
      (@pSw1 g k padLen (gi ⟨0, hM⟩) (gx ⟨0, hM⟩) p, @pTerm g k padLen p))) :
      Finset (Port g k padLen × Port g k padLen)).card ≤ 4 := by
    refine card_image_le.trans ?_; simp
  have hterm : (({(@pTerm g k padLen 0, @pTerm g k padLen 0), (@pTerm g k padLen 2, @pTerm g k padLen 2),
      (@pTerm g k padLen 1, @pCap g k padLen), (@pTerm g k padLen 3, @pCap g k padLen),
      (@pTerm g k padLen 1, @pTerm g k padLen 1), (@pTerm g k padLen 3, @pTerm g k padLen 3)} ∪
      (univ : Finset (Fin 4)).image (fun p =>
        (@pSw1 g k padLen (gi ⟨0, hM⟩) (gx ⟨0, hM⟩) p, @pTerm g k padLen p))) :
      Finset (Port g k padLen × Port g k padLen)).card ≤ 10 :=
    (card_union_le _ _).trans (by omega)
  have hlink : (((univ : Finset (Fin (M - 1) × Fin 4)).image (fun ⟨t, p⟩ =>
      (@pSw1 g k padLen (@gi g k ⟨t.val + 1, by have := t.isLt; omega⟩) (@gx g k ⟨t.val + 1, by have := t.isLt; omega⟩) p,
       @pSw2 g k padLen (@gi g k ⟨t.val, by have := t.isLt; omega⟩) (@gx g k ⟨t.val, by have := t.isLt; omega⟩) p))) :
      Finset (Port g k padLen × Port g k padLen)).card ≤ 4 * (M - 1) := by
    refine card_image_le.trans ?_; simp; omega
  have h2M : ∀ (f : Fin M × Fin 2 → Port g k padLen × Port g k padLen),
      ((univ : Finset (Fin M × Fin 2)).image f).card ≤ 2 * M := by
    intro f; refine card_image_le.trans ?_; simp; omega
  have hact : ((((univ : Finset (Fin M × Fin 2)).image (fun ⟨t, c⟩ =>
        (@pPerm1 g k padLen (gi t) (gx t) c, @pSw1 g k padLen (gi t) (gx t) ⟨2 * c.val, by omega⟩)) ∪
      (univ : Finset (Fin M × Fin 2)).image (fun ⟨t, c⟩ =>
        (@pSwY g k padLen (gi t) (gx t) c, @pPerm1 g k padLen (gi t) (gx t) c)) ∪
      (univ : Finset (Fin M × Fin 2)).image (fun ⟨t, c⟩ =>
        (@pPerm2 g k padLen (gi t) (gx t) c, @pSwY g k padLen (gi t) (gx t) c)) ∪
      (univ : Finset (Fin M × Fin 2)).image (fun ⟨t, c⟩ =>
        (@pSw2 g k padLen (gi t) (gx t) ⟨2 * c.val, by omega⟩, @pPerm2 g k padLen (gi t) (gx t) c))) :
      Finset (Port g k padLen × Port g k padLen))).card ≤ 8 * M := by
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (h2M _) (h2M _))) (h2M _))) (h2M _)) |>.trans ?_
    omega
  have hbyp : ((((univ : Finset (Fin M × Fin 2)).image (fun ⟨t, c⟩ =>
        (@pBypass g k padLen t 0 c, @pSw1 g k padLen (gi t) (gx t) ⟨2 * c.val + 1, by omega⟩)) ∪
      (univ : Finset (Fin M × Fin 2)).image (fun ⟨t, c⟩ => (@pBypass g k padLen t 0 c, @pBypass g k padLen t 0 c)) ∪
      (univ : Finset (Fin M × Fin 2)).image (fun ⟨t, c⟩ => (@pBypass g k padLen t 1 c, @pBypass g k padLen t 0 c)) ∪
      (univ : Finset (Fin M × Fin 2)).image (fun ⟨t, c⟩ => (@pBypass g k padLen t 1 c, @pBypass g k padLen t 1 c)) ∪
      (univ : Finset (Fin M × Fin 2)).image (fun ⟨t, c⟩ => (@pBypass g k padLen t 2 c, @pBypass g k padLen t 1 c)) ∪
      (univ : Finset (Fin M × Fin 2)).image (fun ⟨t, c⟩ => (@pBypass g k padLen t 2 c, @pBypass g k padLen t 2 c)) ∪
      (univ : Finset (Fin M × Fin 2)).image (fun ⟨t, c⟩ =>
        (@pSw2 g k padLen (gi t) (gx t) ⟨2 * c.val + 1, by omega⟩, @pBypass g k padLen t 2 c))) :
      Finset (Port g k padLen × Port g k padLen))).card ≤ 14 * M := by
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (h2M _) (h2M _))) (h2M _))) (h2M _))) (h2M _))) (h2M _))) (h2M _)) |>.trans ?_
    omega
  have hcap : (({(@pCap g k padLen, @pSw2 g k padLen (gi ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)
      (gx ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) 0),
      (@pCap g k padLen, @pSw2 g k padLen (gi ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)
      (gx ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) 1)} :
      Finset (Port g k padLen × Port g k padLen))).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  have htail1 : (({(@pTail g k padLen 0, @pSw2 g k padLen (gi ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)
      (gx ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) 2)} :
      Finset (Port g k padLen × Port g k padLen))).card ≤ 1 := by simp
  have htail2 : (((univ : Finset (Fin (10 * M + 3))).image (fun u => (@pTail g k padLen u, @pTail g k padLen u))) :
      Finset (Port g k padLen × Port g k padLen)).card ≤ 10 * M + 3 :=
    card_image_le.trans (by simp [M])
  have htail3 : (((univ : Finset (Fin (10 * M + 2))).image (fun u => (@pTail g k padLen u.succ, @pTail g k padLen u.castSucc))) :
      Finset (Port g k padLen × Port g k padLen)).card ≤ 10 * M + 2 :=
    card_image_le.trans (by simp [M])
  have htail : (({(@pTail g k padLen 0, @pSw2 g k padLen (gi ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)
      (gx ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) 2)} ∪
      (univ : Finset (Fin (10 * M + 3))).image (fun u => (@pTail g k padLen u, @pTail g k padLen u)) ∪
      (univ : Finset (Fin (10 * M + 2))).image (fun u => (@pTail g k padLen u.succ, @pTail g k padLen u.castSucc))) :
      Finset (Port g k padLen × Port g k padLen)).card ≤ 20 * M + 6 := by
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add htail1 htail2)) htail3) |>.trans ?_
    omega
  have hpad : (((if h : 0 < padLen then
      ({(@pPad g k padLen false ⟨0, h⟩, @pSw2 g k padLen (gi ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) (gx ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) 3),
        (@pPad g k padLen true ⟨0, h⟩, @pTail g k padLen (Fin.last (10 * M + 2)))} ∪
       (univ : Finset (Bool × Fin padLen)).image (fun ⟨b, j⟩ => (@pPad g k padLen b j, @pPad g k padLen b j)) ∪
       (univ : Finset (Bool × Fin (padLen - 1))).image (fun ⟨b, j⟩ =>
        (@pPad g k padLen b ⟨j.val + 1, by have := j.isLt; omega⟩, @pPad g k padLen b ⟨j.val, by have := j.isLt; omega⟩)))
      else ∅) ∪
      {(@pExit g k padLen false, if h : 0 < padLen then @pPad g k padLen false ⟨padLen - 1, Nat.sub_lt h zero_lt_one⟩
          else @pSw2 g k padLen (gi ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) (gx ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) 3),
       (@pExit g k padLen true, if h : 0 < padLen then @pPad g k padLen true ⟨padLen - 1, Nat.sub_lt h zero_lt_one⟩
          else @pTail g k padLen (Fin.last (10 * M + 2))),
       (@pExit g k padLen false, @pExit g k padLen false), (@pExit g k padLen true, @pExit g k padLen true)}) :
      Finset (Port g k padLen × Port g k padLen)).card ≤ 4 * padLen + 4 := by
    split_ifs with h
    · have hc1 : (({(@pPad g k padLen false ⟨0, h⟩,
        @pSw2 g k padLen (gi ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) (gx ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) 3),
        (@pPad g k padLen true ⟨0, h⟩, @pTail g k padLen (Fin.last (10 * M + 2)))} :
        Finset (Port g k padLen × Port g k padLen))).card ≤ 2 :=
        (card_insert_le _ _).trans (by simp)
      have hc2 : (((univ : Finset (Bool × Fin padLen)).image
          (fun ⟨b, j⟩ => (@pPad g k padLen b j, @pPad g k padLen b j))) :
          Finset (Port g k padLen × Port g k padLen)).card ≤ 2 * padLen :=
        card_image_le.trans (by simp)
      have hc3 : (((univ : Finset (Bool × Fin (padLen - 1))).image
          (fun ⟨b, j⟩ => (@pPad g k padLen b ⟨j.val + 1, by have := j.isLt; omega⟩,
            @pPad g k padLen b ⟨j.val, by have := j.isLt; omega⟩))) :
          Finset (Port g k padLen × Port g k padLen)).card ≤ 2 * (padLen - 1) :=
        card_image_le.trans (by simp)
      have hc4 : (({(@pExit g k padLen false, @pPad g k padLen false ⟨padLen - 1, Nat.sub_lt h zero_lt_one⟩),
          (@pExit g k padLen true, @pPad g k padLen true ⟨padLen - 1, Nat.sub_lt h zero_lt_one⟩),
          (@pExit g k padLen false, @pExit g k padLen false), (@pExit g k padLen true, @pExit g k padLen true)} :
          Finset (Port g k padLen × Port g k padLen))).card ≤ 4 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
          (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
      refine (card_union_le _ _).trans ?_
      have hci := (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add hc1 hc2)) hc3)
      omega
    · have h0 : padLen = 0 := by omega
      subst h0
      simp only [empty_union]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add hterm hlink)) hact)) hbyp)) hcap)) htail)) hpad) |>.trans ?_
  omega

lemma absBase_tags {g k padLen : ℕ} {hM : 0 < g * k}
    {e : Port g k padLen × Port g k padLen} (he : e ∈ absBase g k padLen hM) :
    portTag e.1 ≠ portTag e.2 ∨ portTag e.1 = 0 ∨ portTag e.1 = 1 ∨
    portTag e.1 = 7 ∨ portTag e.1 = 9 ∨ portTag e.1 = 10 := by
  unfold absBase at he
  rcases mem_union.mp he with he | he
  · rcases mem_union.mp he with he | he
    · rcases mem_union.mp he with he | he
      · rcases mem_union.mp he with he | he
        · rcases mem_union.mp he with he | he
          · rcases mem_union.mp he with he | he
            · rcases mem_union.mp he with he | he
              · simp only [mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl
                · right; left; exact portTag_pTerm 0
                · right; left; exact portTag_pTerm 2
                · right; left; exact portTag_pTerm 1
                · right; left; exact portTag_pTerm 3
                · right; left; exact portTag_pTerm 1
                · right; left; exact portTag_pTerm 3
              · obtain ⟨p, _, rfl⟩ := mem_image.mp he
                left; rw [portTag_pSw1, portTag_pTerm]; decide
            · obtain ⟨⟨t, p⟩, _, rfl⟩ := mem_image.mp he
              left; rw [portTag_pSw1, portTag_pSw2]; decide
          · rcases mem_union.mp he with he | he
            · rcases mem_union.mp he with he | he
              · rcases mem_union.mp he with he | he
                · obtain ⟨⟨t, c⟩, _, rfl⟩ := mem_image.mp he
                  left; rw [portTag_pPerm1, portTag_pSw1]; decide
                · obtain ⟨⟨t, c⟩, _, rfl⟩ := mem_image.mp he
                  left; rw [portTag_pSwY, portTag_pPerm1]; decide
              · obtain ⟨⟨t, c⟩, _, rfl⟩ := mem_image.mp he
                left; rw [portTag_pPerm2, portTag_pSwY]; decide
            · obtain ⟨⟨t, c⟩, _, rfl⟩ := mem_image.mp he
              left; rw [portTag_pSw2, portTag_pPerm2]; decide
        · rcases mem_union.mp he with he | he
          · rcases mem_union.mp he with he | he
            · rcases mem_union.mp he with he | he
              · rcases mem_union.mp he with he | he
                · rcases mem_union.mp he with he | he
                  · rcases mem_union.mp he with he | he
                    · obtain ⟨⟨t, c⟩, _, rfl⟩ := mem_image.mp he
                      right; right; right; left; exact portTag_pBypass _ _ _
                    · obtain ⟨⟨t, c⟩, _, rfl⟩ := mem_image.mp he
                      right; right; right; left; exact portTag_pBypass _ _ _
                  · obtain ⟨⟨t, c⟩, _, rfl⟩ := mem_image.mp he
                    right; right; right; left; exact portTag_pBypass _ _ _
                · obtain ⟨⟨t, c⟩, _, rfl⟩ := mem_image.mp he
                  right; right; right; left; exact portTag_pBypass _ _ _
              · obtain ⟨⟨t, c⟩, _, rfl⟩ := mem_image.mp he
                right; right; right; left; exact portTag_pBypass _ _ _
            · obtain ⟨⟨t, c⟩, _, rfl⟩ := mem_image.mp he
              right; right; right; left; exact portTag_pBypass _ _ _
          · obtain ⟨⟨t, c⟩, _, rfl⟩ := mem_image.mp he
            left; rw [portTag_pSw2, portTag_pBypass]; decide
      · simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> (left; rw [portTag_pCap, portTag_pSw2]; decide)
    · rcases mem_union.mp he with he | he
      · rcases mem_union.mp he with he | he
        · obtain rfl := mem_singleton.mp he
          right; right; right; right; left; exact portTag_pTail _
        · obtain ⟨u, _, rfl⟩ := mem_image.mp he
          right; right; right; right; left; exact portTag_pTail _
      · obtain ⟨u, _, rfl⟩ := mem_image.mp he
        right; right; right; right; left; exact portTag_pTail _
  · rcases mem_union.mp he with he | he
    · dsimp only at he
      by_cases h : 0 < padLen
      · simp only [h, dite_true] at he
        rcases mem_union.mp he with he | he
        · rcases mem_union.mp he with he | he
          · simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl <;> (right; right; right; right; right; exact portTag_pPad _ _)
          · obtain ⟨⟨b, j⟩, _, rfl⟩ := mem_image.mp he
            right; right; right; right; right; exact portTag_pPad _ _
        · obtain ⟨⟨b, j⟩, _, rfl⟩ := mem_image.mp he
          right; right; right; right; right; exact portTag_pPad _ _
      · simp only [h, dite_false] at he
        exact absurd he (notMem_empty _)
    · simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> (right; right; left; exact portTag_pExit _)

def absOwner {g k padLen : ℕ} (v : Port g k padLen) : Option (Fin g) :=
  if h : 4 ≤ v.val ∧ v.val < 4 + 14 * (g * k) then
    some (@gi g k ⟨(v.val - 4) / 14, by omega⟩)
  else none

lemma absOwner_pBank {g k padLen : ℕ} (i : Fin g) (x : Fin k) (s : Fin 14) :
    absOwner (@pBank g k padLen i x s) = some i := by
  unfold absOwner pBank
  dsimp only
  have ht := (finProdFinEquiv (i, x)).isLt
  have hs := s.isLt
  have h1 : 4 ≤ 4 + 14 * (finProdFinEquiv (i, x)).val + s.val := by omega
  have h2 : 4 + 14 * (finProdFinEquiv (i, x)).val + s.val < 4 + 14 * (g * k) := by nlinarith
  have hdiv : (⟨(4 + 14 * (finProdFinEquiv (i, x)).val + s.val - 4) / 14, by omega⟩ : Fin (g * k)) =
      finProdFinEquiv (i, x) := Fin.ext (by dsimp; omega)
  simp only [h1, h2, and_self, dite_true, hdiv]
  simp [gi]

lemma absP_tags {g k padLen : ℕ} {i : Fin g} {π : Equiv.Perm (Fin k)}
    {e : Port g k padLen × Port g k padLen} (he : e ∈ absP i π) :
    (portTag e.1 = 3 ∧ portTag e.2 = 3) ∨ (portTag e.1 = 5 ∧ portTag e.2 = 5) := by
  rcases mem_union.mp he with h1 | h2
  · obtain ⟨⟨x, c⟩, _, rfl⟩ := mem_image.mp h1
    left; exact ⟨portTag_pPerm1 _ _ _, portTag_pPerm1 _ _ _⟩
  · obtain ⟨⟨x, c⟩, _, rfl⟩ := mem_image.mp h2
    right; exact ⟨portTag_pPerm2 _ _ _, portTag_pPerm2 _ _ _⟩

lemma absP_owner {g k padLen : ℕ} {i : Fin g} {π : Equiv.Perm (Fin k)}
    {e : Port g k padLen × Port g k padLen} (he : e ∈ absP i π) :
    absOwner e.1 = some i := by
  rcases mem_union.mp he with h1 | h2
  · obtain ⟨⟨x, c⟩, _, rfl⟩ := mem_image.mp h1; exact absOwner_pBank i x _
  · obtain ⟨⟨x, c⟩, _, rfl⟩ := mem_image.mp h2; exact absOwner_pBank i (π x) _

lemma absQ_tags {g k padLen : ℕ} {i : Fin g} {z : Finset (Fin k) × Finset (Fin k)}
    {e : Port g k padLen × Port g k padLen} (he : e ∈ absQ i z) :
    (portTag e.1 = 2 ∧ portTag e.2 = 2) ∨
    (portTag e.1 = 4 ∧ portTag e.2 = 4) ∨
    (portTag e.1 = 6 ∧ portTag e.2 = 6) := by
  rcases mem_union.mp he with h12 | h3
  · rcases mem_union.mp h12 with h1 | h2
    · obtain ⟨⟨x, p⟩, _, rfl⟩ := mem_image.mp h1
      left; exact ⟨portTag_pSw1 _ _ _, portTag_pSw1 _ _ _⟩
    · obtain ⟨⟨j, c⟩, _, rfl⟩ := mem_image.mp h2
      right; left; exact ⟨portTag_pSwY _ _ _, portTag_pSwY _ _ _⟩
  · obtain ⟨⟨x, p⟩, _, rfl⟩ := mem_image.mp h3
    right; right; exact ⟨portTag_pSw2 _ _ _, portTag_pSw2 _ _ _⟩

lemma absQ_owner {g k padLen : ℕ} {i : Fin g} {z : Finset (Fin k) × Finset (Fin k)}
    {e : Port g k padLen × Port g k padLen} (he : e ∈ absQ i z) :
    absOwner e.1 = some i := by
  rcases mem_union.mp he with h12 | h3
  · rcases mem_union.mp h12 with h1 | h2
    · obtain ⟨⟨x, p⟩, _, rfl⟩ := mem_image.mp h1; exact absOwner_pBank i x _
    · obtain ⟨⟨j, c⟩, _, rfl⟩ := mem_image.mp h2; exact absOwner_pBank i j _
  · obtain ⟨⟨x, p⟩, _, rfl⟩ := mem_image.mp h3; exact absOwner_pBank i x _

def absMask {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) :
    Finset (Port g k padLen × Port g k padLen) :=
  absBase g k padLen hM ∪ Finset.univ.biUnion (fun i => absP i (π i) ∪ absQ i (z i))

lemma absMask_card {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) :
    (absMask (padLen := padLen) hM π z).card ≤ 2 * (30 * (g * k) + 2 * padLen + 9) := by
  unfold absMask
  refine (card_union_le _ _).trans ?_
  have hb := absBase_card g k padLen hM
  have hu : (Finset.univ.biUnion (fun i => absP (padLen := padLen) i (π i) ∪ absQ i (z i))).card ≤
      14 * (g * k) := by
    refine card_biUnion_le.trans ?_
    calc ∑ i : Fin g, (absP (padLen := padLen) i (π i) ∪ absQ i (z i)).card
        ≤ ∑ i : Fin g, ((absP (padLen := padLen) i (π i)).card + (absQ i (z i)).card) :=
          sum_le_sum fun i _ => card_union_le _ _
      _ ≤ ∑ _i : Fin g, (4 * k + 10 * k) :=
          sum_le_sum fun i _ => Nat.add_le_add (absP_card i (π i)) (absQ_card i (z i))
      _ = g * (4 * k + 10 * k) := by simp
      _ = 14 * (g * k) := by ring
  omega

def trackNode {g k padLen : ℕ} (_hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k))
    (p : Fin 4) (s : Fin (10 * (g * k))) : Port g k padLen ⊕ Port g k padLen :=
  let t : Fin (g * k) := ⟨s.val / 10, by have := s.isLt; omega⟩
  let r := s.val % 10
  let i := gi t
  let x := gx t
  let b := laneAt π z t.val p
  let xbit := decide (x ∈ (z i).1)
  let b' := swapX xbit b
  let c : Fin 2 := ⟨b'.val / 2, by omega⟩
  let j := π i x
  let ybit := decide (j ∈ (z i).2)
  let c' : Fin 2 := if ybit then ⟨1 - c.val, by omega⟩ else c
  let b'' := swapX xbit (swap02 ybit b')
  if r = 0 then .inl (pSw1 i x b)
  else if r = 1 then .inr (pSw1 i x b')
  else if r = 2 then
    if b'.val % 2 = 0 then .inl (pPerm1 i x c) else .inl (pBypass t 0 c)
  else if r = 3 then
    if b'.val % 2 = 0 then .inr (pPerm1 i j c) else .inr (pBypass t 0 c)
  else if r = 4 then
    if b'.val % 2 = 0 then .inl (pSwY i j c) else .inl (pBypass t 1 c)
  else if r = 5 then
    if b'.val % 2 = 0 then .inr (pSwY i j c') else .inr (pBypass t 1 c)
  else if r = 6 then
    if b'.val % 2 = 0 then .inl (pPerm2 i j c') else .inl (pBypass t 2 c)
  else if r = 7 then
    if b'.val % 2 = 0 then .inr (pPerm2 i x c') else .inr (pBypass t 2 c)
  else if r = 8 then
    .inl (pSw2 i x (if b'.val % 2 = 0 then ⟨2 * c'.val, by omega⟩ else ⟨2 * c.val + 1, by omega⟩))
  else
    .inr (pSw2 i x b'')

lemma trackNode_step_8_aux (ybit : Bool) (b' : Fin 4) :
    (if b'.val % 2 = 0 then
        (⟨2 * (if ybit then (⟨1 - b'.val / 2, by omega⟩ : Fin 2) else ⟨b'.val / 2, by omega⟩).val, by omega⟩ : Fin 4)
      else ⟨2 * (b'.val / 2) + 1, by omega⟩) = swap02 ybit b' := by
  cases ybit <;> fin_cases b' <;> decide

lemma trackNode_step_8 {g k : ℕ}
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k))
    (t : Fin (g * k)) (p : Fin 4) :
    let xbit := decide (gx t ∈ (z (gi t)).1)
    let b' := swapX xbit (laneAt π z t.val p)
    let c : Fin 2 := ⟨b'.val / 2, by omega⟩
    let ybit := decide (π (gi t) (gx t) ∈ (z (gi t)).2)
    let c' : Fin 2 := if ybit then ⟨1 - c.val, by omega⟩ else c
    (if b'.val % 2 = 0 then (⟨2 * c'.val, by omega⟩ : Fin 4) else ⟨2 * c.val + 1, by omega⟩) =
      swap02 ybit b' :=
  trackNode_step_8_aux _ _

def trackPhase {g k padLen : ℕ} (v : Port g k padLen ⊕ Port g k padLen) : Fin 10 :=
  let u := Sum.elim id id v
  let tg := portTag u
  if tg = 2 then if v.isLeft then 0 else 1
  else if tg = 3 then if v.isLeft then 2 else 3
  else if tg = 4 then if v.isLeft then 4 else 5
  else if tg = 5 then if v.isLeft then 6 else 7
  else if tg = 6 then if v.isLeft then 8 else 9
  else if tg = 7 then
    let bval := ((u.val - (7 + 14 * (g * k))) / 2) % 3
    if v.isLeft then ⟨2 * bval + 2, by omega⟩ else ⟨2 * bval + 3, by omega⟩
  else 0

lemma trackPhase_inl_pSw1 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (p : Fin 4) :
    trackPhase (.inl (@pSw1 g k padLen i x p)) = 0 := by
  simp [trackPhase, portTag_pSw1]

lemma trackPhase_inr_pSw1 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (p : Fin 4) :
    trackPhase (.inr (@pSw1 g k padLen i x p)) = 1 := by
  simp [trackPhase, portTag_pSw1]

lemma trackPhase_inl_pPerm1 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (c : Fin 2) :
    trackPhase (.inl (@pPerm1 g k padLen i x c)) = 2 := by
  simp [trackPhase, portTag_pPerm1]

lemma trackPhase_inr_pPerm1 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (c : Fin 2) :
    trackPhase (.inr (@pPerm1 g k padLen i x c)) = 3 := by
  simp [trackPhase, portTag_pPerm1]

lemma trackPhase_inl_pSwY {g k padLen : ℕ} (i : Fin g) (j : Fin k) (c : Fin 2) :
    trackPhase (.inl (@pSwY g k padLen i j c)) = 4 := by
  simp [trackPhase, portTag_pSwY]

lemma trackPhase_inr_pSwY {g k padLen : ℕ} (i : Fin g) (j : Fin k) (c : Fin 2) :
    trackPhase (.inr (@pSwY g k padLen i j c)) = 5 := by
  simp [trackPhase, portTag_pSwY]

lemma trackPhase_inl_pPerm2 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (c : Fin 2) :
    trackPhase (.inl (@pPerm2 g k padLen i x c)) = 6 := by
  simp [trackPhase, portTag_pPerm2]

lemma trackPhase_inr_pPerm2 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (c : Fin 2) :
    trackPhase (.inr (@pPerm2 g k padLen i x c)) = 7 := by
  simp [trackPhase, portTag_pPerm2]

lemma trackPhase_inl_pSw2 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (p : Fin 4) :
    trackPhase (.inl (@pSw2 g k padLen i x p)) = 8 := by
  simp [trackPhase, portTag_pSw2]

lemma trackPhase_inr_pSw2 {g k padLen : ℕ} (i : Fin g) (x : Fin k) (p : Fin 4) :
    trackPhase (.inr (@pSw2 g k padLen i x p)) = 9 := by
  simp [trackPhase, portTag_pSw2]

lemma trackPhase_inl_pBypass {g k padLen : ℕ} (t : Fin (g * k)) (b : Fin 3) (c : Fin 2) :
    trackPhase (.inl (@pBypass g k padLen t b c)) = ⟨2 * b.val + 2, by have := b.isLt; omega⟩ := by
  simp [trackPhase, portTag_pBypass]
  dsimp only [pBypass]
  have := b.isLt; have := c.isLt; omega

lemma trackPhase_inr_pBypass {g k padLen : ℕ} (t : Fin (g * k)) (b : Fin 3) (c : Fin 2) :
    trackPhase (.inr (@pBypass g k padLen t b c)) = ⟨2 * b.val + 3, by have := b.isLt; omega⟩ := by
  simp [trackPhase, portTag_pBypass]
  dsimp only [pBypass]
  have := b.isLt; have := c.isLt; omega

lemma trackPhase_trackNode {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k))
    (p : Fin 4) (s : Fin (10 * (g * k))) :
    trackPhase (trackNode (padLen := padLen) hM π z p s) = ⟨s.val % 10, Nat.mod_lt _ (by omega)⟩ := by
  have hr : s.val % 10 < 10 := Nat.mod_lt _ (by omega)
  let t : Fin (g * k) := ⟨s.val / 10, by have := s.isLt; omega⟩
  unfold trackNode
  dsimp only
  rcases (by omega : s.val % 10 = 0 ∨ s.val % 10 = 1 ∨ s.val % 10 = 2 ∨ s.val % 10 = 3 ∨
      s.val % 10 = 4 ∨ s.val % 10 = 5 ∨ s.val % 10 = 6 ∨ s.val % 10 = 7 ∨
      s.val % 10 = 8 ∨ s.val % 10 = 9) with hv | hv | hv | hv | hv | hv | hv | hv | hv | hv <;>
    simp only [hv, ite_true, ite_false, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 0 by decide,
      show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide,
      show (5 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide,
      show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide,
      show (6 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 1 by decide,
      show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 4 by decide,
      show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide, show (8 : ℕ) ≠ 0 by decide,
      show (8 : ℕ) ≠ 1 by decide, show (8 : ℕ) ≠ 2 by decide, show (8 : ℕ) ≠ 3 by decide,
      show (8 : ℕ) ≠ 4 by decide, show (8 : ℕ) ≠ 5 by decide, show (8 : ℕ) ≠ 6 by decide,
      show (8 : ℕ) ≠ 7 by decide, show (9 : ℕ) ≠ 0 by decide, show (9 : ℕ) ≠ 1 by decide,
      show (9 : ℕ) ≠ 2 by decide, show (9 : ℕ) ≠ 3 by decide, show (9 : ℕ) ≠ 4 by decide,
      show (9 : ℕ) ≠ 5 by decide, show (9 : ℕ) ≠ 6 by decide, show (9 : ℕ) ≠ 7 by decide,
      show (9 : ℕ) ≠ 8 by decide]
  · simp [trackPhase_inl_pSw1]
  · simp [trackPhase_inr_pSw1]
  · by_cases hb : (swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val % 2 = 0 <;>
      dsimp only [t] at hb
    · simp only [hb, ite_true, trackPhase_inl_pPerm1]; rfl
    · simp only [hb, ite_false, trackPhase_inl_pBypass]; apply Fin.ext; dsimp only; omega
  · by_cases hb : (swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val % 2 = 0 <;>
      dsimp only [t] at hb
    · simp only [hb, ite_true, trackPhase_inr_pPerm1]; rfl
    · simp only [hb, ite_false, trackPhase_inr_pBypass]; apply Fin.ext; dsimp only; omega
  · by_cases hb : (swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val % 2 = 0 <;>
      dsimp only [t] at hb
    · simp only [hb, ite_true, trackPhase_inl_pSwY]; rfl
    · simp only [hb, ite_false, trackPhase_inl_pBypass]; apply Fin.ext; dsimp only; omega
  · by_cases hb : (swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val % 2 = 0 <;>
      dsimp only [t] at hb
    · simp only [hb, ite_true, trackPhase_inr_pSwY]; rfl
    · simp only [hb, ite_false, trackPhase_inr_pBypass]; apply Fin.ext; dsimp only; omega
  · by_cases hb : (swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val % 2 = 0 <;>
      dsimp only [t] at hb
    · simp only [hb, ite_true, trackPhase_inl_pPerm2]; rfl
    · simp only [hb, ite_false, trackPhase_inl_pBypass]; apply Fin.ext; dsimp only; omega
  · by_cases hb : (swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val % 2 = 0 <;>
      dsimp only [t] at hb
    · simp only [hb, ite_true, trackPhase_inr_pPerm2]; rfl
    · simp only [hb, ite_false, trackPhase_inr_pBypass]; apply Fin.ext; dsimp only; omega
  · simp [trackPhase_inl_pSw2]
  · simp [trackPhase_inr_pSw2]

lemma trackNode_inj {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) :
    Function.Injective (fun ps : Fin 4 × Fin (10 * (g * k)) => trackNode (padLen := padLen) hM π z ps.1 ps.2) := by
  rintro ⟨p1, s1⟩ ⟨p2, s2⟩ h
  let t1 : Fin (g * k) := ⟨s1.val / 10, by have := s1.isLt; omega⟩
  let t2 : Fin (g * k) := ⟨s2.val / 10, by have := s2.isLt; omega⟩
  have h1 : trackNode (padLen := padLen) hM π z p1 s1 = trackNode (padLen := padLen) hM π z p2 s2 := h
  have hr_eq : s1.val % 10 = s2.val % 10 := by
    have hph := congrArg trackPhase h1
    rw [trackPhase_trackNode, trackPhase_trackNode] at hph
    exact congrArg Fin.val hph
  have ht_eq : t1 = t2 := by
    have hr1 : s1.val % 10 < 10 := Nat.mod_lt _ (by omega)
    rcases (by omega : s1.val % 10 = 0 ∨ s1.val % 10 = 1 ∨ s1.val % 10 = 2 ∨ s1.val % 10 = 3 ∨
        s1.val % 10 = 4 ∨ s1.val % 10 = 5 ∨ s1.val % 10 = 6 ∨ s1.val % 10 = 7 ∨
        s1.val % 10 = 8 ∨ s1.val % 10 = 9) with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha <;>
      have hb : s2.val % 10 = _ := hr_eq.symm.trans ha <;>
      (unfold trackNode at h1; dsimp only at h1; simp only [ha, hb, ite_true, ite_false,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
        show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
        show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 2 by decide,
        show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide,
        show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 2 by decide,
        show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 4 by decide, show (7 : ℕ) ≠ 5 by decide,
        show (7 : ℕ) ≠ 6 by decide, show (8 : ℕ) ≠ 0 by decide, show (8 : ℕ) ≠ 1 by decide,
        show (8 : ℕ) ≠ 2 by decide, show (8 : ℕ) ≠ 3 by decide, show (8 : ℕ) ≠ 4 by decide,
        show (8 : ℕ) ≠ 5 by decide, show (8 : ℕ) ≠ 6 by decide, show (8 : ℕ) ≠ 7 by decide,
        show (9 : ℕ) ≠ 0 by decide, show (9 : ℕ) ≠ 1 by decide, show (9 : ℕ) ≠ 2 by decide,
        show (9 : ℕ) ≠ 3 by decide, show (9 : ℕ) ≠ 4 by decide, show (9 : ℕ) ≠ 5 by decide,
        show (9 : ℕ) ≠ 6 by decide, show (9 : ℕ) ≠ 7 by decide, show (9 : ℕ) ≠ 8 by decide] at h1)
    · have := pSw1_inj.mp (Sum.inl.inj h1); exact gi_gx_inj (Prod.ext this.1 this.2.1)
    · have := pSw1_inj.mp (Sum.inr.inj h1); exact gi_gx_inj (Prod.ext this.1 this.2.1)
    · by_cases c1 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1)).val % 2 = 0 <;>
      by_cases c2 : (swapX (decide (gx t2 ∈ (z (gi t2)).1)) (laneAt π z t2.val p2)).val % 2 = 0 <;>
      dsimp only [t1, t2] at c1 c2 <;>
      simp only [c1, c2, ite_true, ite_false] at h1
      · have := pPerm1_inj.mp (Sum.inl.inj h1); exact gi_gx_inj (Prod.ext this.1 this.2.1)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inl, id_eq, portTag_pPerm1, portTag_pBypass] at ht; exact absurd ht (by decide)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inl, id_eq, portTag_pBypass, portTag_pPerm1] at ht; exact absurd ht (by decide)
      · exact (pBypass_inj.mp (Sum.inl.inj h1)).1
    · by_cases c1 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1)).val % 2 = 0 <;>
      by_cases c2 : (swapX (decide (gx t2 ∈ (z (gi t2)).1)) (laneAt π z t2.val p2)).val % 2 = 0 <;>
      dsimp only [t1, t2] at c1 c2 <;>
      simp only [c1, c2, ite_true, ite_false] at h1
      · have := pPerm1_inj.mp (Sum.inr.inj h1)
        have hi : gi t1 = gi t2 := this.1
        have hx : gx t1 = gx t2 := by have hj := this.2.1; rw [hi] at hj; exact (π (gi t2)).injective hj
        exact gi_gx_inj (Prod.ext hi hx)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inr, id_eq, portTag_pPerm1, portTag_pBypass] at ht; exact absurd ht (by decide)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inr, id_eq, portTag_pBypass, portTag_pPerm1] at ht; exact absurd ht (by decide)
      · exact (pBypass_inj.mp (Sum.inr.inj h1)).1
    · by_cases c1 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1)).val % 2 = 0 <;>
      by_cases c2 : (swapX (decide (gx t2 ∈ (z (gi t2)).1)) (laneAt π z t2.val p2)).val % 2 = 0 <;>
      dsimp only [t1, t2] at c1 c2 <;>
      simp only [c1, c2, ite_true, ite_false] at h1
      · have := pSwY_inj.mp (Sum.inl.inj h1)
        have hi : gi t1 = gi t2 := this.1
        have hx : gx t1 = gx t2 := by have hj := this.2.1; rw [hi] at hj; exact (π (gi t2)).injective hj
        exact gi_gx_inj (Prod.ext hi hx)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inl, id_eq, portTag_pSwY, portTag_pBypass] at ht; exact absurd ht (by decide)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inl, id_eq, portTag_pBypass, portTag_pSwY] at ht; exact absurd ht (by decide)
      · exact (pBypass_inj.mp (Sum.inl.inj h1)).1
    · by_cases c1 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1)).val % 2 = 0 <;>
      by_cases c2 : (swapX (decide (gx t2 ∈ (z (gi t2)).1)) (laneAt π z t2.val p2)).val % 2 = 0 <;>
      dsimp only [t1, t2] at c1 c2 <;>
      simp only [c1, c2, ite_true, ite_false] at h1
      · have := pSwY_inj.mp (Sum.inr.inj h1)
        have hi : gi t1 = gi t2 := this.1
        have hx : gx t1 = gx t2 := by have hj := this.2.1; rw [hi] at hj; exact (π (gi t2)).injective hj
        exact gi_gx_inj (Prod.ext hi hx)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inr, id_eq, portTag_pSwY, portTag_pBypass] at ht; exact absurd ht (by decide)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inr, id_eq, portTag_pBypass, portTag_pSwY] at ht; exact absurd ht (by decide)
      · exact (pBypass_inj.mp (Sum.inr.inj h1)).1
    · by_cases c1 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1)).val % 2 = 0 <;>
      by_cases c2 : (swapX (decide (gx t2 ∈ (z (gi t2)).1)) (laneAt π z t2.val p2)).val % 2 = 0 <;>
      dsimp only [t1, t2] at c1 c2 <;>
      simp only [c1, c2, ite_true, ite_false] at h1
      · have := pPerm2_inj.mp (Sum.inl.inj h1)
        have hi : gi t1 = gi t2 := this.1
        have hx : gx t1 = gx t2 := by have hj := this.2.1; rw [hi] at hj; exact (π (gi t2)).injective hj
        exact gi_gx_inj (Prod.ext hi hx)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inl, id_eq, portTag_pPerm2, portTag_pBypass] at ht; exact absurd ht (by decide)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inl, id_eq, portTag_pBypass, portTag_pPerm2] at ht; exact absurd ht (by decide)
      · exact (pBypass_inj.mp (Sum.inl.inj h1)).1
    · by_cases c1 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1)).val % 2 = 0 <;>
      by_cases c2 : (swapX (decide (gx t2 ∈ (z (gi t2)).1)) (laneAt π z t2.val p2)).val % 2 = 0 <;>
      dsimp only [t1, t2] at c1 c2 <;>
      simp only [c1, c2, ite_true, ite_false] at h1
      · have := pPerm2_inj.mp (Sum.inr.inj h1); exact gi_gx_inj (Prod.ext this.1 this.2.1)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inr, id_eq, portTag_pPerm2, portTag_pBypass] at ht; exact absurd ht (by decide)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inr, id_eq, portTag_pBypass, portTag_pPerm2] at ht; exact absurd ht (by decide)
      · exact (pBypass_inj.mp (Sum.inr.inj h1)).1
    · have := pSw2_inj.mp (Sum.inl.inj h1); exact gi_gx_inj (Prod.ext this.1 this.2.1)
    · have := pSw2_inj.mp (Sum.inr.inj h1); exact gi_gx_inj (Prod.ext this.1 this.2.1)
  have hs_eq : s1 = s2 := by
    apply Fin.ext
    have htval : t1.val = t2.val := congrArg Fin.val ht_eq
    change s1.val / 10 = s2.val / 10 at htval
    omega
  subst hs_eq
  have hp_eq : p1 = p2 := by
    have hr1 : s1.val % 10 < 10 := Nat.mod_lt _ (by omega)
    rcases (by omega : s1.val % 10 = 0 ∨ s1.val % 10 = 1 ∨ s1.val % 10 = 2 ∨ s1.val % 10 = 3 ∨
        s1.val % 10 = 4 ∨ s1.val % 10 = 5 ∨ s1.val % 10 = 6 ∨ s1.val % 10 = 7 ∨
        s1.val % 10 = 8 ∨ s1.val % 10 = 9) with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha <;>
      (unfold trackNode at h1; dsimp only at h1; simp only [ha, ite_true, ite_false,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
        show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
        show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 2 by decide,
        show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide,
        show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 2 by decide,
        show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 4 by decide, show (7 : ℕ) ≠ 5 by decide,
        show (7 : ℕ) ≠ 6 by decide, show (8 : ℕ) ≠ 0 by decide, show (8 : ℕ) ≠ 1 by decide,
        show (8 : ℕ) ≠ 2 by decide, show (8 : ℕ) ≠ 3 by decide, show (8 : ℕ) ≠ 4 by decide,
        show (8 : ℕ) ≠ 5 by decide, show (8 : ℕ) ≠ 6 by decide, show (8 : ℕ) ≠ 7 by decide,
        show (9 : ℕ) ≠ 0 by decide, show (9 : ℕ) ≠ 1 by decide, show (9 : ℕ) ≠ 2 by decide,
        show (9 : ℕ) ≠ 3 by decide, show (9 : ℕ) ≠ 4 by decide, show (9 : ℕ) ≠ 5 by decide,
        show (9 : ℕ) ≠ 6 by decide, show (9 : ℕ) ≠ 7 by decide, show (9 : ℕ) ≠ 8 by decide] at h1)
    · exact (laneAt π z _).injective (pSw1_inj.mp (Sum.inl.inj h1)).2.2
    · exact (laneAt π z _).injective (swapX_inj _ (pSw1_inj.mp (Sum.inr.inj h1)).2.2)
    · by_cases c1 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1)).val % 2 = 0 <;>
      by_cases c2 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2)).val % 2 = 0 <;>
      dsimp only [t1] at c1 c2 <;>
      simp only [c1, c2, ite_true, ite_false] at h1
      · have hc := (pPerm1_inj.mp (Sum.inl.inj h1)).2.2
        have hb : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
            swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) :=
          Fin.ext (by have hcv := congrArg Fin.val hc; dsimp only [t1] at hcv ⊢; omega)
        exact (laneAt π z _).injective (swapX_inj _ hb)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inl, id_eq, portTag_pPerm1, portTag_pBypass] at ht; exact absurd ht (by decide)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inl, id_eq, portTag_pBypass, portTag_pPerm1] at ht; exact absurd ht (by decide)
      · have hc := (pBypass_inj.mp (Sum.inl.inj h1)).2.2
        have hb : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
            swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) :=
          Fin.ext (by have hcv := congrArg Fin.val hc; dsimp only [t1] at hcv ⊢; omega)
        exact (laneAt π z _).injective (swapX_inj _ hb)
    · by_cases c1 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1)).val % 2 = 0 <;>
      by_cases c2 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2)).val % 2 = 0 <;>
      dsimp only [t1] at c1 c2 <;>
      simp only [c1, c2, ite_true, ite_false] at h1
      · have hc := (pPerm1_inj.mp (Sum.inr.inj h1)).2.2
        have hb : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
            swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) :=
          Fin.ext (by have hcv := congrArg Fin.val hc; dsimp only [t1] at hcv ⊢; omega)
        exact (laneAt π z _).injective (swapX_inj _ hb)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inr, id_eq, portTag_pPerm1, portTag_pBypass] at ht; exact absurd ht (by decide)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inr, id_eq, portTag_pBypass, portTag_pPerm1] at ht; exact absurd ht (by decide)
      · have hc := (pBypass_inj.mp (Sum.inr.inj h1)).2.2
        have hb : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
            swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) :=
          Fin.ext (by have hcv := congrArg Fin.val hc; dsimp only [t1] at hcv ⊢; omega)
        exact (laneAt π z _).injective (swapX_inj _ hb)
    · by_cases c1 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1)).val % 2 = 0 <;>
      by_cases c2 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2)).val % 2 = 0 <;>
      dsimp only [t1] at c1 c2 <;>
      simp only [c1, c2, ite_true, ite_false] at h1
      · have hc := (pSwY_inj.mp (Sum.inl.inj h1)).2.2
        have hb : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
            swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) :=
          Fin.ext (by have hcv := congrArg Fin.val hc; dsimp only [t1] at hcv ⊢; omega)
        exact (laneAt π z _).injective (swapX_inj _ hb)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inl, id_eq, portTag_pSwY, portTag_pBypass] at ht; exact absurd ht (by decide)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inl, id_eq, portTag_pBypass, portTag_pSwY] at ht; exact absurd ht (by decide)
      · have hc := (pBypass_inj.mp (Sum.inl.inj h1)).2.2
        have hb : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
            swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) :=
          Fin.ext (by have hcv := congrArg Fin.val hc; dsimp only [t1] at hcv ⊢; omega)
        exact (laneAt π z _).injective (swapX_inj _ hb)
    · by_cases c1 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1)).val % 2 = 0 <;>
      by_cases c2 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2)).val % 2 = 0 <;>
      dsimp only [t1] at c1 c2 <;>
      simp only [c1, c2, ite_true, ite_false] at h1
      · have hc := (pSwY_inj.mp (Sum.inr.inj h1)).2.2
        by_cases hy : decide (π (gi t1) (gx t1) ∈ (z (gi t1)).2) = true <;> dsimp only [t1] at hy
        · simp only [hy, ite_true] at hc
          have hb : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
              swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) :=
            Fin.ext (by have hcv := congrArg Fin.val hc; dsimp only [t1] at hcv ⊢; omega)
          exact (laneAt π z _).injective (swapX_inj _ hb)
        · simp only [hy, Bool.false_eq_true, ite_false] at hc
          have hb : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
              swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) :=
            Fin.ext (by have hcv := congrArg Fin.val hc; dsimp only [t1] at hcv ⊢; omega)
          exact (laneAt π z _).injective (swapX_inj _ hb)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inr, id_eq, portTag_pSwY, portTag_pBypass] at ht; exact absurd ht (by decide)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inr, id_eq, portTag_pBypass, portTag_pSwY] at ht; exact absurd ht (by decide)
      · have hc := (pBypass_inj.mp (Sum.inr.inj h1)).2.2
        have hb : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
            swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) :=
          Fin.ext (by have hcv := congrArg Fin.val hc; dsimp only [t1] at hcv ⊢; omega)
        exact (laneAt π z _).injective (swapX_inj _ hb)
    · by_cases c1 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1)).val % 2 = 0 <;>
      by_cases c2 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2)).val % 2 = 0 <;>
      dsimp only [t1] at c1 c2 <;>
      simp only [c1, c2, ite_true, ite_false] at h1
      · have hc := (pPerm2_inj.mp (Sum.inl.inj h1)).2.2
        by_cases hy : decide (π (gi t1) (gx t1) ∈ (z (gi t1)).2) = true <;> dsimp only [t1] at hy
        · simp only [hy, ite_true] at hc
          have hb : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
              swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) :=
            Fin.ext (by have hcv := congrArg Fin.val hc; dsimp only [t1] at hcv ⊢; omega)
          exact (laneAt π z _).injective (swapX_inj _ hb)
        · simp only [hy, Bool.false_eq_true, ite_false] at hc
          have hb : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
              swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) :=
            Fin.ext (by have hcv := congrArg Fin.val hc; dsimp only [t1] at hcv ⊢; omega)
          exact (laneAt π z _).injective (swapX_inj _ hb)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inl, id_eq, portTag_pPerm2, portTag_pBypass] at ht; exact absurd ht (by decide)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inl, id_eq, portTag_pBypass, portTag_pPerm2] at ht; exact absurd ht (by decide)
      · have hc := (pBypass_inj.mp (Sum.inl.inj h1)).2.2
        have hb : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
            swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) :=
          Fin.ext (by have hcv := congrArg Fin.val hc; dsimp only [t1] at hcv ⊢; omega)
        exact (laneAt π z _).injective (swapX_inj _ hb)
    · by_cases c1 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1)).val % 2 = 0 <;>
      by_cases c2 : (swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2)).val % 2 = 0 <;>
      dsimp only [t1] at c1 c2 <;>
      simp only [c1, c2, ite_true, ite_false] at h1
      · have hc := (pPerm2_inj.mp (Sum.inr.inj h1)).2.2
        by_cases hy : decide (π (gi t1) (gx t1) ∈ (z (gi t1)).2) = true <;> dsimp only [t1] at hy
        · simp only [hy, ite_true] at hc
          have hb : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
              swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) :=
            Fin.ext (by have hcv := congrArg Fin.val hc; dsimp only [t1] at hcv ⊢; omega)
          exact (laneAt π z _).injective (swapX_inj _ hb)
        · simp only [hy, Bool.false_eq_true, ite_false] at hc
          have hb : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
              swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) :=
            Fin.ext (by have hcv := congrArg Fin.val hc; dsimp only [t1] at hcv ⊢; omega)
          exact (laneAt π z _).injective (swapX_inj _ hb)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inr, id_eq, portTag_pPerm2, portTag_pBypass] at ht; exact absurd ht (by decide)
      · have ht := congrArg (fun v => portTag (Sum.elim id id v)) h1
        simp only [Sum.elim_inr, id_eq, portTag_pBypass, portTag_pPerm2] at ht; exact absurd ht (by decide)
      · have hc := (pBypass_inj.mp (Sum.inr.inj h1)).2.2
        have hb : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
            swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) :=
          Fin.ext (by have hcv := congrArg Fin.val hc; dsimp only [t1] at hcv ⊢; omega)
        exact (laneAt π z _).injective (swapX_inj _ hb)
    · have hc := (pSw2_inj.mp (Sum.inl.inj h1)).2.2
      rw [trackNode_step_8 π z t1 p1, trackNode_step_8 π z t1 p2] at hc
      have hc' : swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p1) =
          swapX (decide (gx t1 ∈ (z (gi t1)).1)) (laneAt π z t1.val p2) := by
        simpa [swap02_invol] using congrArg (swap02 (decide (π (gi t1) (gx t1) ∈ (z (gi t1)).2))) hc
      exact (laneAt π z _).injective (swapX_inj _ hc')
    · have hc := (pSw2_inj.mp (Sum.inr.inj h1)).2.2
      exact (laneAt π z _).injective (stepLane_inj _ _ hc)
  exact Prod.ext hp_eq rfl

lemma mem_absBase_link {g k padLen : ℕ} (hM : 0 < g * k) (t : Fin (g * k - 1)) (p : Fin 4) :
    (@pSw1 g k padLen (@gi g k ⟨t.val + 1, by have := t.isLt; omega⟩)
       (@gx g k ⟨t.val + 1, by have := t.isLt; omega⟩) p,
     @pSw2 g k padLen (@gi g k ⟨t.val, by have := t.isLt; omega⟩)
       (@gx g k ⟨t.val, by have := t.isLt; omega⟩) p) ∈ absBase g k padLen hM := by
  unfold absBase
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_image.mpr ⟨(t, p), mem_univ _, rfl⟩))))))

lemma mem_absBase_act1 {g k padLen : ℕ} (hM : 0 < g * k) (t : Fin (g * k)) (c : Fin 2) :
    (@pPerm1 g k padLen (gi t) (gx t) c, @pSw1 g k padLen (gi t) (gx t) ⟨2 * c.val, by omega⟩) ∈
      absBase g k padLen hM := by
  unfold absBase
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(t, c), mem_univ _, rfl⟩))))))))

lemma mem_absBase_act2 {g k padLen : ℕ} (hM : 0 < g * k) (t : Fin (g * k)) (c : Fin 2) :
    (@pSwY g k padLen (gi t) (gx t) c, @pPerm1 g k padLen (gi t) (gx t) c) ∈
      absBase g k padLen hM := by
  unfold absBase
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(t, c), mem_univ _, rfl⟩))))))))

lemma mem_absBase_act3 {g k padLen : ℕ} (hM : 0 < g * k) (t : Fin (g * k)) (c : Fin 2) :
    (@pPerm2 g k padLen (gi t) (gx t) c, @pSwY g k padLen (gi t) (gx t) c) ∈
      absBase g k padLen hM := by
  unfold absBase
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(t, c), mem_univ _, rfl⟩)))))))

lemma mem_absBase_act4 {g k padLen : ℕ} (hM : 0 < g * k) (t : Fin (g * k)) (c : Fin 2) :
    (@pSw2 g k padLen (gi t) (gx t) ⟨2 * c.val, by omega⟩, @pPerm2 g k padLen (gi t) (gx t) c) ∈
      absBase g k padLen hM := by
  unfold absBase
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_union_right _ (mem_image.mpr ⟨(t, c), mem_univ _, rfl⟩))))))

lemma mem_absBase_byp1 {g k padLen : ℕ} (hM : 0 < g * k) (t : Fin (g * k)) (c : Fin 2) :
    (@pBypass g k padLen t 0 c, @pSw1 g k padLen (gi t) (gx t) ⟨2 * c.val + 1, by omega⟩) ∈
      absBase g k padLen hM := by
  unfold absBase
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(t, c), mem_univ _, rfl⟩))))))))))

lemma mem_absBase_byp2 {g k padLen : ℕ} (hM : 0 < g * k) (t : Fin (g * k)) (c : Fin 2) :
    (@pBypass g k padLen t 0 c, @pBypass g k padLen t 0 c) ∈ absBase g k padLen hM := by
  unfold absBase
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(t, c), mem_univ _, rfl⟩))))))))))

lemma mem_absBase_byp3 {g k padLen : ℕ} (hM : 0 < g * k) (t : Fin (g * k)) (c : Fin 2) :
    (@pBypass g k padLen t 1 c, @pBypass g k padLen t 0 c) ∈ absBase g k padLen hM := by
  unfold absBase
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_image.mpr ⟨(t, c), mem_univ _, rfl⟩)))))))))

lemma mem_absBase_byp4 {g k padLen : ℕ} (hM : 0 < g * k) (t : Fin (g * k)) (c : Fin 2) :
    (@pBypass g k padLen t 1 c, @pBypass g k padLen t 1 c) ∈ absBase g k padLen hM := by
  unfold absBase
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨(t, c), mem_univ _, rfl⟩))))))))

lemma mem_absBase_byp5 {g k padLen : ℕ} (hM : 0 < g * k) (t : Fin (g * k)) (c : Fin 2) :
    (@pBypass g k padLen t 2 c, @pBypass g k padLen t 1 c) ∈ absBase g k padLen hM := by
  unfold absBase
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨(t, c), mem_univ _, rfl⟩)))))))

lemma mem_absBase_byp6 {g k padLen : ℕ} (hM : 0 < g * k) (t : Fin (g * k)) (c : Fin 2) :
    (@pBypass g k padLen t 2 c, @pBypass g k padLen t 2 c) ∈ absBase g k padLen hM := by
  unfold absBase
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(t, c), mem_univ _, rfl⟩))))))

lemma mem_absBase_byp7 {g k padLen : ℕ} (hM : 0 < g * k) (t : Fin (g * k)) (c : Fin 2) :
    (@pSw2 g k padLen (gi t) (gx t) ⟨2 * c.val + 1, by omega⟩, @pBypass g k padLen t 2 c) ∈
      absBase g k padLen hM := by
  unfold absBase
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_union_right _ (mem_image.mpr ⟨(t, c), mem_univ _, rfl⟩)))))

lemma mem_absBase_cap0 {g k padLen : ℕ} (hM : 0 < g * k) :
    (@pCap g k padLen, @pSw2 g k padLen (gi ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩)
      (gx ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩) 0) ∈ absBase g k padLen hM := by
  unfold absBase; apply mem_union_left; apply mem_union_left; apply mem_union_right; simp

lemma mem_absBase_cap1 {g k padLen : ℕ} (hM : 0 < g * k) :
    (@pCap g k padLen, @pSw2 g k padLen (gi ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩)
      (gx ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩) 1) ∈ absBase g k padLen hM := by
  unfold absBase; apply mem_union_left; apply mem_union_left; apply mem_union_right; simp

lemma mem_absBase_tail0 {g k padLen : ℕ} (hM : 0 < g * k) :
    (@pTail g k padLen 0, @pSw2 g k padLen (gi ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩)
      (gx ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩) 2) ∈ absBase g k padLen hM := by
  unfold absBase; apply mem_union_left; apply mem_union_right; apply mem_union_left; apply mem_union_left; simp

lemma mem_absBase_termSelf {g k padLen : ℕ} (hM : 0 < g * k) (p : Fin 4) :
    (@pTerm g k padLen p, @pTerm g k padLen p) ∈ absBase g k padLen hM := by
  unfold absBase
  apply mem_union_left; apply mem_union_left; apply mem_union_left; apply mem_union_left
  apply mem_union_left; apply mem_union_left; apply mem_union_left
  fin_cases p <;> simp

lemma mem_absBase_termCap {g k padLen : ℕ} (hM : 0 < g * k) (p : Fin 4) (hp : p = 1 ∨ p = 3) :
    (@pTerm g k padLen p, @pCap g k padLen) ∈ absBase g k padLen hM := by
  unfold absBase
  apply mem_union_left; apply mem_union_left; apply mem_union_left; apply mem_union_left
  apply mem_union_left; apply mem_union_left; apply mem_union_left
  rcases hp with rfl | rfl <;> simp

lemma mem_absBase_termSw1 {g k padLen : ℕ} (hM : 0 < g * k) (p : Fin 4) :
    (@pSw1 g k padLen (gi (⟨0, hM⟩ : Fin (g * k))) (gx ⟨0, hM⟩) p, @pTerm g k padLen p) ∈
      absBase g k padLen hM := by
  unfold absBase
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨p, mem_univ _, rfl⟩)))))))

lemma toggle2_eq (x : Fin 2) : (if x = 0 then (1 : Fin 2) else 0) = ⟨1 - x.val, by omega⟩ := by
  fin_cases x <;> decide

lemma trackNode_adj_step {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k))
    (p : Fin 4) (s : Fin (10 * (g * k))) (hs : s.val + 1 < 10 * (g * k)) :
    Adj (absMask (padLen := padLen) hM π z)
      (trackNode (padLen := padLen) hM π z p s)
      (trackNode (padLen := padLen) hM π z p ⟨s.val + 1, hs⟩) := by
  have inBase {e} (he : e ∈ absBase g k padLen hM) : e ∈ absMask (padLen := padLen) hM π z :=
    mem_union_left _ he
  have inP {i e} (he : e ∈ absP (padLen := padLen) i (π i)) : e ∈ absMask (padLen := padLen) hM π z :=
    mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_union_left _ he⟩)
  have inQ {i e} (he : e ∈ absQ (padLen := padLen) i (z i)) : e ∈ absMask (padLen := padLen) hM π z :=
    mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_union_right _ he⟩)
  let t : Fin (g * k) := ⟨s.val / 10, by omega⟩
  have hr : s.val % 10 < 10 := Nat.mod_lt _ (by omega)
  by_cases hr9 : s.val % 10 = 9
  · have hs1div : (s.val + 1) / 10 = t.val + 1 := by dsimp only [t]; omega
    have hs1mod : (s.val + 1) % 10 = 0 := by omega
    have ht1 : t.val + 1 < g * k := by dsimp only [t]; omega
    let t' : Fin (g * k - 1) := ⟨t.val, by omega⟩
    have ht'1 : (⟨t'.val + 1, by have := t'.isLt; omega⟩ : Fin (g * k)) = ⟨(s.val + 1) / 10, by omega⟩ :=
      Fin.ext hs1div.symm
    have ht'0 : (⟨t'.val, by have := t'.isLt; omega⟩ : Fin (g * k)) = t := Fin.ext rfl
    have hstep : laneAt π z ((s.val + 1) / 10) p =
        stepLane (decide (gx t ∈ (z (gi t)).1)) (decide (π (gi t) (gx t) ∈ (z (gi t)).2))
          (laneAt π z t.val p) := by
      rw [hs1div, ← laneAt_succ]
    refine ⟨_, inBase (mem_absBase_link hM t' (laneAt π z ((s.val + 1) / 10) p)), ?_⟩
    right
    unfold trackNode
    dsimp only
    simp only [hr9, hs1mod, ite_true, show (9 : ℕ) ≠ 0 by decide, show (9 : ℕ) ≠ 1 by decide,
      show (9 : ℕ) ≠ 2 by decide, show (9 : ℕ) ≠ 3 by decide, show (9 : ℕ) ≠ 4 by decide,
      show (9 : ℕ) ≠ 5 by decide, show (9 : ℕ) ≠ 6 by decide, show (9 : ℕ) ≠ 7 by decide,
      show (9 : ℕ) ≠ 8 by decide, ite_false]
    rw [hstep, ht'1, ht'0]
    dsimp only [t]
    exact ⟨rfl, rfl⟩
  · have hs1div : (s.val + 1) / 10 = t.val := by dsimp only [t]; omega
    have hteq : (⟨(s.val + 1) / 10, by omega⟩ : Fin (g * k)) = t := Fin.ext hs1div
    rcases (by omega : s.val % 10 = 0 ∨ s.val % 10 = 1 ∨ s.val % 10 = 2 ∨ s.val % 10 = 3 ∨
        s.val % 10 = 4 ∨ s.val % 10 = 5 ∨ s.val % 10 = 6 ∨ s.val % 10 = 7 ∨ s.val % 10 = 8) with
      hr0 | hr0 | hr0 | hr0 | hr0 | hr0 | hr0 | hr0 | hr0
    · have hs1m : (s.val + 1) % 10 = 1 := by omega
      unfold trackNode; dsimp only; simp only [hr0, hs1m, hs1div, ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false]
      refine ⟨(pSw1 (gi t) (gx t) (laneAt π z t.val p),
        pSw1 (gi t) (gx t) (swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p))),
        inQ (by unfold absQ; exact mem_union_left _ (mem_union_left _
          (mem_image_of_mem _ (mem_univ (gx t, laneAt π z t.val p))))), ?_⟩
      left; constructor <;> rfl
    · have hs1m : (s.val + 1) % 10 = 2 := by omega
      unfold trackNode; dsimp only; simp only [hr0, hs1m, hteq, show (1 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true]
      simp only [hs1div]
      by_cases hb : (swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val % 2 = 0
      · simp only [hb, ite_true]
        let c : Fin 2 := ⟨(swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val / 2, by omega⟩
        have h2c : (⟨2 * c.val, by omega⟩ : Fin 4) = swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p) := by
          apply Fin.ext; dsimp [c]; omega
        refine ⟨_, inBase (mem_absBase_act1 hM t c), Or.inr ⟨congrArg (Sum.inr ∘ pSw1 _ _) h2c.symm, rfl⟩⟩
      · simp only [hb, ite_false]
        let c : Fin 2 := ⟨(swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val / 2, by omega⟩
        have h2c : (⟨2 * c.val + 1, by omega⟩ : Fin 4) = swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p) := by
          apply Fin.ext; dsimp [c]; omega
        refine ⟨_, inBase (mem_absBase_byp1 hM t c), Or.inr ⟨congrArg (Sum.inr ∘ pSw1 _ _) h2c.symm, rfl⟩⟩
    · have hs1m : (s.val + 1) % 10 = 3 := by omega
      unfold trackNode; dsimp only; simp only [hr0, hs1m, hteq, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ite_false, ite_true]
      simp only [hs1div]
      by_cases hb : (swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val % 2 = 0
      · have hb' := hb; dsimp only [t] at hb'
        simp only [hb, hb', ite_true]
        let c : Fin 2 := ⟨(swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val / 2, by omega⟩
        exact ⟨_, inP (i := gi t) (mem_union_left _ (mem_image_of_mem _ (mem_univ (gx t, c)))), Or.inl ⟨rfl, rfl⟩⟩
      · have hb' := hb; dsimp only [t] at hb'
        simp only [hb, hb', ite_false]
        let c : Fin 2 := ⟨(swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val / 2, by omega⟩
        refine ⟨_, inBase (mem_absBase_byp2 hM t c), Or.inl ⟨rfl, rfl⟩⟩
    · have hs1m : (s.val + 1) % 10 = 4 := by omega
      unfold trackNode; dsimp only; simp only [hr0, hs1m, hteq, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 0 by decide,
        show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ite_false, ite_true]
      simp only [hs1div]
      by_cases hb : (swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val % 2 = 0
      · have hb' := hb; dsimp only [t] at hb'
        simp only [hb, hb', ite_true]
        let c : Fin 2 := ⟨(swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val / 2, by omega⟩
        obtain ⟨t', ht'⟩ : ∃ t' : Fin (g * k), gi t' = gi t ∧ gx t' = π (gi t) (gx t) :=
          ⟨finProdFinEquiv (gi t, π (gi t) (gx t)), by simp [gi, gx]⟩
        refine ⟨_, inBase (mem_absBase_act2 hM t' c), ?_⟩
        right; rw [ht'.1, ht'.2]; exact ⟨rfl, rfl⟩
      · have hb' := hb; dsimp only [t] at hb'
        simp only [hb, hb', ite_false]
        let c : Fin 2 := ⟨(swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val / 2, by omega⟩
        refine ⟨_, inBase (mem_absBase_byp3 hM t c), Or.inr ⟨rfl, rfl⟩⟩
    · have hs1m : (s.val + 1) % 10 = 5 := by omega
      unfold trackNode; dsimp only; simp only [hr0, hs1m, hteq, show (4 : ℕ) ≠ 0 by decide,
        show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
        show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide,
        show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ite_false, ite_true]
      simp only [hs1div]
      by_cases hb : (swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val % 2 = 0
      · have hb' := hb; dsimp only [t] at hb'
        simp only [hb, hb', ite_true]
        let c : Fin 2 := ⟨(swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val / 2, by omega⟩
        have hif : (if π (gi t) (gx t) ∈ (z (gi t)).2 then (if c = 0 then (1 : Fin 2) else 0) else c) =
            (if decide (π (gi t) (gx t) ∈ (z (gi t)).2) = true then ⟨1 - c.val, by omega⟩ else c) := by
          by_cases hy : π (gi t) (gx t) ∈ (z (gi t)).2
          · simp [hy, toggle2_eq c]
          · simp [hy]
        refine ⟨(pSwY (gi t) (π (gi t) (gx t)) c,
          pSwY (gi t) (π (gi t) (gx t)) (if π (gi t) (gx t) ∈ (z (gi t)).2 then (if c = 0 then 1 else 0) else c)),
          inQ (i := gi t) (by unfold absQ; exact mem_union_left _ (mem_union_right _
            (mem_image_of_mem _ (mem_univ (π (gi t) (gx t), c))))), ?_⟩
        left; rw [hif]; exact ⟨rfl, rfl⟩
      · have hb' := hb; dsimp only [t] at hb'
        simp only [hb, hb', ite_false]
        let c : Fin 2 := ⟨(swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val / 2, by omega⟩
        refine ⟨_, inBase (mem_absBase_byp4 hM t c), Or.inl ⟨rfl, rfl⟩⟩
    · have hs1m : (s.val + 1) % 10 = 6 := by omega
      unfold trackNode; dsimp only; simp only [hr0, hs1m, hteq, show (5 : ℕ) ≠ 0 by decide,
        show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide,
        show (5 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide,
        show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide,
        show (6 : ℕ) ≠ 5 by decide, ite_false, ite_true]
      simp only [hs1div]
      by_cases hb : (swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val % 2 = 0
      · have hb' := hb; dsimp only [t] at hb'
        simp only [hb, hb', ite_true]
        let c : Fin 2 := ⟨(swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val / 2, by omega⟩
        let c' : Fin 2 := if decide (π (gi t) (gx t) ∈ (z (gi t)).2) = true then ⟨1 - c.val, by omega⟩ else c
        obtain ⟨t', ht'⟩ : ∃ t' : Fin (g * k), gi t' = gi t ∧ gx t' = π (gi t) (gx t) :=
          ⟨finProdFinEquiv (gi t, π (gi t) (gx t)), by simp [gi, gx]⟩
        refine ⟨_, inBase (mem_absBase_act3 hM t' c'), ?_⟩
        right; rw [ht'.1, ht'.2]; exact ⟨rfl, rfl⟩
      · have hb' := hb; dsimp only [t] at hb'
        simp only [hb, hb', ite_false]
        let c : Fin 2 := ⟨(swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val / 2, by omega⟩
        refine ⟨_, inBase (mem_absBase_byp5 hM t c), Or.inr ⟨rfl, rfl⟩⟩
    · have hs1m : (s.val + 1) % 10 = 7 := by omega
      unfold trackNode; dsimp only; simp only [hr0, hs1m, hteq, show (6 : ℕ) ≠ 0 by decide,
        show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 3 by decide,
        show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 0 by decide,
        show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide,
        show (7 : ℕ) ≠ 4 by decide, show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide, ite_false, ite_true]
      simp only [hs1div]
      by_cases hb : (swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val % 2 = 0
      · have hb' := hb; dsimp only [t] at hb'
        simp only [hb, hb', ite_true]
        let c : Fin 2 := ⟨(swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val / 2, by omega⟩
        let c' : Fin 2 := if decide (π (gi t) (gx t) ∈ (z (gi t)).2) = true then ⟨1 - c.val, by omega⟩ else c
        exact ⟨_, inP (i := gi t) (mem_union_right _ (mem_image_of_mem _ (mem_univ (gx t, c')))), Or.inl ⟨rfl, rfl⟩⟩
      · have hb' := hb; dsimp only [t] at hb'
        simp only [hb, hb', ite_false]
        let c : Fin 2 := ⟨(swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val / 2, by omega⟩
        refine ⟨_, inBase (mem_absBase_byp6 hM t c), Or.inl ⟨rfl, rfl⟩⟩
    · have hs1m : (s.val + 1) % 10 = 8 := by omega
      unfold trackNode; dsimp only; simp only [hr0, hs1m, hteq, show (7 : ℕ) ≠ 0 by decide,
        show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide,
        show (7 : ℕ) ≠ 4 by decide, show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide,
        show (8 : ℕ) ≠ 0 by decide, show (8 : ℕ) ≠ 1 by decide, show (8 : ℕ) ≠ 2 by decide,
        show (8 : ℕ) ≠ 3 by decide, show (8 : ℕ) ≠ 4 by decide, show (8 : ℕ) ≠ 5 by decide,
        show (8 : ℕ) ≠ 6 by decide, show (8 : ℕ) ≠ 7 by decide, ite_false, ite_true]
      simp only [hs1div]
      by_cases hb : (swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val % 2 = 0
      · have hb' := hb; dsimp only [t] at hb'
        simp only [hb, hb', ite_true]
        let c : Fin 2 := ⟨(swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val / 2, by omega⟩
        let c' : Fin 2 := if decide (π (gi t) (gx t) ∈ (z (gi t)).2) = true then ⟨1 - c.val, by omega⟩ else c
        refine ⟨_, inBase (mem_absBase_act4 hM t c'), Or.inr ⟨rfl, rfl⟩⟩
      · have hb' := hb; dsimp only [t] at hb'
        simp only [hb, hb', ite_false]
        let c : Fin 2 := ⟨(swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)).val / 2, by omega⟩
        refine ⟨_, inBase (mem_absBase_byp7 hM t c), Or.inr ⟨rfl, rfl⟩⟩
    · have hs1m : (s.val + 1) % 10 = 9 := by omega
      unfold trackNode; dsimp only; simp only [hr0, hs1m, show (8 : ℕ) ≠ 0 by decide,
        show (8 : ℕ) ≠ 1 by decide, show (8 : ℕ) ≠ 2 by decide, show (8 : ℕ) ≠ 3 by decide,
        show (8 : ℕ) ≠ 4 by decide, show (8 : ℕ) ≠ 5 by decide, show (8 : ℕ) ≠ 6 by decide,
        show (8 : ℕ) ≠ 7 by decide, show (9 : ℕ) ≠ 0 by decide, show (9 : ℕ) ≠ 1 by decide,
        show (9 : ℕ) ≠ 2 by decide, show (9 : ℕ) ≠ 3 by decide, show (9 : ℕ) ≠ 4 by decide,
        show (9 : ℕ) ≠ 5 by decide, show (9 : ℕ) ≠ 6 by decide, show (9 : ℕ) ≠ 7 by decide,
        show (9 : ℕ) ≠ 8 by decide, ite_false, ite_true]
      rw [hteq]; simp only [hs1div]
      rw [trackNode_step_8]
      refine ⟨_, inQ (by unfold absQ; exact mem_union_right _ (mem_image_of_mem _
        (mem_univ (gx t, swap02 (decide (π (gi t) (gx t) ∈ (z (gi t)).2))
          (swapX (decide (gx t ∈ (z (gi t)).1)) (laneAt π z t.val p)))))), Or.inl ⟨rfl, rfl⟩⟩

def seg {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k))
    (p : Fin 4) : List (Port g k padLen ⊕ Port g k padLen) :=
  (List.finRange (10 * (g * k))).map (trackNode hM π z p)

lemma seg_length {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) (p : Fin 4) :
    (seg (padLen := padLen) hM π z p).length = 10 * (g * k) := by
  simp [seg]

lemma seg_nodup {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) (p : Fin 4) :
    (seg (padLen := padLen) hM π z p).Nodup :=
  (List.nodup_finRange _).map fun a b h =>
    (Prod.ext_iff.mp (@trackNode_inj g k padLen hM π z (p, a) (p, b) h)).2

lemma seg_disjoint {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) {p q : Fin 4} (hpq : p ≠ q) :
    (seg (padLen := padLen) hM π z p).Disjoint (seg (padLen := padLen) hM π z q) := by
  intro v hv hw
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
  obtain ⟨b, _, h⟩ := List.mem_map.mp hw
  exact hpq (Prod.ext_iff.mp (@trackNode_inj g k padLen hM π z (q, b) (p, a) h)).1.symm

lemma seg_head {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) (p : Fin 4) :
    (seg (padLen := padLen) hM π z p).head? = some (.inl (pSw1 (gi ⟨0, hM⟩) (gx ⟨0, hM⟩) p)) := by
  have hpos : 0 < 10 * (g * k) := Nat.mul_pos (by decide) hM
  have h0 : List.finRange (10 * (g * k)) = ⟨0, hpos⟩ :: (List.finRange (10 * (g * k))).tail := by
    have hne : List.finRange (10 * (g * k)) ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_finRange, List.length_nil] at this; omega
    conv_lhs => rw [← List.cons_head_tail hne]
    congr 1
    rw [List.head_eq_getElem, List.getElem_finRange]
    rfl
  unfold seg
  rw [h0, List.map_cons, List.head?_cons]
  congr 1
  unfold trackNode
  simp [laneAt]

lemma seg_last {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) (p : Fin 4) :
    (seg (padLen := padLen) hM π z p).getLast? =
      some (.inr (pSw2 (gi ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩)
        (gx ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩) (laneAt π z (g * k) p))) := by
  have hpos : 0 < 10 * (g * k) := Nat.mul_pos (by decide) hM
  have hne : (seg (padLen := padLen) hM π z p) ≠ [] := by
    intro h; have := congrArg List.length h; rw [seg_length, List.length_nil] at this; omega
  rw [List.getLast?_eq_some_getLast hne]
  congr 1
  rw [List.getLast_eq_getElem]
  unfold seg
  simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
  let sLast : Fin (10 * (g * k)) := ⟨10 * (g * k) - 1, by omega⟩
  change trackNode hM π z p sLast = _
  unfold trackNode
  dsimp only
  have hsdiv : sLast.val / 10 = g * k - 1 := by dsimp [sLast]; omega
  have hsmod : sLast.val % 10 = 9 := by dsimp [sLast]; omega
  have htlast : (⟨sLast.val / 10, by omega⟩ : Fin (g * k)) = ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩ :=
    Fin.ext hsdiv
  simp only [hsmod, show (9 : ℕ) ≠ 0 by decide, show (9 : ℕ) ≠ 1 by decide, show (9 : ℕ) ≠ 2 by decide,
    show (9 : ℕ) ≠ 3 by decide, show (9 : ℕ) ≠ 4 by decide, show (9 : ℕ) ≠ 5 by decide,
    show (9 : ℕ) ≠ 6 by decide, show (9 : ℕ) ≠ 7 by decide, show (9 : ℕ) ≠ 8 by decide, ite_false]
  simp only [hsdiv]
  have hlane : laneAt π z (g * k) p =
      stepLane (decide (gx ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩ ∈ (z (gi ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩)).1))
        (decide (π (gi ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩) (gx ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩) ∈
          (z (gi ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩)).2))
        (laneAt π z (g * k - 1) p) := by
    have hsucc : (g * k - 1) + 1 = g * k := Nat.sub_add_cancel hM
    conv_lhs => rw [← hsucc]
    exact laneAt_succ π z ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩ p
  change Sum.inr (pSw2 _ _ (stepLane _ _ _)) = _
  rw [← hlane]

lemma seg_chain {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) (p : Fin 4) :
    (seg (padLen := padLen) hM π z p).IsChain (Adj (absMask (padLen := padLen) hM π z)) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [seg, List.length_map, List.length_finRange] at hi
  simp only [seg, List.getElem_map, List.getElem_finRange]
  exact trackNode_adj_step hM π z p ⟨i, by omega⟩ (by omega)

lemma seg_tags {g k padLen : ℕ} {hM : 0 < g * k}
    {π : Fin g → Equiv.Perm (Fin k)}
    {z : Fin g → Finset (Fin k) × Finset (Fin k)} {p : Fin 4}
    {v : Port g k padLen ⊕ Port g k padLen} (hv : v ∈ seg hM π z p) :
    let tg := portTag (Sum.elim id id v)
    tg = 2 ∨ tg = 3 ∨ tg = 4 ∨ tg = 5 ∨ tg = 6 ∨ tg = 7 := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hv
  unfold trackNode
  dsimp only
  have hmod : s.val % 10 < 10 := Nat.mod_lt _ (by omega)
  rcases (by omega : s.val % 10 = 0 ∨ s.val % 10 = 1 ∨ s.val % 10 = 2 ∨ s.val % 10 = 3 ∨
      s.val % 10 = 4 ∨ s.val % 10 = 5 ∨ s.val % 10 = 6 ∨ s.val % 10 = 7 ∨
      s.val % 10 = 8 ∨ s.val % 10 = 9) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
    simp only [hr, ite_true, ite_false, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 0 by decide,
      show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide,
      show (5 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide,
      show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide,
      show (6 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 1 by decide,
      show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 4 by decide,
      show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide, show (8 : ℕ) ≠ 0 by decide,
      show (8 : ℕ) ≠ 1 by decide, show (8 : ℕ) ≠ 2 by decide, show (8 : ℕ) ≠ 3 by decide,
      show (8 : ℕ) ≠ 4 by decide, show (8 : ℕ) ≠ 5 by decide, show (8 : ℕ) ≠ 6 by decide,
      show (8 : ℕ) ≠ 7 by decide, show (9 : ℕ) ≠ 0 by decide, show (9 : ℕ) ≠ 1 by decide,
      show (9 : ℕ) ≠ 2 by decide, show (9 : ℕ) ≠ 3 by decide, show (9 : ℕ) ≠ 4 by decide,
      show (9 : ℕ) ≠ 5 by decide, show (9 : ℕ) ≠ 6 by decide, show (9 : ℕ) ≠ 7 by decide,
      show (9 : ℕ) ≠ 8 by decide]
  · simp [portTag_pSw1]
  · simp [portTag_pSw1]
  · split_ifs <;> simp [portTag_pPerm1, portTag_pBypass]
  · split_ifs <;> simp [portTag_pPerm1, portTag_pBypass]
  · split_ifs <;> simp [portTag_pSwY, portTag_pBypass]
  · split_ifs <;> simp [portTag_pSwY, portTag_pBypass]
  · split_ifs <;> simp [portTag_pPerm2, portTag_pBypass]
  · split_ifs <;> simp [portTag_pPerm2, portTag_pBypass]
  · simp [portTag_pSw2]
  · simp [portTag_pSw2]

lemma list_chain_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hlink : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, R a b) :
    (l₁ ++ l₂).IsChain R := by
  rw [List.isChain_iff_getElem] at h₁ h₂ ⊢
  intro i hi
  by_cases hi1 : i + 1 < l₁.length
  · have hlt : i < l₁.length := by omega
    simpa [List.getElem_append_left hlt, List.getElem_append_left hi1] using h₁ i hi1
  · by_cases hi2 : i < l₁.length
    · have hl2 : 0 < l₂.length := by simp only [List.length_append] at hi; omega
      have heqi : i = l₁.length - 1 := by omega
      have ha : l₁.getLast? = some l₁[i] := by
        rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)), List.getLast_eq_getElem]
        simp [heqi]
      have hb : l₂.head? = some l₂[0] := by cases l₂ with | nil => simp at hl2 | cons b bs => rfl
      rw [List.getElem_append_left hi2, List.getElem_append_right (by omega)]
      simp only [show i + 1 - l₁.length = 0 by omega]
      exact hlink _ ha _ hb
    · have hj : i + 1 - l₁.length < l₂.length := by simp only [List.length_append] at hi; omega
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have heq : i - l₁.length + 1 = i + 1 - l₁.length := by omega
      simpa [heq] using h₂ (i - l₁.length) (by omega)

lemma list_chain_reverse {α : Type*} {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a)
    {l : List α} (h : l.IsChain R) : l.reverse.IsChain R := by
  rw [List.isChain_reverse]
  exact h.imp (fun {a b} hab => hsym a b hab)

def tailList (g k padLen : ℕ) : List (Port g k padLen ⊕ Port g k padLen) :=
  (List.finRange (10 * (g * k) + 3)).flatMap (fun u => [.inl (pTail u), .inr (pTail u)])

lemma tailList_length (g k padLen : ℕ) :
    (tailList g k padLen).length = 2 * (10 * (g * k) + 3) := by
  simp [tailList, List.length_flatMap]; omega

lemma tailList_nodup (g k padLen : ℕ) : (tailList g k padLen).Nodup := by
  unfold tailList
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro u _
    simp [List.nodup_cons]
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_finRange] at hi hj
    simp only [List.getElem_finRange]
    intro v hv1 hv2
    have hne : (⟨i, hi⟩ : Fin (10 * (g * k) + 3)) ≠ ⟨j, hj⟩ := by
      intro h; exact absurd (congrArg Fin.val h) (Nat.ne_of_lt hij)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · exact hne (pTail_inj.mp (Sum.inl.inj h))
    · simp at h
    · simp at h
    · exact hne (pTail_inj.mp (Sum.inr.inj h))

lemma tailList_head (g k padLen : ℕ) :
    (tailList g k padLen).head? = some (.inl (pTail 0)) := by
  have hne : List.finRange (10 * (g * k) + 3) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this
  have h0 : List.finRange (10 * (g * k) + 3) = 0 :: (List.finRange (10 * (g * k) + 3)).tail := by
    conv_lhs => rw [← List.cons_head_tail hne]
    congr 1; rw [List.head_eq_getElem, List.getElem_finRange]; rfl
  unfold tailList
  rw [h0, List.flatMap_cons]
  simp

lemma tailList_last (g k padLen : ℕ) :
    (tailList g k padLen).getLast? = some (.inr (pTail (Fin.last (10 * (g * k) + 2)))) := by
  let L := List.finRange (10 * (g * k) + 3)
  have hL : L.length = 10 * (g * k) + 3 := List.length_finRange
  have hsplit : L = L.take (10 * (g * k) + 2) ++ [Fin.last (10 * (g * k) + 2)] := by
    have htake : L = L.take (10 * (g * k) + 2) ++ L.drop (10 * (g * k) + 2) := (List.take_append_drop _ _).symm
    conv_lhs => rw [htake]
    congr 1
    rw [List.drop_eq_getElem_cons (i := 10 * (g * k) + 2) (by omega)]
    have hdrop : L.drop (10 * (g * k) + 2 + 1) = [] := by
      rw [List.drop_eq_nil_iff]; omega
    rw [hdrop]
    simp [L, Fin.ext_iff]
  unfold tailList
  conv_lhs => rw [show List.finRange (10 * (g * k) + 3) = L from rfl, hsplit, List.flatMap_append]
  rw [List.getLast?_append_of_ne_nil _ (by simp)]
  simp

lemma tailList_chain {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) :
    (tailList g k padLen).IsChain (Adj (absMask (padLen := padLen) hM π z)) := by
  have inBase {e} (he : e ∈ absBase g k padLen hM) : e ∈ absMask (padLen := padLen) hM π z :=
    mem_union_left _ he
  unfold tailList
  have hne : ([] : List (Port g k padLen ⊕ Port g k padLen)) ∉
      (List.finRange (10 * (g * k) + 3)).map (fun u => [Sum.inl (pTail u), Sum.inr (pTail u)]) := by
    intro h; obtain ⟨_, _, eq⟩ := List.mem_map.mp h; simp at eq
  have hflat : (List.finRange (10 * (g * k) + 3)).flatMap
        (fun u => ([Sum.inl (@pTail g k padLen u), Sum.inr (@pTail g k padLen u)] : List (Port g k padLen ⊕ Port g k padLen))) =
      ((List.finRange (10 * (g * k) + 3)).map
        (fun u => ([Sum.inl (@pTail g k padLen u), Sum.inr (@pTail g k padLen u)] : List (Port g k padLen ⊕ Port g k padLen)))).flatten := by
    simp [List.flatMap_def]
  rw [hflat, List.isChain_flatten hne]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
    simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
    refine ⟨_, inBase (by unfold absBase; exact mem_union_left _ (mem_union_right _
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ u)))))), Or.inl ⟨rfl, rfl⟩⟩
  · rw [List.isChain_map, List.isChain_iff_getElem]
    intro i hi x hx y hy
    simp only [List.length_finRange] at hi
    simp only [List.getElem_finRange] at hx hy
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_some_iff] at hx
    simp only [List.head?_cons, Option.mem_some_iff] at hy
    subst hx; subst hy
    let u : Fin (10 * (g * k) + 2) := ⟨i, by omega⟩
    have hu1 : u.castSucc = ⟨i, by omega⟩ := rfl
    have hu2 : u.succ = ⟨i + 1, by omega⟩ := rfl
    refine ⟨_, inBase (by unfold absBase; exact mem_union_left _ (mem_union_right _
      (mem_union_right _ (mem_image_of_mem _ (mem_univ u))))), Or.inr ?_⟩
    rw [hu1, hu2]
    exact ⟨rfl, rfl⟩

lemma tailList_tags {g k padLen : ℕ} {v : Port g k padLen ⊕ Port g k padLen}
    (hv : v ∈ tailList g k padLen) : portTag (Sum.elim id id v) = 9 := by
  unfold tailList at hv
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hv
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
  rcases hu with rfl | rfl <;> exact portTag_pTail u

def padList (g k padLen : ℕ) (b : Bool) : List (Port g k padLen ⊕ Port g k padLen) :=
  (List.finRange padLen).flatMap (fun j => [.inl (pPad b j), .inr (pPad b j)]) ++
  [.inl (pExit b), .inr (pExit b)]

lemma padList_length (g k padLen : ℕ) (b : Bool) :
    (padList g k padLen b).length = 2 * padLen + 2 := by
  simp [padList, List.length_flatMap]; omega

lemma padList_nodup (g k padLen : ℕ) (b : Bool) : (padList g k padLen b).Nodup := by
  unfold padList
  rw [List.nodup_append]
  refine ⟨?_, by simp [List.nodup_cons], ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ => by simp [List.nodup_cons], ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_finRange] at hi hj
    simp only [List.getElem_finRange]
    intro v hv1 hv2
    have hne : (⟨i, hi⟩ : Fin padLen) ≠ ⟨j, hj⟩ := fun h => absurd (congrArg Fin.val h) (Nat.ne_of_lt hij)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · exact hne (pPad_inj.mp (Sum.inl.inj h)).2
    · simp at h
    · simp at h
    · exact hne (pPad_inj.mp (Sum.inr.inj h)).2
  · intro v hv1 w hw2 eq
    subst eq
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hv1
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj hw2
    rcases hj with rfl | rfl <;> rcases hw2 with h | h
    · have ht := congrArg (fun x => portTag (Sum.elim id id x)) h
      simp only [Sum.elim_inl, id_eq, portTag_pPad, portTag_pExit] at ht; exact absurd ht (by decide)
    · simp at h
    · simp at h
    · have ht := congrArg (fun x => portTag (Sum.elim id id x)) h
      simp only [Sum.elim_inr, id_eq, portTag_pPad, portTag_pExit] at ht; exact absurd ht (by decide)

lemma padList_head (g k padLen : ℕ) (b : Bool) :
    (padList g k padLen b).head? =
      some (.inl (if h : 0 < padLen then pPad b ⟨0, h⟩ else pExit b)) := by
  unfold padList
  by_cases h : 0 < padLen
  · have hne : List.finRange padLen ≠ [] := by intro he; have := congrArg List.length he; simp at this; omega
    have h0 : List.finRange padLen = ⟨0, h⟩ :: (List.finRange padLen).tail := by
      conv_lhs => rw [← List.cons_head_tail hne]
      congr 1; rw [List.head_eq_getElem, List.getElem_finRange]; rfl
    rw [h0, List.flatMap_cons]
    simp [h]
  · have h0 : padLen = 0 := by omega
    subst h0
    simp

lemma padList_last (g k padLen : ℕ) (b : Bool) :
    (padList g k padLen b).getLast? = some (.inr (pExit b)) := by
  unfold padList
  rw [List.getLast?_append_of_ne_nil _ (by simp)]
  simp

lemma padList_chain {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) (b : Bool) :
    (padList g k padLen b).IsChain (Adj (absMask (padLen := padLen) hM π z)) := by
  have inBase {e} (he : e ∈ absBase g k padLen hM) : e ∈ absMask (padLen := padLen) hM π z :=
    mem_union_left _ he
  unfold padList
  have hexit : ([.inl (@pExit g k padLen b), .inr (pExit b)] : List _).IsChain (Adj (absMask (padLen := padLen) hM π z)) := by
    simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
    refine ⟨(pExit b, pExit b), inBase (by
      unfold absBase; apply mem_union_right; apply mem_union_right
      cases b <;> simp), Or.inl ⟨rfl, rfl⟩⟩
  by_cases h : 0 < padLen
  · apply list_chain_append _ hexit
    · intro x hx y hy
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      subst hy
      have hsplit : List.finRange padLen = (List.finRange padLen).take (padLen - 1) ++ [⟨padLen - 1, Nat.sub_lt h zero_lt_one⟩] := by
        have ht := (List.take_append_drop (padLen - 1) (List.finRange padLen)).symm
        conv_lhs => rw [ht]
        congr 1
        rw [List.drop_eq_getElem_cons (i := padLen - 1) (by simp; omega)]
        have hdrop : (List.finRange padLen).drop (padLen - 1 + 1) = [] := by
          rw [List.drop_eq_nil_iff]; simp; omega
        rw [hdrop]
        simp
      rw [hsplit, List.flatMap_append, List.getLast?_append_of_ne_nil _ (by simp)] at hx
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getLast?_cons_cons,
        List.getLast?_singleton, Option.mem_some_iff] at hx
      subst hx
      refine ⟨(pExit b, pPad b ⟨padLen - 1, Nat.sub_lt h zero_lt_one⟩), inBase (by
        unfold absBase; apply mem_union_right; apply mem_union_right
        cases b <;> simp [h]), Or.inr ⟨rfl, rfl⟩⟩
    · have hne : ([] : List (Port g k padLen ⊕ Port g k padLen)) ∉
          (List.finRange padLen).map (fun j => [Sum.inl (pPad b j), Sum.inr (pPad b j)]) := by
        intro hm; obtain ⟨_, _, eq⟩ := List.mem_map.mp hm; simp at eq
      have hflat : (List.finRange padLen).flatMap
            (fun j => ([Sum.inl (@pPad g k padLen b j), Sum.inr (@pPad g k padLen b j)] : List (Port g k padLen ⊕ Port g k padLen))) =
          ((List.finRange padLen).map
            (fun j => ([Sum.inl (@pPad g k padLen b j), Sum.inr (@pPad g k padLen b j)] : List (Port g k padLen ⊕ Port g k padLen)))).flatten := by
        simp [List.flatMap_def]
      rw [hflat, List.isChain_flatten hne]
      refine ⟨?_, ?_⟩
      · intro l hl
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
        simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
        refine ⟨(pPad b j, pPad b j), inBase (by
          unfold absBase; apply mem_union_right; apply mem_union_left
          dsimp only; simp only [h, dite_true]
          exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ (b, j))))), Or.inl ⟨rfl, rfl⟩⟩
      · rw [List.isChain_map, List.isChain_iff_getElem]
        intro i hi x hx y hy
        simp only [List.length_finRange] at hi
        simp only [List.getElem_finRange] at hx hy
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_some_iff] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        subst hx; subst hy
        let j : Fin (padLen - 1) := ⟨i, by omega⟩
        refine ⟨(pPad b ⟨j.val + 1, by have := j.isLt; omega⟩, pPad b ⟨j.val, by have := j.isLt; omega⟩), inBase (by
          unfold absBase; apply mem_union_right; apply mem_union_left
          dsimp only; simp only [h, dite_true]
          exact mem_union_right _ (mem_image_of_mem _ (mem_univ (b, j)))), Or.inr ?_⟩
        simp [j]
  · have h0 : padLen = 0 := by omega
    subst h0
    simpa [padList] using hexit

lemma padList_mem_bool {g k padLen : ℕ} {b b' : Bool} {v : Port g k padLen ⊕ Port g k padLen}
    (hv : v ∈ padList g k padLen b) (hv' : v ∈ padList g k padLen b') : b = b' := by
  unfold padList at hv hv'
  rcases List.mem_append.mp hv with h1 | h1 <;> rcases List.mem_append.mp hv' with h2 | h2
  · obtain ⟨j1, _, hj1⟩ := List.mem_flatMap.mp h1
    obtain ⟨j2, _, hj2⟩ := List.mem_flatMap.mp h2
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj1 hj2
    rcases hj1 with rfl | rfl <;> rcases hj2 with h | h
    · exact (pPad_inj.mp (Sum.inl.inj h)).1
    · simp at h
    · simp at h
    · exact (pPad_inj.mp (Sum.inr.inj h)).1
  · obtain ⟨j1, _, hj1⟩ := List.mem_flatMap.mp h1
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj1 h2
    rcases hj1 with rfl | rfl <;> rcases h2 with h | h
    · have ht := congrArg (fun x => portTag (Sum.elim id id x)) h
      simp only [Sum.elim_inl, id_eq, portTag_pPad, portTag_pExit] at ht; exact absurd ht (by decide)
    · simp at h
    · simp at h
    · have ht := congrArg (fun x => portTag (Sum.elim id id x)) h
      simp only [Sum.elim_inr, id_eq, portTag_pPad, portTag_pExit] at ht; exact absurd ht (by decide)
  · obtain ⟨j2, _, hj2⟩ := List.mem_flatMap.mp h2
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1 hj2
    rcases h1 with rfl | rfl <;> rcases hj2 with h | h
    · have ht := congrArg (fun x => portTag (Sum.elim id id x)) h
      simp only [Sum.elim_inl, id_eq, portTag_pExit, portTag_pPad] at ht; exact absurd ht (by decide)
    · simp at h
    · simp at h
    · have ht := congrArg (fun x => portTag (Sum.elim id id x)) h
      simp only [Sum.elim_inr, id_eq, portTag_pExit, portTag_pPad] at ht; exact absurd ht (by decide)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact pExit_inj (Sum.inl.inj h)
    · simp at h
    · simp at h
    · exact pExit_inj (Sum.inr.inj h)

lemma padList_tags {g k padLen : ℕ} {b : Bool} {v : Port g k padLen ⊕ Port g k padLen}
    (hv : v ∈ padList g k padLen b) :
    portTag (Sum.elim id id v) = 1 ∨ portTag (Sum.elim id id v) = 10 := by
  unfold padList at hv
  rcases List.mem_append.mp hv with h1 | h2
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h1
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl <;> (right; exact portTag_pPad b j)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h2
    rcases h2 with rfl | rfl <;> (left; exact portTag_pExit b)

def mainCapLoop {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) : List (Port g k padLen ⊕ Port g k padLen) :=
  let p1 := (laneAt π z (g * k)).symm 1
  let p3 := (laneAt π z (g * k)).symm 3
  [.inl pCap] ++ (seg hM π z p1).reverse ++
  [.inr (pTerm p1), .inl (pTerm p1), .inr pCap, .inl (pTerm p3), .inr (pTerm p3)] ++
  seg hM π z p3

lemma mainCapLoop_length {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) :
    (mainCapLoop (padLen := padLen) hM π z).length = 20 * (g * k) + 6 := by
  simp [mainCapLoop, seg_length]
  omega

lemma mainCapLoop_head {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) :
    (mainCapLoop (padLen := padLen) hM π z).head? = some (.inl pCap) := by
  simp [mainCapLoop]

lemma mainCapLoop_last {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) :
    (mainCapLoop (padLen := padLen) hM π z).getLast? =
      some (.inr (pSw2 (gi ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩)
        (gx ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩) 3)) := by
  unfold mainCapLoop
  have hne : seg (padLen := padLen) hM π z ((laneAt π z (g * k)).symm 3) ≠ [] := by
    intro h; have := congrArg List.length h; rw [seg_length, List.length_nil] at this; omega
  rw [List.getLast?_append_of_ne_nil _ hne, seg_last]
  simp

lemma laneAt_symm_1_3 {g k : ℕ} (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) :
    ((laneAt π z (g * k)).symm 1 = 1 ∧ (laneAt π z (g * k)).symm 3 = 3) ∨
    ((laneAt π z (g * k)).symm 1 = 3 ∧ (laneAt π z (g * k)).symm 3 = 1) := by
  rcases laneAt_3_of_1 π z (g * k) with ⟨h1, h3⟩ | ⟨h1, h3⟩
  · left; exact ⟨(Equiv.symm_apply_eq _).mpr h1.symm, (Equiv.symm_apply_eq _).mpr h3.symm⟩
  · right; exact ⟨(Equiv.symm_apply_eq _).mpr h3.symm, (Equiv.symm_apply_eq _).mpr h1.symm⟩

lemma mainCapLoop_chain {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) :
    (mainCapLoop (padLen := padLen) hM π z).IsChain (Adj (absMask (padLen := padLen) hM π z)) := by
  have inBase {e} (he : e ∈ absBase g k padLen hM) : e ∈ absMask (padLen := padLen) hM π z :=
    mem_union_left _ he
  set p1 := (laneAt π z (g * k)).symm 1
  set p3 := (laneAt π z (g * k)).symm 3
  have hp1 : laneAt π z (g * k) p1 = 1 := Equiv.apply_symm_apply _ _
  have hp3 : laneAt π z (g * k) p3 = 3 := Equiv.apply_symm_apply _ _
  have hsym := laneAt_symm_1_3 π z
  have hrev : (seg (padLen := padLen) hM π z p1).reverse.IsChain (Adj (absMask (padLen := padLen) hM π z)) :=
    list_chain_reverse (fun _ _ h => adj_sym h) (seg_chain hM π z p1)
  have hrev_head : (seg (padLen := padLen) hM π z p1).reverse.head? =
      some (.inr (pSw2 (gi ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩)
        (gx ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩) 1)) := by
    rw [List.head?_reverse, seg_last, hp1]
  have hrev_last : (seg (padLen := padLen) hM π z p1).reverse.getLast? =
      some (.inl (pSw1 (gi ⟨0, hM⟩) (gx ⟨0, hM⟩) p1)) := by
    rw [List.getLast?_reverse, seg_head]
  have hpart1 : ([Sum.inl (@pCap g k padLen)] ++ (seg hM π z p1).reverse).IsChain
      (Adj (absMask (padLen := padLen) hM π z)) := by
    apply list_chain_append (List.IsChain.singleton _) hrev
    intro x hx y hy
    simp only [List.getLast?_singleton, Option.mem_some_iff] at hx
    rw [hrev_head, Option.mem_some_iff] at hy
    subst hx; subst hy
    exact ⟨_, inBase (mem_absBase_cap1 hM), Or.inl ⟨rfl, rfl⟩⟩
  have hmid : ([Sum.inr (@pTerm g k padLen p1), Sum.inl (pTerm p1), Sum.inr pCap, Sum.inl (pTerm p3), Sum.inr (pTerm p3)] :
      List _).IsChain (Adj (absMask (padLen := padLen) hM π z)) := by
    simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
    have hp1or : p1 = 1 ∨ p1 = 3 := by rcases hsym with ⟨a, _⟩ | ⟨a, _⟩ <;> [left; right] <;> exact a
    have hp3or : p3 = 1 ∨ p3 = 3 := by rcases hsym with ⟨_, b⟩ | ⟨_, b⟩ <;> [right; left] <;> exact b
    refine ⟨⟨_, inBase (mem_absBase_termSelf hM p1), Or.inr ⟨rfl, rfl⟩⟩,
      ⟨_, inBase (mem_absBase_termCap hM p1 hp1or), Or.inl ⟨rfl, rfl⟩⟩,
      ⟨_, inBase (mem_absBase_termCap hM p3 hp3or), Or.inr ⟨rfl, rfl⟩⟩,
      ⟨_, inBase (mem_absBase_termSelf hM p3), Or.inl ⟨rfl, rfl⟩⟩⟩
  have hpart2 : (([Sum.inl (@pCap g k padLen)] ++ (seg hM π z p1).reverse) ++
      [Sum.inr (pTerm p1), Sum.inl (pTerm p1), Sum.inr pCap, Sum.inl (pTerm p3), Sum.inr (pTerm p3)]).IsChain
      (Adj (absMask (padLen := padLen) hM π z)) := by
    apply list_chain_append hpart1 hmid
    intro x hx y hy
    have hne : (seg (padLen := padLen) hM π z p1).reverse ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_reverse, seg_length, List.length_nil] at this
      exact absurd this (Nat.ne_of_gt (Nat.mul_pos (by decide) hM))
    rw [List.getLast?_append_of_ne_nil _ hne, hrev_last, Option.mem_some_iff] at hx
    simp only [List.head?_cons, Option.mem_some_iff] at hy
    subst hx; subst hy
    exact ⟨_, inBase (mem_absBase_termSw1 hM p1), Or.inl ⟨rfl, rfl⟩⟩
  unfold mainCapLoop
  apply list_chain_append hpart2 (seg_chain hM π z p3)
  intro x hx y hy
  rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_some_iff] at hx
  rw [seg_head, Option.mem_some_iff] at hy
  subst hx; subst hy
  exact ⟨_, inBase (mem_absBase_termSw1 hM p3), Or.inr ⟨rfl, rfl⟩⟩

lemma mainCapLoop_nodup_and_tags {g k padLen : ℕ} (hM : 0 < g * k)
    (π : Fin g → Equiv.Perm (Fin k))
    (z : Fin g → Finset (Fin k) × Finset (Fin k)) :
    (mainCapLoop (padLen := padLen) hM π z).Nodup ∧
    (∀ v ∈ mainCapLoop (padLen := padLen) hM π z,
      let tg := portTag (Sum.elim id id v)
      tg = 0 ∨ tg = 2 ∨ tg = 3 ∨ tg = 4 ∨ tg = 5 ∨ tg = 6 ∨ tg = 7 ∨ tg = 8) ∧
    (∀ b : Bool, Sum.inl (@pTerm g k padLen (if b then 2 else 0)) ∉ mainCapLoop (padLen := padLen) hM π z ∧
      Sum.inr (@pTerm g k padLen (if b then 2 else 0)) ∉ mainCapLoop (padLen := padLen) hM π z) ∧
    (∀ v ∈ mainCapLoop (padLen := padLen) hM π z, v ∉ seg hM π z 0 ∧ v ∉ seg hM π z 2) := by
  set p1 := (laneAt π z (g * k)).symm 1
  set p3 := (laneAt π z (g * k)).symm 3
  have hp13 : p1 ≠ p3 := fun h => by have := congrArg (laneAt π z (g * k)) h; simp [p1, p3] at this
  have hsym := laneAt_symm_1_3 π z
  have hp1_13 : p1 = 1 ∨ p1 = 3 := by rcases hsym with ⟨a, _⟩ | ⟨a, _⟩ <;> [left; right] <;> exact a
  have hp3_13 : p3 = 1 ∨ p3 = 3 := by rcases hsym with ⟨_, b⟩ | ⟨_, b⟩ <;> [right; left] <;> exact b
  have hp1_0 : p1 ≠ 0 := by rcases hp1_13 with h | h <;> simp [h]
  have hp1_2 : p1 ≠ 2 := by rcases hp1_13 with h | h <;> simp [h]
  have hp3_0 : p3 ≠ 0 := by rcases hp3_13 with h | h <;> simp [h]
  have hp3_2 : p3 ≠ 2 := by rcases hp3_13 with h | h <;> simp [h]
  have hnodup1 : (seg (padLen := padLen) hM π z p1).reverse.Nodup :=
    List.nodup_reverse.mpr (seg_nodup hM π z p1)
  have hcap_ne_term : ∀ p, (@pCap g k padLen) ≠ pTerm p := fun p h => by
    have := congrArg portTag h; rw [portTag_pCap, portTag_pTerm] at this; exact absurd this (by decide)
  have hmid_nd : ([Sum.inr (@pTerm g k padLen p1), Sum.inl (@pTerm g k padLen p1), Sum.inr pCap, Sum.inl (pTerm p3), Sum.inr (pTerm p3)] : List (Port g k padLen ⊕ Port g k padLen)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨by simp, fun h => hcap_ne_term p1 (Sum.inr.inj h).symm,
        by simp, fun h => hp13 (pTerm_inj (Sum.inr.inj h))⟩,
      ⟨by simp, fun h => hp13 (pTerm_inj (Sum.inl.inj h)), by simp⟩,
      ⟨by simp, fun h => hcap_ne_term p3 (Sum.inr.inj h)⟩,
      by simp⟩
  have hdisj_seg_mid : ∀ p (v : Port g k padLen ⊕ Port g k padLen),
      v ∈ seg hM π z p → v ∉ [Sum.inr (pTerm p1), Sum.inl (pTerm p1), Sum.inr pCap, Sum.inl (pTerm p3), Sum.inr (pTerm p3)] := by
    intro p v hv hm
    have ht := seg_tags hv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · have hp := portTag_pTerm (g := g) (k := k) (padLen := padLen) p1; simp at ht; omega
    · have hp := portTag_pTerm (g := g) (k := k) (padLen := padLen) p1; simp at ht; omega
    · have hp := portTag_pCap (g := g) (k := k) (padLen := padLen); simp at ht; omega
    · have hp := portTag_pTerm (g := g) (k := k) (padLen := padLen) p3; simp at ht; omega
    · have hp := portTag_pTerm (g := g) (k := k) (padLen := padLen) p3; simp at ht; omega
  have hdisj_cap_seg : ∀ p, Sum.inl (@pCap g k padLen) ∉ seg hM π z p := by
    intro p hv; have ht := seg_tags hv; have hc := portTag_pCap (g := g) (k := k) (padLen := padLen); simp at ht; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold mainCapLoop
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨by simp, hnodup1, ?_⟩, hmid_nd, ?_⟩, seg_nodup hM π z p3, ?_⟩
    · intro v hv1 w hw2 eq; subst eq; simp only [List.mem_singleton] at hv1; subst hv1
      exact hdisj_cap_seg p1 (List.mem_reverse.mp (by simpa [p1] using hw2))
    · intro v hv1 w hw2 eq; subst eq
      rcases List.mem_append.mp hv1 with h | h
      · simp only [List.mem_singleton] at h; subst h
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw2
        rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
        · simp at hw2
        · exact hcap_ne_term p1 (Sum.inl.inj hw2)
        · simp at hw2
        · exact hcap_ne_term p3 (Sum.inl.inj hw2)
        · simp at hw2
      · exact hdisj_seg_mid p1 _ (List.mem_reverse.mp h) hw2
    · intro v hv1 w hw2 eq; subst eq
      rcases List.mem_append.mp hv1 with h | h
      · rcases List.mem_append.mp h with h | h
        · simp only [List.mem_singleton] at h; subst h; exact hdisj_cap_seg p3 hw2
        · exact seg_disjoint hM π z hp13 (List.mem_reverse.mp h) hw2
      · exact hdisj_seg_mid p3 _ hw2 h
  · intro v hv
    unfold mainCapLoop at hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · rcases List.mem_append.mp hv with hv | hv
        · simp only [List.mem_singleton] at hv; subst hv; right; right; right; right; right; right; right; exact portTag_pCap
        · have ht := seg_tags (List.mem_reverse.mp hv); rcases ht with h | h | h | h | h | h <;> simp [h]
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · left; exact portTag_pTerm p1
        · left; exact portTag_pTerm p1
        · right; right; right; right; right; right; right; exact portTag_pCap
        · left; exact portTag_pTerm p3
        · left; exact portTag_pTerm p3
    · have ht := seg_tags hv; rcases ht with h | h | h | h | h | h <;> simp [h]
  · intro b
    have hnot (v : Port g k padLen ⊕ Port g k padLen)
        (hv : v = Sum.inl (pTerm (if b then 2 else 0)) ∨ v = Sum.inr (pTerm (if b then 2 else 0))) :
        v ∉ mainCapLoop (padLen := padLen) hM π z := by
      intro hm
      have hb1 : p1 ≠ (if b then 2 else 0) := by cases b <;> [exact hp1_0; exact hp1_2]
      have hb3 : p3 ≠ (if b then 2 else 0) := by cases b <;> [exact hp3_0; exact hp3_2]
      unfold mainCapLoop at hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · simp only [List.mem_singleton] at hm
            rcases hv with rfl | rfl
            · exact (hcap_ne_term _ (Sum.inl.inj hm).symm).elim
            · simp at hm
          · have ht := seg_tags (List.mem_reverse.mp hm)
            rcases hv with rfl | rfl <;> (have := portTag_pTerm (g := g) (k := k) (padLen := padLen) (if b then 2 else 0); simp at ht; omega)
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
          rcases hv with rfl | rfl <;> rcases hm with hm | hm | hm | hm | hm <;>
            try (simp at hm; done)
          · exact hb1 (pTerm_inj (Sum.inl.inj hm)).symm
          · exact hb3 (pTerm_inj (Sum.inl.inj hm)).symm
          · exact hb1 (pTerm_inj (Sum.inr.inj hm)).symm
          · exact (hcap_ne_term _ (Sum.inr.inj hm).symm).elim
          · exact hb3 (pTerm_inj (Sum.inr.inj hm)).symm
      · have ht := seg_tags hm
        rcases hv with rfl | rfl <;> (have := portTag_pTerm (g := g) (k := k) (padLen := padLen) (if b then 2 else 0); simp at ht; omega)
    exact ⟨hnot _ (Or.inl rfl), hnot _ (Or.inr rfl)⟩
  · intro v hv
    constructor <;> intro hs
    · have ht := seg_tags hs
      unfold mainCapLoop at hv
      rcases List.mem_append.mp hv with hv | hv
      · rcases List.mem_append.mp hv with hv | hv
        · rcases List.mem_append.mp hv with hv | hv
          · simp only [List.mem_singleton] at hv; subst hv; have := portTag_pCap (g := g) (k := k) (padLen := padLen); simp at ht; omega
          · exact seg_disjoint hM π z hp1_0 (List.mem_reverse.mp hv) hs
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · have htp := portTag_pTerm (g := g) (k := k) (padLen := padLen) p1; dsimp only [p1] at htp; simp [htp] at ht
          · have htp := portTag_pTerm (g := g) (k := k) (padLen := padLen) p1; dsimp only [p1] at htp; simp [htp] at ht
          · have htp := portTag_pCap (g := g) (k := k) (padLen := padLen); simp [htp] at ht
          · have htp := portTag_pTerm (g := g) (k := k) (padLen := padLen) p3; dsimp only [p3] at htp; simp [htp] at ht
          · have htp := portTag_pTerm (g := g) (k := k) (padLen := padLen) p3; dsimp only [p3] at htp; simp [htp] at ht
      · exact seg_disjoint hM π z hp3_0 hv hs
    · have ht := seg_tags hs
      unfold mainCapLoop at hv
      rcases List.mem_append.mp hv with hv | hv
      · rcases List.mem_append.mp hv with hv | hv
        · rcases List.mem_append.mp hv with hv | hv
          · simp only [List.mem_singleton] at hv; subst hv; have := portTag_pCap (g := g) (k := k) (padLen := padLen); simp at ht; omega
          · exact seg_disjoint hM π z hp1_2 (List.mem_reverse.mp hv) hs
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · have htp := portTag_pTerm (g := g) (k := k) (padLen := padLen) p1; dsimp only [p1] at htp; simp [htp] at ht
          · have htp := portTag_pTerm (g := g) (k := k) (padLen := padLen) p1; dsimp only [p1] at htp; simp [htp] at ht
          · have htp := portTag_pCap (g := g) (k := k) (padLen := padLen); simp [htp] at ht
          · have htp := portTag_pTerm (g := g) (k := k) (padLen := padLen) p3; dsimp only [p3] at htp; simp [htp] at ht
          · have htp := portTag_pTerm (g := g) (k := k) (padLen := padLen) p3; dsimp only [p3] at htp; simp [htp] at ht
      · exact seg_disjoint hM π z hp3_2 hv hs

lemma listWalk_inj {α : Type*} {L : ℕ} (p0 p1 : List α)
    (h0 : p0.length = L + 1) (h1 : p1.length = L + 1)
    (hn0 : p0.Nodup) (hn1 : p1.Nodup) (hd : p0.Disjoint p1) :
    Function.Injective (fun z : Fin 2 × Fin (L + 1) =>
      if z.1 = 0 then p0[z.2.val]'(by omega) else p1[z.2.val]'(by omega)) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ heq
  fin_cases a <;> fin_cases b <;> dsimp only at heq
  · change (if (0 : Fin 2) = 0 then p0[i.val]'(by omega) else p1[i.val]'(by omega)) =
        (if (0 : Fin 2) = 0 then p0[j.val]'(by omega) else p1[j.val]'(by omega)) at heq
    simp only [ite_true] at heq
    have hidx := List.nodup_iff_injective_getElem.mp hn0
      (show p0[(⟨i.val, by omega⟩ : Fin p0.length).val] = p0[(⟨j.val, by omega⟩ : Fin p0.length).val] from heq)
    exact Prod.ext rfl (Fin.ext (congrArg (fun x : Fin p0.length => x.val) hidx))
  · change (if (0 : Fin 2) = 0 then p0[i.val]'(by omega) else p1[i.val]'(by omega)) =
        (if (1 : Fin 2) = 0 then p0[j.val]'(by omega) else p1[j.val]'(by omega)) at heq
    have h1 : ((1 : Fin 2) = 0) ↔ False := by decide
    simp only [h1, ite_true, ite_false] at heq
    have hm0 : p0[i.val]'(by omega) ∈ p0 := List.getElem_mem (by omega)
    have hm1 : p1[j.val]'(by omega) ∈ p1 := List.getElem_mem (by omega)
    exact (hd hm0 (heq ▸ hm1)).elim
  · change (if (1 : Fin 2) = 0 then p0[i.val]'(by omega) else p1[i.val]'(by omega)) =
        (if (0 : Fin 2) = 0 then p0[j.val]'(by omega) else p1[j.val]'(by omega)) at heq
    have h1 : ((1 : Fin 2) = 0) ↔ False := by decide
    simp only [h1, ite_false, ite_true] at heq
    have hm0 : p1[i.val]'(by omega) ∈ p1 := List.getElem_mem (by omega)
    have hm1 : p0[j.val]'(by omega) ∈ p0 := List.getElem_mem (by omega)
    exact (hd hm1 (heq ▸ hm0)).elim
  · change (if (1 : Fin 2) = 0 then p0[i.val]'(by omega) else p1[i.val]'(by omega)) =
        (if (1 : Fin 2) = 0 then p0[j.val]'(by omega) else p1[j.val]'(by omega)) at heq
    have h1 : ((1 : Fin 2) = 0) ↔ False := by decide
    simp only [h1, ite_false] at heq
    have hidx := List.nodup_iff_injective_getElem.mp hn1
      (show p1[(⟨i.val, by omega⟩ : Fin p1.length).val] = p1[(⟨j.val, by omega⟩ : Fin p1.length).val] from heq)
    exact Prod.ext rfl (Fin.ext (congrArg (fun x : Fin p1.length => x.val) hidx))

theorem solve3089 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  ∀ (q g k : ℕ), 0 < q → 0 < g → 0 < k → 1024*q*(q+g*k) ≤ n →
  let B := Fin q
  let I := Fin g
  let K := Fin k
  ∀ (bank : E → B) (src dst : I → B),
    (∀ j, n*n ≤ (2*q)*(Finset.univ.filter (fun e : E => bank e = j)).card) →
    (∀ i, src i ≠ dst i) →
    let Z := Finset K × Finset K
    ∃ (G : I → Finset (Equiv.Perm K)) (base : Finset E)
      (role : Bool × I → Finset E) (P : I → Equiv.Perm K → Finset E)
      (Q : I → Z → Finset E),
      (∀ i, G i ≠ ∅ ∧ k.factorial ≤ (4*q)^(8*k)*(G i).card) ∧
      (∀ u, Disjoint base (role u)) ∧
      (∀ u v, u ≠ v → Disjoint (role u) (role v)) ∧
      (∀ i, (∀ e ∈ role (false,i), bank e = src i) ∧
        (∀ e ∈ role (true,i), bank e = dst i)) ∧
      (∀ i, Set.InjOn (P i) (↑(G i)) ∧ Function.Injective (Q i) ∧
        (∀ π ∈ G i, P i π ⊆ role (false,i)) ∧ (∀ z, Q i z ⊆ role (true,i))) ∧
      ∀ (π : I → Equiv.Perm K) (z : I → Z), (∀ i, π i ∈ G i) →
        let mask := base ∪ Finset.univ.biUnion (fun i => P i (π i) ∪ Q i (z i))
        mask ∈ F ∧ (good mask ↔
          (∑ i, ((z i).1.image (π i) ∩ (z i).2).card) % 2 = 1)) := by
  classical
  dsimp only
  intro m s l t r hsl htr q g k hq hg hk hbound bank src dst hdense _hdiff
  let len : ℕ := 2 * m + 1
  let n : ℕ := len + 1
  have hn_eq : n = 2 * m + 1 + 1 := rfl
  have hM : 0 < g * k := Nat.mul_pos hg hk
  have hn : 0 < n := by dsimp [n, len]; omega
  have hlarge : 512 * q * q ≤ n := by
    have h1 : q ≤ q + g * k := by omega
    have h2 : 512 * q * q ≤ 1024 * q * (q + g * k) := by nlinarith
    exact h2.trans hbound
  let L0 : Finset (Fin n) := {s, l}
  let R0 : Finset (Fin n) := {t, r}
  have hL0 : L0.card = 2 := card_pair hsl
  have hR0 : R0.card = 2 := card_pair htr
  have hroom : 4 * q * (L0.card + R0.card + 28 * g * k) ≤ n := by
    rw [hL0, hR0]
    have h1 : 4 * q * (2 + 2 + 28 * g * k) ≤ 1024 * q * (q + g * k) := by nlinarith
    exact h1.trans hbound
  have hdense' : ∀ j, n * n ≤ (2 * q) * (univ.filter (fun e : Fin n × Fin n => bank e = j)).card := by
    intro j
    have hd := hdense j
    dsimp only [n, len]
    convert hd
  obtain ⟨G, eLb, eRb, hG, hfree, hsw1b, hswYb, hsw2b, hpb⟩ :=
    pack_groups hq hn hlarge bank hdense' src dst L0 R0 hroom
  have hport_le : 30 * (g * k) + 10 ≤ n := by
    have h1 : 30 * (g * k) + 10 ≤ 1024 * q * (q + g * k) := by nlinarith only [hq, hM]
    exact h1.trans hbound
  have heven_diff : (n - (30 * (g * k) + 10)) % 2 = 0 := by
    change ((2 * m + 1 + 1) - (30 * (g * k) + 10)) % 2 = 0
    omega
  set padLen := (n - (30 * (g * k) + 10)) / 2
  have hpad_eq : 30 * (g * k) + 10 + 2 * padLen = n := by omega
  have hcardP : Fintype.card (Port g k padLen) = n := (card_port g k padLen).trans hpad_eq
  let ancL : Bool → Fin n := fun b => if b then l else s
  let ancR : Bool → Fin n := fun b => if b then r else t
  have hancL_inj : Function.Injective ancL := by
    intro a b h
    cases a <;> cases b
    · rfl
    · simp only [ancL, Bool.false_eq_true, ite_true, ite_false] at h; exact absurd h hsl
    · simp only [ancL, Bool.false_eq_true, ite_true, ite_false] at h; exact absurd h.symm hsl
    · rfl
  have hancR_inj : Function.Injective ancR := by
    intro a b h
    cases a <;> cases b
    · rfl
    · simp only [ancR, Bool.false_eq_true, ite_true, ite_false] at h; exact absurd h htr
    · simp only [ancR, Bool.false_eq_true, ite_true, ite_false] at h; exact absurd h.symm htr
    · rfl
  let fL : Bool ⊕ (Fin g × GroupBankPort k) → Fin n := Sum.elim ancL eLb
  let fR : Bool ⊕ (Fin g × GroupBankPort k) → Fin n := Sum.elim ancR eRb
  have hfL_inj : Function.Injective fL := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (hancL_inj h)
    · exfalso; refine (hfree b).1 ?_
      cases a
      · simp only [fL, Sum.elim_inl, Sum.elim_inr, ancL, Bool.false_eq_true, ite_false] at h; simp [L0, ← h]
      · simp only [fL, Sum.elim_inl, Sum.elim_inr, ancL, ite_true] at h; simp [L0, ← h]
    · exfalso; refine (hfree a).1 ?_
      cases b
      · simp only [fL, Sum.elim_inl, Sum.elim_inr, ancL, Bool.false_eq_true, ite_false] at h; simp [L0, h]
      · simp only [fL, Sum.elim_inl, Sum.elim_inr, ancL, ite_true] at h; simp [L0, h]
    · exact congrArg Sum.inr (eLb.injective h)
  have hfR_inj : Function.Injective fR := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (hancR_inj h)
    · exfalso; refine (hfree b).2 ?_
      cases a
      · simp only [fR, Sum.elim_inl, Sum.elim_inr, ancR, Bool.false_eq_true, ite_false] at h; simp [R0, ← h]
      · simp only [fR, Sum.elim_inl, Sum.elim_inr, ancR, ite_true] at h; simp [R0, ← h]
    · exfalso; refine (hfree a).2 ?_
      cases b
      · simp only [fR, Sum.elim_inl, Sum.elim_inr, ancR, Bool.false_eq_true, ite_false] at h; simp [R0, h]
      · simp only [fR, Sum.elim_inl, Sum.elim_inr, ancR, ite_true] at h; simp [R0, h]
    · exact congrArg Sum.inr (eRb.injective h)
  let SL : Finset (Fin n) := univ.image fL
  let SR : Finset (Fin n) := univ.image fR
  have hSL : SL.card = 2 + 14 * (g * k) := by
    rw [card_image_of_injective _ hfL_inj, card_univ, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_prod, Fintype.card_fin, card_groupBankPort]; ring
  have hSR : SR.card = 2 + 14 * (g * k) := by
    rw [card_image_of_injective _ hfR_inj, card_univ, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_prod, Fintype.card_fin, card_groupBankPort]; ring
  have hcard_rest : n - (2 + 14 * (g * k)) = 16 * (g * k) + 8 + 2 * padLen := by omega
  have hcard_cL : Fintype.card (Fin (16 * (g * k) + 8 + 2 * padLen)) = Fintype.card ↥(SLᶜ) := by
    rw [Fintype.card_fin, Fintype.card_coe, card_compl, Fintype.card_fin, hSL, hcard_rest]
  have hcard_cR : Fintype.card (Fin (16 * (g * k) + 8 + 2 * padLen)) = Fintype.card ↥(SRᶜ) := by
    rw [Fintype.card_fin, Fintype.card_coe, card_compl, Fintype.card_fin, hSR, hcard_rest]
  let gL : Fin (16 * (g * k) + 8 + 2 * padLen) ≃ ↥(SLᶜ) := (Fintype.card_eq.mp hcard_cL).some
  let gR : Fin (16 * (g * k) + 8 + 2 * padLen) ≃ ↥(SRᶜ) := (Fintype.card_eq.mp hcard_cR).some
  let toL (v : Port g k padLen) : Fin n :=
    if hv2 : v.val < 2 then fL (.inl (decide (v.val = 1)))
    else if hv4 : v.val < 4 then (gL ⟨v.val - 2, by omega⟩).val
    else if hvB : v.val < 4 + 14 * (g * k) then
      let t : Fin (g * k) := ⟨(v.val - 4) / 14, by omega⟩
      let s' : Fin 14 := ⟨(v.val - 4) % 14, Nat.mod_lt _ (by omega)⟩
      fL (.inr (gi t, (gx t, s')))
    else (gL ⟨v.val - (2 + 14 * (g * k)), by have := v.isLt; omega⟩).val
  let toR (v : Port g k padLen) : Fin n :=
    if hv2 : v.val < 2 then (gR ⟨v.val, by omega⟩).val
    else if hv4 : v.val < 4 then fR (.inl (decide (v.val = 3)))
    else if hvB : v.val < 4 + 14 * (g * k) then
      let t : Fin (g * k) := ⟨(v.val - 4) / 14, by omega⟩
      let s' : Fin 14 := ⟨(v.val - 4) % 14, Nat.mod_lt _ (by omega)⟩
      fR (.inr (gi t, (gx t, s')))
    else (gR ⟨v.val - (2 + 14 * (g * k)), by have := v.isLt; omega⟩).val
  have htoL_inj : Function.Injective toL := by
    intro a b h
    by_cases ha2 : a.val < 2 <;> by_cases hb2 : b.val < 2
    · simp only [toL, ha2, hb2, dite_true] at h
      have := Sum.inl.inj (hfL_inj h)
      exact Fin.ext (by cases h1 : decide (a.val = 1) <;> simp_all <;> omega)
    · have haSL : toL a ∈ SL := by simp only [toL, ha2, dite_true]; exact mem_image_of_mem _ (mem_univ _)
      by_cases hb4 : b.val < 4
      · exfalso; have hbSL : toL b ∉ SL := by
          simp only [toL, hb2, hb4, dite_false, dite_true]; exact mem_compl.mp (gL _).property
        exact hbSL (h ▸ haSL)
      · by_cases hbB : b.val < 4 + 14 * (g * k)
        · simp only [toL, ha2, hb2, hb4, hbB, dite_true, dite_false] at h
          have := hfL_inj h; cases this
        · exfalso; have hbSL : toL b ∉ SL := by
            simp only [toL, hb2, hb4, hbB, dite_false]; exact mem_compl.mp (gL _).property
          exact hbSL (h ▸ haSL)
    · have hbSL : toL b ∈ SL := by simp only [toL, hb2, dite_true]; exact mem_image_of_mem _ (mem_univ _)
      by_cases ha4 : a.val < 4
      · exfalso; have haSL : toL a ∉ SL := by
          simp only [toL, ha2, ha4, dite_false, dite_true]; exact mem_compl.mp (gL _).property
        exact haSL (h.symm ▸ hbSL)
      · by_cases haB : a.val < 4 + 14 * (g * k)
        · simp only [toL, ha2, hb2, ha4, haB, dite_true, dite_false] at h
          have := hfL_inj h; cases this
        · exfalso; have haSL : toL a ∉ SL := by
            simp only [toL, ha2, ha4, haB, dite_false]; exact mem_compl.mp (gL _).property
          exact haSL (h.symm ▸ hbSL)
    · by_cases ha4 : a.val < 4 <;> by_cases hb4 : b.val < 4
      · simp only [toL, ha2, hb2, ha4, hb4, dite_false, dite_true] at h
        have := gL.injective (Subtype.ext h)
        exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
      · by_cases hbB : b.val < 4 + 14 * (g * k)
        · exfalso
          have haSL : toL a ∉ SL := by simp only [toL, ha2, ha4, dite_false, dite_true]; exact mem_compl.mp (gL _).property
          have hbSL : toL b ∈ SL := by simp only [toL, hb2, hb4, hbB, dite_false, dite_true]; exact mem_image_of_mem _ (mem_univ _)
          exact haSL (h ▸ hbSL)
        · simp only [toL, ha2, hb2, ha4, hb4, hbB, dite_false, dite_true] at h
          have := gL.injective (Subtype.ext h)
          have hv := congrArg Fin.val this; dsimp at hv; omega
      · by_cases haB : a.val < 4 + 14 * (g * k)
        · exfalso
          have hbSL : toL b ∉ SL := by simp only [toL, hb2, hb4, dite_false, dite_true]; exact mem_compl.mp (gL _).property
          have haSL : toL a ∈ SL := by simp only [toL, ha2, ha4, haB, dite_false, dite_true]; exact mem_image_of_mem _ (mem_univ _)
          exact hbSL (h.symm ▸ haSL)
        · simp only [toL, ha2, hb2, ha4, hb4, haB, dite_false, dite_true] at h
          have := gL.injective (Subtype.ext h)
          have hv := congrArg Fin.val this; dsimp at hv; omega
      · by_cases haB : a.val < 4 + 14 * (g * k) <;> by_cases hbB : b.val < 4 + 14 * (g * k)
        · simp only [toL, ha2, hb2, ha4, hb4, haB, hbB, dite_false, dite_true] at h
          have h1 := Sum.inr.inj (hfL_inj h)
          have ht : (⟨(a.val - 4) / 14, by omega⟩ : Fin (g * k)) = ⟨(b.val - 4) / 14, by omega⟩ :=
            gi_gx_inj (Prod.ext (Prod.ext_iff.mp h1).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h1).2).1)
          have hs : (a.val - 4) % 14 = (b.val - 4) % 14 :=
            congrArg Fin.val (Prod.ext_iff.mp (Prod.ext_iff.mp h1).2).2
          have htd : (a.val - 4) / 14 = (b.val - 4) / 14 := congrArg Fin.val ht
          exact Fin.ext (by omega)
        · exfalso
          have haSL : toL a ∈ SL := by simp only [toL, ha2, ha4, haB, dite_false, dite_true]; exact mem_image_of_mem _ (mem_univ _)
          have hbSL : toL b ∉ SL := by simp only [toL, hb2, hb4, hbB, dite_false]; exact mem_compl.mp (gL _).property
          exact hbSL (h.symm ▸ haSL)
        · exfalso
          have hbSL : toL b ∈ SL := by simp only [toL, hb2, hb4, hbB, dite_false, dite_true]; exact mem_image_of_mem _ (mem_univ _)
          have haSL : toL a ∉ SL := by simp only [toL, ha2, ha4, haB, dite_false]; exact mem_compl.mp (gL _).property
          exact haSL (h ▸ hbSL)
        · simp only [toL, ha2, hb2, ha4, hb4, haB, hbB, dite_false] at h
          have := gL.injective (Subtype.ext h)
          have hv := congrArg Fin.val this; dsimp at hv
          exact Fin.ext (by omega)
  have htoR_inj : Function.Injective toR := by
    intro a b h
    by_cases ha2 : a.val < 2 <;> by_cases hb2 : b.val < 2
    · simp only [toR, ha2, hb2, dite_true] at h
      have := gR.injective (Subtype.ext h)
      exact Fin.ext (by have hv := congrArg Fin.val this; dsimp at hv; exact hv)
    · have haSR : toR a ∉ SR := by simp only [toR, ha2, dite_true]; exact mem_compl.mp (gR _).property
      by_cases hb4 : b.val < 4
      · exfalso; have hbSR : toR b ∈ SR := by
          simp only [toR, hb2, hb4, dite_false, dite_true]; exact mem_image_of_mem _ (mem_univ _)
        exact haSR (h ▸ hbSR)
      · by_cases hbB : b.val < 4 + 14 * (g * k)
        · exfalso; have hbSR : toR b ∈ SR := by
            simp only [toR, hb2, hb4, hbB, dite_false, dite_true]; exact mem_image_of_mem _ (mem_univ _)
          exact haSR (h ▸ hbSR)
        · simp only [toR, ha2, hb2, hb4, hbB, dite_true, dite_false] at h
          have := gR.injective (Subtype.ext h)
          have hv := congrArg Fin.val this; dsimp at hv; omega
    · have hbSR : toR b ∉ SR := by simp only [toR, hb2, dite_true]; exact mem_compl.mp (gR _).property
      by_cases ha4 : a.val < 4
      · exfalso; have haSR : toR a ∈ SR := by
          simp only [toR, ha2, ha4, dite_false, dite_true]; exact mem_image_of_mem _ (mem_univ _)
        exact hbSR (h.symm ▸ haSR)
      · by_cases haB : a.val < 4 + 14 * (g * k)
        · exfalso; have haSR : toR a ∈ SR := by
            simp only [toR, ha2, ha4, haB, dite_false, dite_true]; exact mem_image_of_mem _ (mem_univ _)
          exact hbSR (h.symm ▸ haSR)
        · simp only [toR, ha2, hb2, ha4, haB, dite_true, dite_false] at h
          have := gR.injective (Subtype.ext h)
          have hv := congrArg Fin.val this; dsimp at hv; omega
    · by_cases ha4 : a.val < 4 <;> by_cases hb4 : b.val < 4
      · simp only [toR, ha2, hb2, ha4, hb4, dite_false, dite_true] at h
        have := Sum.inl.inj (hfR_inj h)
        exact Fin.ext (by cases h1 : decide (a.val = 3) <;> simp_all <;> omega)
      · by_cases hbB : b.val < 4 + 14 * (g * k)
        · simp only [toR, ha2, hb2, ha4, hb4, hbB, dite_false, dite_true] at h
          have := hfR_inj h; cases this
        · exfalso
          have haSR : toR a ∈ SR := by simp only [toR, ha2, ha4, dite_false, dite_true]; exact mem_image_of_mem _ (mem_univ _)
          have hbSR : toR b ∉ SR := by simp only [toR, hb2, hb4, hbB, dite_false]; exact mem_compl.mp (gR _).property
          exact hbSR (h.symm ▸ haSR)
      · by_cases haB : a.val < 4 + 14 * (g * k)
        · simp only [toR, ha2, hb2, ha4, hb4, haB, dite_false, dite_true] at h
          have := hfR_inj h; cases this
        · exfalso
          have hbSR : toR b ∈ SR := by simp only [toR, hb2, hb4, dite_false, dite_true]; exact mem_image_of_mem _ (mem_univ _)
          have haSR : toR a ∉ SR := by simp only [toR, ha2, ha4, haB, dite_false]; exact mem_compl.mp (gR _).property
          exact haSR (h ▸ hbSR)
      · by_cases haB : a.val < 4 + 14 * (g * k) <;> by_cases hbB : b.val < 4 + 14 * (g * k)
        · simp only [toR, ha2, hb2, ha4, hb4, haB, hbB, dite_false, dite_true] at h
          have h1 := Sum.inr.inj (hfR_inj h)
          have ht : (⟨(a.val - 4) / 14, by omega⟩ : Fin (g * k)) = ⟨(b.val - 4) / 14, by omega⟩ :=
            gi_gx_inj (Prod.ext (Prod.ext_iff.mp h1).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h1).2).1)
          have hs : (a.val - 4) % 14 = (b.val - 4) % 14 :=
            congrArg Fin.val (Prod.ext_iff.mp (Prod.ext_iff.mp h1).2).2
          have htd : (a.val - 4) / 14 = (b.val - 4) / 14 := congrArg Fin.val ht
          exact Fin.ext (by omega)
        · exfalso
          have haSR : toR a ∈ SR := by simp only [toR, ha2, ha4, haB, dite_false, dite_true]; exact mem_image_of_mem _ (mem_univ _)
          have hbSR : toR b ∉ SR := by simp only [toR, hb2, hb4, hbB, dite_false]; exact mem_compl.mp (gR _).property
          exact hbSR (h.symm ▸ haSR)
        · exfalso
          have hbSR : toR b ∈ SR := by simp only [toR, hb2, hb4, hbB, dite_false, dite_true]; exact mem_image_of_mem _ (mem_univ _)
          have haSR : toR a ∉ SR := by simp only [toR, ha2, ha4, haB, dite_false]; exact mem_compl.mp (gR _).property
          exact haSR (h ▸ hbSR)
        · simp only [toR, ha2, hb2, ha4, hb4, haB, hbB, dite_false] at h
          have := gR.injective (Subtype.ext h)
          have hv := congrArg Fin.val this; dsimp at hv
          exact Fin.ext (by omega)
  let embL : Port g k padLen ≃ Fin n :=
    Equiv.ofBijective toL ((Fintype.bijective_iff_injective_and_card _).mpr ⟨htoL_inj, by rw [hcardP, Fintype.card_fin]⟩)
  let embR : Port g k padLen ≃ Fin n :=
    Equiv.ofBijective toR ((Fintype.bijective_iff_injective_and_card _).mpr ⟨htoR_inj, by rw [hcardP, Fintype.card_fin]⟩)
  have hembL_term0 : embL (pTerm 0) = s := by
    change toL (pTerm 0) = s; simp [toL, pTerm, fL, ancL]
  have hembL_term2 : embL (pTerm 2) = l := by
    change toL (pTerm 2) = l; simp [toL, pTerm, fL, ancL]
  have hembR_exitF : embR (pExit false) = t := by
    change toR (pExit false) = t; simp [toR, pExit, fR, ancR]
  have hembR_exitT : embR (pExit true) = r := by
    change toR (pExit true) = r; simp [toR, pExit, fR, ancR]
  have hembL_bank : ∀ (i : Fin g) (x : Fin k) (s' : Fin 14),
      embL (pBank i x s') = eLb (i, (x, s')) := by
    intro i x s'
    change toL (pBank i x s') = eLb (i, (x, s'))
    have ht := (finProdFinEquiv (i, x)).isLt
    have hs := s'.isLt
    simp only [toL, pBank]
    have h1 : ¬ (4 + 14 * (finProdFinEquiv (i, x)).val + s'.val < 2) := by omega
    have h2 : ¬ (4 + 14 * (finProdFinEquiv (i, x)).val + s'.val < 4) := by omega
    have h3 : 4 + 14 * (finProdFinEquiv (i, x)).val + s'.val < 4 + 14 * (g * k) := by omega
    simp only [h1, h2, h3, dite_false, dite_true, fL, Sum.elim_inr]
    have hdiv : (⟨(4 + 14 * (finProdFinEquiv (i, x)).val + s'.val - 4) / 14, by omega⟩ : Fin (g * k)) =
        finProdFinEquiv (i, x) := Fin.ext (by dsimp; omega)
    have hmod : (⟨(4 + 14 * (finProdFinEquiv (i, x)).val + s'.val - 4) % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = s' :=
      Fin.ext (by dsimp; omega)
    rw [hdiv, hmod]
    simp [gi, gx]
  have hembR_bank : ∀ (i : Fin g) (x : Fin k) (s' : Fin 14),
      embR (pBank i x s') = eRb (i, (x, s')) := by
    intro i x s'
    change toR (pBank i x s') = eRb (i, (x, s'))
    have ht := (finProdFinEquiv (i, x)).isLt
    have hs := s'.isLt
    simp only [toR, pBank]
    have h1 : ¬ (4 + 14 * (finProdFinEquiv (i, x)).val + s'.val < 2) := by omega
    have h2 : ¬ (4 + 14 * (finProdFinEquiv (i, x)).val + s'.val < 4) := by omega
    have h3 : 4 + 14 * (finProdFinEquiv (i, x)).val + s'.val < 4 + 14 * (g * k) := by omega
    simp only [h1, h2, h3, dite_false, dite_true, fR, Sum.elim_inr]
    have hdiv : (⟨(4 + 14 * (finProdFinEquiv (i, x)).val + s'.val - 4) / 14, by omega⟩ : Fin (g * k)) =
        finProdFinEquiv (i, x) := Fin.ext (by dsimp; omega)
    have hmod : (⟨(4 + 14 * (finProdFinEquiv (i, x)).val + s'.val - 4) % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = s' :=
      Fin.ext (by dsimp; omega)
    rw [hdiv, hmod]
    simp [gi, gx]
  let edgeMap : (Port g k padLen × Port g k padLen) ↪ (Fin n × Fin n) :=
    (embL.prodCongr embR).toEmbedding
  let base : Finset (Fin n × Fin n) := (absBase g k padLen hM).map edgeMap
  let P : Fin g → Equiv.Perm (Fin k) → Finset (Fin n × Fin n) :=
    fun i π => (absP i π).map edgeMap
  let Q : Fin g → Finset (Fin k) × Finset (Fin k) → Finset (Fin n × Fin n) :=
    fun i z => (absQ i z).map edgeMap
  let role : Bool × Fin g → Finset (Fin n × Fin n)
    | (false, i) => (G i).biUnion (P i)
    | (true, i) => univ.biUnion (Q i)
  refine ⟨G, base, role, P, Q, hG, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨b, i⟩
    rw [disjoint_left]
    intro e hebase herole
    obtain ⟨e0, he0, rfl⟩ := mem_map.mp hebase
    have hbt := absBase_tags he0
    cases b
    · obtain ⟨π, _, heP⟩ := mem_biUnion.mp herole
      obtain ⟨e1, he1, heq⟩ := mem_map.mp heP
      have h1 : e0 = e1 := edgeMap.injective heq.symm
      subst h1
      rcases absP_tags he1 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
    · obtain ⟨z, _, heQ⟩ := mem_biUnion.mp herole
      obtain ⟨e1, he1, heq⟩ := mem_map.mp heQ
      have h1 : e0 = e1 := edgeMap.injective heq.symm
      subst h1
      rcases absQ_tags he1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  · rintro ⟨b1, i1⟩ ⟨b2, i2⟩ hne
    rw [disjoint_left]
    intro e h1 h2
    cases b1 <;> cases b2
    · obtain ⟨π1, _, h1p⟩ := mem_biUnion.mp h1
      obtain ⟨π2, _, h2p⟩ := mem_biUnion.mp h2
      obtain ⟨e1, he1, rfl⟩ := mem_map.mp h1p
      obtain ⟨e2, he2, heq⟩ := mem_map.mp h2p
      have : e2 = e1 := edgeMap.injective heq
      subst this
      have ho1 := absP_owner he1
      have ho2 := absP_owner he2
      rw [ho1] at ho2
      exact hne (Prod.ext rfl (Option.some.inj ho2))
    · obtain ⟨π1, _, h1p⟩ := mem_biUnion.mp h1
      obtain ⟨z2, _, h2q⟩ := mem_biUnion.mp h2
      obtain ⟨e1, he1, rfl⟩ := mem_map.mp h1p
      obtain ⟨e2, he2, heq⟩ := mem_map.mp h2q
      have : e2 = e1 := edgeMap.injective heq
      subst this
      have ht1 := absP_tags he1
      have ht2 := absQ_tags he2
      omega
    · obtain ⟨z1, _, h1q⟩ := mem_biUnion.mp h1
      obtain ⟨π2, _, h2p⟩ := mem_biUnion.mp h2
      obtain ⟨e1, he1, rfl⟩ := mem_map.mp h1q
      obtain ⟨e2, he2, heq⟩ := mem_map.mp h2p
      have : e2 = e1 := edgeMap.injective heq
      subst this
      have ht1 := absQ_tags he1
      have ht2 := absP_tags he2
      omega
    · obtain ⟨z1, _, h1q⟩ := mem_biUnion.mp h1
      obtain ⟨z2, _, h2q⟩ := mem_biUnion.mp h2
      obtain ⟨e1, he1, rfl⟩ := mem_map.mp h1q
      obtain ⟨e2, he2, heq⟩ := mem_map.mp h2q
      have : e2 = e1 := edgeMap.injective heq
      subst this
      have ho1 := absQ_owner he1
      have ho2 := absQ_owner he2
      rw [ho1] at ho2
      exact hne (Prod.ext rfl (Option.some.inj ho2))
  · intro i
    constructor
    · intro e he
      obtain ⟨π, hπ, heP⟩ := mem_biUnion.mp he
      obtain ⟨e0, he0, rfl⟩ := mem_map.mp heP
      rcases mem_union.mp he0 with h1 | h2
      · obtain ⟨⟨x, c⟩, _, rfl⟩ := mem_image.mp h1
        change bank (embL (pPerm1 i x c), embR (pPerm1 i (π x) c)) = src i
        simp only [pPerm1, hembL_bank, hembR_bank]
        exact (hpb i π hπ x c).1
      · obtain ⟨⟨x, c⟩, _, rfl⟩ := mem_image.mp h2
        change bank (embL (pPerm2 i (π x) c), embR (pPerm2 i x c)) = src i
        simp only [pPerm2, hembL_bank, hembR_bank]
        exact (hpb i π hπ x c).2
    · intro e he
      obtain ⟨z, _, heQ⟩ := mem_biUnion.mp he
      obtain ⟨e0, he0, rfl⟩ := mem_map.mp heQ
      rcases mem_union.mp he0 with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · obtain ⟨⟨x, p⟩, _, rfl⟩ := mem_image.mp h1
          change bank (embL (pSw1 i x p), embR (pSw1 i x (swapX (decide (x ∈ z.1)) p))) = dst i
          simp only [pSw1, hembL_bank, hembR_bank]
          exact hsw1b i x p _ (swapX_pair _ p)
        · obtain ⟨⟨j, c⟩, _, rfl⟩ := mem_image.mp h2
          change bank (embL (pSwY i j c), embR (pSwY i j _)) = dst i
          simp only [pSwY, hembL_bank, hembR_bank]
          exact hswYb i j c _
      · obtain ⟨⟨x, p⟩, _, rfl⟩ := mem_image.mp h3
        change bank (embL (pSw2 i x p), embR (pSw2 i x (swapX (decide (x ∈ z.1)) p))) = dst i
        simp only [pSw2, hembL_bank, hembR_bank]
        exact hsw2b i x p _ (swapX_pair _ p)
  · intro i
    refine ⟨((Finset.map_injective edgeMap).comp (absP_inj i)).injOn,
      (Finset.map_injective edgeMap).comp (absQ_inj i),
      fun π hπ => subset_biUnion_of_mem _ hπ,
      fun z => subset_biUnion_of_mem _ (mem_univ z)⟩
  · intro π z hπ
    let mask := base ∪ Finset.univ.biUnion (fun i => P i (π i) ∪ Q i (z i))
    have hmask_eq : mask = (absMask hM π z).map edgeMap := by
      ext e
      simp only [mask, absMask, base, P, Q, mem_union, mem_biUnion, mem_univ, true_and, mem_map]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨i, (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)⟩)
        · exact ⟨a, Or.inl ha, rfl⟩
        · exact ⟨a, Or.inr ⟨i, Or.inl ha⟩, rfl⟩
        · exact ⟨a, Or.inr ⟨i, Or.inr ha⟩, rfl⟩
      · rintro ⟨a, (ha | ⟨i, (ha | ha)⟩), rfl⟩
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨i, Or.inl ⟨a, ha, rfl⟩⟩
        · exact Or.inr ⟨i, Or.inr ⟨a, ha, rfl⟩⟩
    have hmask_card : mask.card ≤ 2 * len := by
      rw [hmask_eq, card_map]
      have hle := absMask_card (padLen := padLen) hM π z
      have hlen_eq : 30 * (g * k) + 2 * padLen + 9 = len := by
        have hn_def : n = len + 1 := rfl; omega
      rwa [hlen_eq] at hle
    let branch0 : List (Port g k padLen ⊕ Port g k padLen) :=
      [.inl (pTerm 0), .inr (pTerm 0)] ++ seg hM π z 0
    let branch2 : List (Port g k padLen ⊕ Port g k padLen) :=
      [.inl (pTerm 2), .inr (pTerm 2)] ++ seg hM π z 2
    let restCap : List (Port g k padLen ⊕ Port g k padLen) :=
      mainCapLoop hM π z ++ padList g k padLen false
    let restTail : List (Port g k padLen ⊕ Port g k padLen) :=
      tailList g k padLen ++ padList g k padLen true
    let even : Prop := hitsAt π z (g * k) % 2 = 0
    let p0 : List (Port g k padLen ⊕ Port g k padLen) :=
      if even then branch0 ++ restCap else branch0 ++ restTail
    let p1 : List (Port g k padLen ⊕ Port g k padLen) :=
      if even then branch2 ++ restTail else branch2 ++ restCap
    have hp0_len : p0.length = len + 1 := by
      have hn_def : n = len + 1 := rfl
      dsimp [p0, branch0, restCap, restTail]
      split_ifs <;> simp [seg_length, mainCapLoop_length, tailList_length, padList_length] <;> omega
    have hp1_len : p1.length = len + 1 := by
      have hn_def : n = len + 1 := rfl
      dsimp [p1, branch2, restCap, restTail]
      split_ifs <;> simp [seg_length, mainCapLoop_length, tailList_length, padList_length] <;> omega
    have hbranch0_chain : branch0.IsChain (Adj (absMask (padLen := padLen) hM π z)) := by
      apply list_chain_append _ (seg_chain hM π z 0)
      · intro x hx y hy
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_some_iff] at hx
        rw [seg_head, Option.mem_some_iff] at hy
        subst hx; subst hy
        exact ⟨_, mem_union_left _ (mem_absBase_termSw1 hM 0), Or.inr ⟨rfl, rfl⟩⟩
      · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
        exact ⟨_, mem_union_left _ (mem_absBase_termSelf hM 0), Or.inl ⟨rfl, rfl⟩⟩
    have hbranch2_chain : branch2.IsChain (Adj (absMask (padLen := padLen) hM π z)) := by
      apply list_chain_append _ (seg_chain hM π z 2)
      · intro x hx y hy
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_some_iff] at hx
        rw [seg_head, Option.mem_some_iff] at hy
        subst hx; subst hy
        exact ⟨_, mem_union_left _ (mem_absBase_termSw1 hM 2), Or.inr ⟨rfl, rfl⟩⟩
      · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
        exact ⟨_, mem_union_left _ (mem_absBase_termSelf hM 2), Or.inl ⟨rfl, rfl⟩⟩
    have hrestCap_chain : restCap.IsChain (Adj (absMask (padLen := padLen) hM π z)) := by
      apply list_chain_append (mainCapLoop_chain hM π z) (padList_chain hM π z false)
      intro x hx y hy
      rw [mainCapLoop_last, Option.mem_some_iff] at hx
      rw [padList_head, Option.mem_some_iff] at hy
      subst hx; subst hy
      by_cases h : 0 < padLen
      · simp only [h, dite_true]
        refine ⟨(@pPad g k padLen false ⟨0, h⟩, @pSw2 g k padLen (gi ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩)
          (gx ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩) 3), mem_union_left _ ?_, Or.inr ⟨rfl, rfl⟩⟩
        unfold absBase; apply mem_union_right; apply mem_union_left
        dsimp only; simp only [h, dite_true]; exact mem_union_left _ (mem_union_left _ (mem_insert_self _ _))
      · simp only [h, dite_false]
        refine ⟨(@pExit g k padLen false, @pSw2 g k padLen (gi ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩)
          (gx ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩) 3), mem_union_left _ ?_, Or.inr ⟨rfl, rfl⟩⟩
        unfold absBase; apply mem_union_right; apply mem_union_right
        simp [h]
    have hrestTail_chain : restTail.IsChain (Adj (absMask (padLen := padLen) hM π z)) := by
      apply list_chain_append (tailList_chain hM π z) (padList_chain hM π z true)
      intro x hx y hy
      rw [tailList_last, Option.mem_some_iff] at hx
      rw [padList_head, Option.mem_some_iff] at hy
      subst hx; subst hy
      by_cases h : 0 < padLen
      · simp only [h, dite_true]
        refine ⟨(@pPad g k padLen true ⟨0, h⟩, @pTail g k padLen (Fin.last (10 * (g * k) + 2))),
          mem_union_left _ ?_, Or.inr ⟨rfl, rfl⟩⟩
        unfold absBase; apply mem_union_right; apply mem_union_left
        dsimp only; simp only [h, dite_true]
        exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))
      · simp only [h, dite_false]
        refine ⟨(@pExit g k padLen true, @pTail g k padLen (Fin.last (10 * (g * k) + 2))),
          mem_union_left _ ?_, Or.inr ⟨rfl, rfl⟩⟩
        unfold absBase; apply mem_union_right; apply mem_union_right
        simp [h]
    have hne_seg0 : seg (padLen := padLen) hM π z 0 ≠ [] := by
      intro h; have := congrArg List.length h; rw [seg_length, List.length_nil] at this; omega
    have hne_seg2 : seg (padLen := padLen) hM π z 2 ≠ [] := by
      intro h; have := congrArg List.length h; rw [seg_length, List.length_nil] at this; omega
    have hbranch0_last : branch0.getLast? =
        some (.inr (pSw2 (gi ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩)
          (gx ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩) (if even then 0 else 2))) := by
      change ([Sum.inl (@pTerm g k padLen 0), Sum.inr (@pTerm g k padLen 0)] ++ seg hM π z 0).getLast? = _
      rw [List.getLast?_append_of_ne_nil _ hne_seg0, seg_last, (laneAt_0_2 π z (g * k)).1]
    have hbranch2_last : branch2.getLast? =
        some (.inr (pSw2 (gi ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩)
          (gx ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩) (if even then 2 else 0))) := by
      change ([Sum.inl (@pTerm g k padLen 2), Sum.inr (@pTerm g k padLen 2)] ++ seg hM π z 2).getLast? = _
      rw [List.getLast?_append_of_ne_nil _ hne_seg2, seg_last, (laneAt_0_2 π z (g * k)).2]
    have hcapLink : Adj (absMask (padLen := padLen) hM π z)
        (.inr (pSw2 (gi ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩)
          (gx ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩) 0)) (.inl pCap) :=
      ⟨_, mem_union_left _ (mem_absBase_cap0 hM), Or.inr ⟨rfl, rfl⟩⟩
    have htailLink : Adj (absMask (padLen := padLen) hM π z)
        (.inr (pSw2 (gi ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩)
          (gx ⟨g * k - 1, Nat.sub_lt hM zero_lt_one⟩) 2)) (.inl (pTail 0)) :=
      ⟨_, mem_union_left _ (mem_absBase_tail0 hM), Or.inr ⟨rfl, rfl⟩⟩
    have hp0_chain : p0.IsChain (Adj (absMask (padLen := padLen) hM π z)) := by
      dsimp [p0]
      by_cases he : even
      · simp only [he, ite_true]
        apply list_chain_append hbranch0_chain hrestCap_chain
        intro x hx y hy
        rw [hbranch0_last] at hx; simp only [he, ite_true, Option.mem_some_iff] at hx
        dsimp [restCap] at hy
        rw [List.head?_append_of_ne_nil _ (by intro h; have := congrArg List.length h; rw [mainCapLoop_length, List.length_nil] at this; omega),
          mainCapLoop_head, Option.mem_some_iff] at hy
        subst hx; subst hy; exact hcapLink
      · simp only [he, ite_false]
        apply list_chain_append hbranch0_chain hrestTail_chain
        intro x hx y hy
        rw [hbranch0_last] at hx; simp only [he, ite_false, Option.mem_some_iff] at hx
        dsimp [restTail] at hy
        rw [List.head?_append_of_ne_nil _ (by intro h; have := congrArg List.length h; rw [tailList_length, List.length_nil] at this; omega),
          tailList_head, Option.mem_some_iff] at hy
        subst hx; subst hy; exact htailLink
    have hp1_chain : p1.IsChain (Adj (absMask (padLen := padLen) hM π z)) := by
      dsimp [p1]
      by_cases he : even
      · simp only [he, ite_true]
        apply list_chain_append hbranch2_chain hrestTail_chain
        intro x hx y hy
        rw [hbranch2_last] at hx; simp only [he, ite_true, Option.mem_some_iff] at hx
        dsimp [restTail] at hy
        rw [List.head?_append_of_ne_nil _ (by intro h; have := congrArg List.length h; rw [tailList_length, List.length_nil] at this; omega),
          tailList_head, Option.mem_some_iff] at hy
        subst hx; subst hy; exact htailLink
      · simp only [he, ite_false]
        apply list_chain_append hbranch2_chain hrestCap_chain
        intro x hx y hy
        rw [hbranch2_last] at hx; simp only [he, ite_false, Option.mem_some_iff] at hx
        dsimp [restCap] at hy
        rw [List.head?_append_of_ne_nil _ (by intro h; have := congrArg List.length h; rw [mainCapLoop_length, List.length_nil] at this; omega),
          mainCapLoop_head, Option.mem_some_iff] at hy
        subst hx; subst hy; exact hcapLink
    have hb0_nd : branch0.Nodup := by
      change ([Sum.inl (@pTerm g k padLen 0), Sum.inr (@pTerm g k padLen 0)] ++ seg hM π z 0).Nodup
      rw [List.nodup_append]
      refine ⟨by simp [List.nodup_cons], seg_nodup hM π z 0, ?_⟩
      intro v hv1 w hw2 eq; subst eq
      have ht := seg_tags hw2
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv1
      rcases hv1 with rfl | rfl <;> (have := portTag_pTerm (g := g) (k := k) (padLen := padLen) 0; simp at ht; omega)
    have hb2_nd : branch2.Nodup := by
      change ([Sum.inl (@pTerm g k padLen 2), Sum.inr (@pTerm g k padLen 2)] ++ seg hM π z 2).Nodup
      rw [List.nodup_append]
      refine ⟨by simp [List.nodup_cons], seg_nodup hM π z 2, ?_⟩
      intro v hv1 w hw2 eq; subst eq
      have ht := seg_tags hw2
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv1
      rcases hv1 with rfl | rfl <;> (have := portTag_pTerm (g := g) (k := k) (padLen := padLen) 2; simp at ht; omega)
    have hcap_info := mainCapLoop_nodup_and_tags (padLen := padLen) hM π z
    have hrc_nd : restCap.Nodup := by
      dsimp [restCap]
      rw [List.nodup_append]
      refine ⟨hcap_info.1, padList_nodup g k padLen false, ?_⟩
      intro v hv1 w hw2 eq; subst eq
      have h1 := hcap_info.2.1 v hv1
      have h2 := padList_tags hw2
      omega
    have hrt_nd : restTail.Nodup := by
      dsimp [restTail]
      rw [List.nodup_append]
      refine ⟨tailList_nodup g k padLen, padList_nodup g k padLen true, ?_⟩
      intro v hv1 w hw2 eq; subst eq
      have h1 := tailList_tags hv1
      have h2 := padList_tags hw2
      omega
    have hb0_b2 : branch0.Disjoint branch2 := by
      intro v hv1 hv2
      change v ∈ [Sum.inl (@pTerm g k padLen 0), Sum.inr (@pTerm g k padLen 0)] ++ seg hM π z 0 at hv1
      change v ∈ [Sum.inl (@pTerm g k padLen 2), Sum.inr (@pTerm g k padLen 2)] ++ seg hM π z 2 at hv2
      rcases List.mem_append.mp hv1 with h1 | h1 <;> rcases List.mem_append.mp hv2 with h2 | h2
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> try simp at h
        · exact (by decide : (0 : Fin 4) ≠ 2) (pTerm_inj h)
        · exact (by decide : (0 : Fin 4) ≠ 2) (pTerm_inj h)
      · have ht := seg_tags h2; simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
        rcases h1 with rfl | rfl <;> (have := portTag_pTerm (g := g) (k := k) (padLen := padLen) 0; simp at ht; omega)
      · have ht := seg_tags h1; simp only [List.mem_cons, List.mem_nil_iff, or_false] at h2
        rcases h2 with rfl | rfl <;> (have := portTag_pTerm (g := g) (k := k) (padLen := padLen) 2; simp at ht; omega)
      · exact seg_disjoint hM π z (by decide) h1 h2
    have hb_rc : ∀ b : Bool, (if b then branch2 else branch0).Disjoint restCap := by
      intro b v hv1 hv2
      dsimp [restCap] at hv2
      rcases List.mem_append.mp hv2 with hv2 | hv2
      · cases b
        · change v ∈ [Sum.inl (@pTerm g k padLen 0), Sum.inr (@pTerm g k padLen 0)] ++ seg hM π z 0 at hv1
          rcases List.mem_append.mp hv1 with h1 | h1
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
            rcases h1 with rfl | rfl
            · exact (hcap_info.2.2.1 false).1 hv2
            · exact (hcap_info.2.2.1 false).2 hv2
          · exact (hcap_info.2.2.2 v hv2).1 h1
        · change v ∈ [Sum.inl (@pTerm g k padLen 2), Sum.inr (@pTerm g k padLen 2)] ++ seg hM π z 2 at hv1
          rcases List.mem_append.mp hv1 with h1 | h1
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
            rcases h1 with rfl | rfl
            · exact (hcap_info.2.2.1 true).1 hv2
            · exact (hcap_info.2.2.1 true).2 hv2
          · exact (hcap_info.2.2.2 v hv2).2 h1
      · have h2 := padList_tags hv2
        cases b
        · change v ∈ [Sum.inl (@pTerm g k padLen 0), Sum.inr (@pTerm g k padLen 0)] ++ seg hM π z 0 at hv1
          rcases List.mem_append.mp hv1 with h1 | h1
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
            rcases h1 with rfl | rfl <;> (have := portTag_pTerm (g := g) (k := k) (padLen := padLen) 0; simp at h2; omega)
          · have h1 := seg_tags h1; omega
        · change v ∈ [Sum.inl (@pTerm g k padLen 2), Sum.inr (@pTerm g k padLen 2)] ++ seg hM π z 2 at hv1
          rcases List.mem_append.mp hv1 with h1 | h1
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
            rcases h1 with rfl | rfl <;> (have := portTag_pTerm (g := g) (k := k) (padLen := padLen) 2; simp at h2; omega)
          · have h1 := seg_tags h1; omega
    have hb_rt : ∀ b : Bool, (if b then branch2 else branch0).Disjoint restTail := by
      intro b v hv1 hv2
      have h2 : portTag (Sum.elim id id v) = 1 ∨ portTag (Sum.elim id id v) = 9 ∨ portTag (Sum.elim id id v) = 10 := by
        dsimp [restTail] at hv2
        rcases List.mem_append.mp hv2 with h | h
        · right; left; exact tailList_tags h
        · rcases padList_tags h with ht | ht
          · left; exact ht
          · right; right; exact ht
      cases b
      · change v ∈ [Sum.inl (@pTerm g k padLen 0), Sum.inr (@pTerm g k padLen 0)] ++ seg hM π z 0 at hv1
        rcases List.mem_append.mp hv1 with h1 | h1
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
          rcases h1 with rfl | rfl <;> (have := portTag_pTerm (g := g) (k := k) (padLen := padLen) 0; simp at h2; omega)
        · have h1 := seg_tags h1; omega
      · change v ∈ [Sum.inl (@pTerm g k padLen 2), Sum.inr (@pTerm g k padLen 2)] ++ seg hM π z 2 at hv1
        rcases List.mem_append.mp hv1 with h1 | h1
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
          rcases h1 with rfl | rfl <;> (have := portTag_pTerm (g := g) (k := k) (padLen := padLen) 2; simp at h2; omega)
        · have h1 := seg_tags h1; omega
    have hrc_rt : restCap.Disjoint restTail := by
      intro v hv1 hv2
      dsimp [restCap] at hv1
      dsimp [restTail] at hv2
      rcases List.mem_append.mp hv1 with h1 | h1 <;> rcases List.mem_append.mp hv2 with h2 | h2
      · have ht1 := hcap_info.2.1 v h1; have ht2 := tailList_tags h2; omega
      · have ht1 := hcap_info.2.1 v h1; have ht2 := padList_tags h2; omega
      · have ht1 := padList_tags h1; have ht2 := tailList_tags h2; omega
      · exact Bool.false_ne_true (padList_mem_bool h1 h2)
    have hp0_nd : p0.Nodup := by
      dsimp [p0]; split_ifs
      · exact List.nodup_append.mpr ⟨hb0_nd, hrc_nd, fun a ha b hb eq => hb_rc false ha (eq ▸ hb)⟩
      · exact List.nodup_append.mpr ⟨hb0_nd, hrt_nd, fun a ha b hb eq => hb_rt false ha (eq ▸ hb)⟩
    have hp1_nd : p1.Nodup := by
      dsimp [p1]; split_ifs
      · exact List.nodup_append.mpr ⟨hb2_nd, hrt_nd, fun a ha b hb eq => hb_rt true ha (eq ▸ hb)⟩
      · exact List.nodup_append.mpr ⟨hb2_nd, hrc_nd, fun a ha b hb eq => hb_rc true ha (eq ▸ hb)⟩
    have hp0_p1 : p0.Disjoint p1 := by
      dsimp [p0, p1]; split_ifs
      · intro v hv1 hv2
        rcases List.mem_append.mp hv1 with h1 | h1 <;> rcases List.mem_append.mp hv2 with h2 | h2
        · exact hb0_b2 h1 h2
        · exact hb_rt false h1 h2
        · exact hb_rc true h2 h1
        · exact hrc_rt h1 h2
      · intro v hv1 hv2
        rcases List.mem_append.mp hv1 with h1 | h1 <;> rcases List.mem_append.mp hv2 with h2 | h2
        · exact hb0_b2 h1 h2
        · exact hb_rc false h1 h2
        · exact hb_rt true h2 h1
        · exact hrc_rt h2 h1
    let walkAbs : Fin 2 × Fin (len + 1) → Port g k padLen ⊕ Port g k padLen :=
      fun z => if z.1 = 0 then p0[z.2.val]'(by omega) else p1[z.2.val]'(by omega)
    have hwalkAbs_inj : Function.Injective walkAbs :=
      listWalk_inj p0 p1 hp0_len hp1_len hp0_nd hp1_nd hp0_p1
    let eqWalkAbs : (Fin 2 × Fin (len + 1)) ≃ (Port g k padLen ⊕ Port g k padLen) :=
      Equiv.ofBijective walkAbs ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hwalkAbs_inj, by simp [Fintype.card_prod, Fintype.card_sum, hcardP]; omega⟩)
    let f : (Fin 2 × Fin (len + 1)) ≃ (Fin n ⊕ Fin n) := eqWalkAbs.trans (embL.sumCongr embR)
    have hf_step_adj : ∀ (j : Fin 2) (i : Fin len),
        Adj mask (f (j, i.castSucc)) (f (j, i.succ)) := by
      intro j i
      have habs : Adj (absMask (padLen := padLen) hM π z)
          (walkAbs (j, i.castSucc)) (walkAbs (j, i.succ)) := by
        fin_cases j
        · have hc := List.isChain_iff_getElem.mp hp0_chain i.val (by omega)
          simpa [walkAbs] using hc
        · have hc := List.isChain_iff_getElem.mp hp1_chain i.val (by omega)
          simpa [walkAbs] using hc
      obtain ⟨e0, he0, he0a⟩ := habs
      refine ⟨edgeMap e0, hmask_eq ▸ mem_map_of_mem _ he0, ?_⟩
      rcases he0a with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by simp [f, eqWalkAbs, h1, edgeMap], by simp [f, eqWalkAbs, h2, edgeMap]⟩
      · right; exact ⟨by simp [f, eqWalkAbs, h1, edgeMap], by simp [f, eqWalkAbs, h2, edgeMap]⟩
    let step : Fin 2 × Fin len → Fin n × Fin n := fun ⟨j, i⟩ => (hf_step_adj j i).choose
    have hstep_mem : ∀ j i, step (j, i) ∈ mask := fun j i => (hf_step_adj j i).choose_spec.1
    have hstep_along : ∀ j i, Along (f (j, i.castSucc)) (f (j, i.succ)) (step (j, i)) :=
      fun j i => (hf_step_adj j i).choose_spec.2
    have hstep_inj : Function.Injective step := step_injective f f.injective step hstep_along
    have hmask_eq_steps : univ.image step = mask := by
      apply Finset.eq_of_subset_of_card_le
      · intro e he; obtain ⟨⟨j, i⟩, _, rfl⟩ := mem_image.mp he; exact hstep_mem j i
      · rw [card_image_of_injective _ hstep_inj, card_univ, Fintype.card_prod]
        simp only [Fintype.card_fin]
        exact hmask_card
    have hmask_card_eq : mask.card = 2 * len := by
      rw [← hmask_eq_steps, card_image_of_injective _ hstep_inj, card_univ, Fintype.card_prod]
      simp only [Fintype.card_fin]
    have hf00 : f (0, 0) = Sum.inl s := by
      have hp00 : p0[0]'(by omega) = .inl (pTerm 0) := by
        dsimp [p0]; split_ifs <;> simp [branch0]
      change (embL.sumCongr embR) (walkAbs (0, 0)) = Sum.inl s
      simp [walkAbs, hp00, hembL_term0]
    have hf10 : f (1, 0) = Sum.inl l := by
      have hp10 : p1[0]'(by omega) = .inl (pTerm 2) := by
        dsimp [p1]; split_ifs <;> simp [branch2]
      change (embL.sumCongr embR) (walkAbs (1, 0)) = Sum.inl l
      simp [walkAbs, hp10, hembL_term2]
    have hp0_last_eq : p0[len]'(by omega) =
        if even then .inr (pExit false) else .inr (pExit true) := by
      have hgl : p0.getLast? = some (p0[len]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast (by intro h; have := congrArg List.length h; simp [hp0_len] at this), List.getLast_eq_getElem]
        simp [hp0_len]
      have hgl2 : p0.getLast? = some (if even then .inr (pExit false) else .inr (pExit true)) := by
        dsimp [p0]
        by_cases he : even
        · simp only [he, ite_true]; dsimp [restCap]
          rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (by intro h; have := congrArg List.length h; simp [padList_length] at this)]
          rw [padList_last]
        · simp only [he, ite_false]; dsimp [restTail]
          rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (by intro h; have := congrArg List.length h; simp [padList_length] at this)]
          rw [padList_last]
      exact Option.some.inj (hgl.symm.trans hgl2)
    have hp1_last_eq : p1[len]'(by omega) =
        if even then .inr (pExit true) else .inr (pExit false) := by
      have hgl : p1.getLast? = some (p1[len]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast (by intro h; have := congrArg List.length h; simp [hp1_len] at this), List.getLast_eq_getElem]
        simp [hp1_len]
      have hgl2 : p1.getLast? = some (if even then .inr (pExit true) else .inr (pExit false)) := by
        dsimp [p1]
        by_cases he : even
        · simp only [he, ite_true]; dsimp [restTail]
          rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (by intro h; have := congrArg List.length h; simp [padList_length] at this)]
          rw [padList_last]
        · simp only [he, ite_false]; dsimp [restCap]
          rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (by intro h; have := congrArg List.length h; simp [padList_length] at this)]
          rw [padList_last]
      exact Option.some.inj (hgl.symm.trans hgl2)
    have hflast : (f (0, Fin.last len) = Sum.inr t ∧ f (1, Fin.last len) = Sum.inr r) ∨
        (f (0, Fin.last len) = Sum.inr r ∧ f (1, Fin.last len) = Sum.inr t) := by
      by_cases he : even
      · left
        have h0 : walkAbs (0, Fin.last len) = .inr (pExit false) := by
          dsimp [walkAbs]; simp only [he, hp0_last_eq, ite_true]
        have h1 : walkAbs (1, Fin.last len) = .inr (pExit true) := by
          dsimp [walkAbs]; simp only [he, hp1_last_eq, ite_true]
        exact ⟨by change (embL.sumCongr embR) (walkAbs (0, Fin.last len)) = Sum.inr t; rw [h0]; simp [hembR_exitF],
               by change (embL.sumCongr embR) (walkAbs (1, Fin.last len)) = Sum.inr r; rw [h1]; simp [hembR_exitT]⟩
      · right
        have h0 : walkAbs (0, Fin.last len) = .inr (pExit true) := by
          dsimp [walkAbs]; simp only [he, hp0_last_eq, ite_false]
        have h1 : walkAbs (1, Fin.last len) = .inr (pExit false) := by
          dsimp [walkAbs]; simp only [he, hp1_last_eq, ite_false]
        exact ⟨by change (embL.sumCongr embR) (walkAbs (0, Fin.last len)) = Sum.inr r; rw [h0]; simp [hembR_exitT],
               by change (embL.sumCongr embR) (walkAbs (1, Fin.last len)) = Sum.inr t; rw [h1]; simp [hembR_exitF]⟩
    refine ⟨?_, ?_⟩
    · convert (mem_filter).mpr ⟨mem_univ _, ?_⟩
      have hsub1 : ∀ D' : Finset (Fin n × Fin n), D' = mask →
          D'.card = 2 * len ∧ ∃ f' : (Fin 2 × Fin (len + 1)) ≃ (Fin n ⊕ Fin n),
            f' (0, 0) = Sum.inl s ∧ f' (1, 0) = Sum.inl l ∧
            ((f' (0, Fin.last len) = Sum.inr t ∧ f' (1, Fin.last len) = Sum.inr r) ∨
             (f' (0, Fin.last len) = Sum.inr r ∧ f' (1, Fin.last len) = Sum.inr t)) ∧
            ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D',
              (f' (j, i.castSucc) = Sum.inl e.1 ∧ f' (j, i.succ) = Sum.inr e.2) ∨
              (f' (j, i.castSucc) = Sum.inr e.2 ∧ f' (j, i.succ) = Sum.inl e.1) := by
        rintro D' rfl
        exact ⟨hmask_card_eq, f, hf00, hf10, hflast, fun j i => ⟨step (j, i), hstep_mem j i, hstep_along j i⟩⟩
      refine hsub1 _ ?_
      ext e; simp only [mask, mem_union, mem_biUnion, mem_univ, true_and]
    · have hD_steps : ∀ e ∈ mask, ∃ (p : Fin 2) (i : Fin len), Along (f (p, i.castSucc)) (f (p, i.succ)) e := by
        intro e he
        rw [← hmask_eq_steps] at he
        obtain ⟨⟨p, i⟩, _, rfl⟩ := mem_image.mp he
        exact ⟨p, i, hstep_along p i⟩
      have hconn_iff := paths_connected_iff f f.injective mask hD_steps hf_step_adj
      have hsum_eq : hitsAt π z (g * k) = ∑ i : Fin g, ((z i).1.image (π i) ∩ (z i).2).card := hitsAt_total π z
      have hsub2 : ∀ (D' : Finset (Fin n × Fin n)) (S' : Fin g → Finset (Fin k)),
          D' = mask → (∀ i, S' i = (z i).1.image (π i) ∩ (z i).2) →
          (Good D' s t ↔ (∑ i : Fin g, (S' i).card) % 2 = 1) := by
        intro D' S' hD' hS'
        rw [hD', good_iff]
        have hsumS' : ∑ i : Fin g, (S' i).card = ∑ i : Fin g, ((z i).1.image (π i) ∩ (z i).2).card :=
          Finset.sum_congr rfl fun i _ => congrArg Finset.card (hS' i)
        rw [hsumS']
        by_cases he : even
        · have hft : f (0, Fin.last len) = Sum.inr t := by
            have h0 : walkAbs (0, Fin.last len) = .inr (pExit false) := by
              dsimp [walkAbs]; simp only [he, hp0_last_eq, ite_true]
            change (embL.sumCongr embR) (walkAbs (0, Fin.last len)) = Sum.inr t
            rw [h0]; simp [hembR_exitF]
          have hconn : Connected mask (.inl s) (.inr t) := by
            rw [← hf00, ← hft]; exact (hconn_iff 0 0 0 (Fin.last len)).mpr rfl
          have hmod : (∑ i : Fin g, ((z i).1.image (π i) ∩ (z i).2).card) % 2 ≠ 1 := by
            dsimp [even] at he; rw [← hsum_eq]; omega
          simp [hconn, hmod]
        · have hft : f (1, Fin.last len) = Sum.inr t := by
            have h1 : walkAbs (1, Fin.last len) = .inr (pExit false) := by
              dsimp [walkAbs]; simp only [he, hp1_last_eq, ite_false]
            change (embL.sumCongr embR) (walkAbs (1, Fin.last len)) = Sum.inr t
            rw [h1]; simp [hembR_exitF]
          have hconn : ¬ Connected mask (.inl s) (.inr t) := by
            rw [← hf00, ← hft, hconn_iff]
            decide
          have hmod : (∑ i : Fin g, ((z i).1.image (π i) ∩ (z i).2).card) % 2 = 1 := by
            dsimp [even] at he; rw [← hsum_eq]; omega
          simp [hconn, hmod]
      refine hsub2 _ _ ?_ ?_
      · ext e; simp only [mask, mem_union, mem_biUnion, mem_univ, true_and]
      · intro i; ext x; simp only [mem_inter, mem_image]

end PEqualNP.Outside.L_lib_3089_aux

theorem PEqualNP.Outside.L_lib_3089 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  ∀ (q g k : ℕ), 0 < q → 0 < g → 0 < k → 1024*q*(q+g*k) ≤ n →
  let B := Fin q
  let I := Fin g
  let K := Fin k
  ∀ (bank : E → B) (src dst : I → B),
    (∀ j, n*n ≤ (2*q)*(Finset.univ.filter (fun e : E => bank e = j)).card) →
    (∀ i, src i ≠ dst i) →
    let Z := Finset K × Finset K
    ∃ (G : I → Finset (Equiv.Perm K)) (base : Finset E)
      (role : Bool × I → Finset E) (P : I → Equiv.Perm K → Finset E)
      (Q : I → Z → Finset E),
      (∀ i, G i ≠ ∅ ∧ k.factorial ≤ (4*q)^(8*k)*(G i).card) ∧
      (∀ u, Disjoint base (role u)) ∧
      (∀ u v, u ≠ v → Disjoint (role u) (role v)) ∧
      (∀ i, (∀ e ∈ role (false,i), bank e = src i) ∧
        (∀ e ∈ role (true,i), bank e = dst i)) ∧
      (∀ i, Set.InjOn (P i) (↑(G i)) ∧ Function.Injective (Q i) ∧
        (∀ π ∈ G i, P i π ⊆ role (false,i)) ∧ (∀ z, Q i z ⊆ role (true,i))) ∧
      ∀ (π : I → Equiv.Perm K) (z : I → Z), (∀ i, π i ∈ G i) →
        let mask := base ∪ Finset.univ.biUnion (fun i => P i (π i) ∪ Q i (z i))
        mask ∈ F ∧ (good mask ↔
          (∑ i, ((z i).1.image (π i) ∩ (z i).2).card) % 2 = 1)) := by
  exact PEqualNP.Outside.L_lib_3089_aux.solve3089
