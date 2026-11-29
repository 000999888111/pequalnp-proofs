import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2864_aux

open BigOperators

abbrev Q := Fin 3

def block {t h : Nat} (g : Fin t → Fin h) (j : Fin h) : Finset (Fin t) :=
  Finset.univ.filter (fun v => g v = j)

def edge {t h : Nat} (g : Fin t → Fin h) (j : Fin h) : Prop :=
  (block g j).card = 2

instance {t h : Nat} (g : Fin t → Fin h) (j : Fin h) : Decidable (edge g j) :=
  inferInstanceAs (Decidable ((block g j).card = 2))

def width {t h : Nat} (g : Fin t → Fin h) (j : Fin h) : Nat :=
  if edge g j then 2 else 3

def cap {t h : Nat} (g : Fin t → Fin h) (j : Fin h) : Nat :=
  if edge g j then 3 else 2

def price {t h : Nat} (g : Fin t → Fin h) : Nat :=
  let e := (Finset.univ.filter (edge g)).card
  2 ^ e * 3 ^ (h - e)

def proper {t h : Nat} (g : Fin t → Fin h) (s : Fin t → Bool)
    (j : Fin h) (x : Fin t → Q) : Prop :=
  ∀ a b, g a = j → g b = j → s a ≠ s b → x a ≠ x b

def avoids {t h : Nat} (g : Fin t → Fin h) (j : Fin h)
    (x m : Fin t → Q) : Prop :=
  ∀ v, g v = j → x v ≠ m v

instance {t h : Nat} (g : Fin t → Fin h) (j : Fin h) (x m : Fin t → Q) :
    Decidable (avoids g j x m) :=
  inferInstanceAs (Decidable (∀ v, g v = j → x v ≠ m v))

def Cover (X : Type) (n : Nat) (ok : (X → Q) → Prop) : Prop :=
  ∃ m : Fin n → X → Q, ∀ x, ok x → ∃ i, ∀ v, x v ≠ m i v

def pattern (i : Fin 6) (p : Q) : Q :=
  ⟨(i.val / 2 + (if i.val % 2 = 0 then p.val else 3 - p.val)) % 3, by omega⟩

theorem pattern_ne : ∀ (i : Fin 6) (a b : Q), a ≠ b → pattern i a ≠ pattern i b := by
  decide +kernel

theorem pair_count : ∀ a b : Q,
    (Finset.univ.filter (fun i : Fin 6 => pattern i 0 ≠ a ∧ pattern i 1 ≠ b)).card ≤ 3 := by
  decide +kernel

theorem triple_count : ∀ a b c : Q,
    (Finset.univ.filter (fun i : Fin 6 =>
      pattern i 0 ≠ a ∧ pattern i 1 ≠ b ∧ pattern i 2 ≠ c)).card ≤ 2 := by
  decide +kernel

theorem two_cover : ∀ a b : Q, a ≠ b →
    (a ≠ 0 ∧ b ≠ 1) ∨ (a ≠ 1 ∧ b ≠ 0) := by
  decide +kernel

theorem no_four : ∀ a a' b b' : Q, a ≠ a' → b ≠ b' →
    a ≠ b → a ≠ b' → a' ≠ b → a' ≠ b' → False := by
  decide +kernel

theorem cycle_step : ∀ a : Q, a + 2 + 1 = a := by
  decide +kernel

def labelSide (b : Bool) : Q := if b then 1 else 0

theorem labelSide_ne : ∀ a b, a ≠ b → labelSide a ≠ labelSide b := by
  decide +kernel

theorem pair_subset {t h : Nat} {g : Fin t → Fin h} {j : Fin h} {l r : Fin t}
    (gl : g l = j) (gr : g r = j) : ({l, r} : Finset (Fin t)) ⊆ block g j := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> simp [block, gl, gr]

theorem block_cover {t h : Nat} (g : Fin t → Fin h) (s : Fin t → Bool) (j : Fin h)
    {l r : Fin t} (gl : g l = j) (gr : g r = j)
    (sl : s l = false) (sr : s r = true) :
    ∃ m : Fin (width g j) → Fin t → Q, ∀ x, proper g s j x → ∃ i, avoids g j x (m i) := by
  have lr : l ≠ r := fun e => by simp [e, sr] at sl
  by_cases ed : edge g j
  · have eq : ({l, r} : Finset (Fin t)) = block g j :=
      Finset.eq_of_subset_of_card_le (pair_subset gl gr) (by
        rw [show (block g j).card = 2 from ed]
        simp [lr])
    have only (v : Fin t) (hv : g v = j) : v = l ∨ v = r := by
      have mem : v ∈ block g j := by simp [block, hv]
      simpa [← eq] using mem
    have wd : width g j = 2 := by simp [width, ed]
    rw [wd]
    refine ⟨fun i v => if i.val = 0 then (if s v = false then 0 else 1)
                        else (if s v = false then 1 else 0), ?_⟩
    intro x hx
    have hlr := hx l r gl gr (by simp [sl, sr])
    rcases two_cover (x l) (x r) hlr with hm | hm
    · refine ⟨0, ?_⟩
      intro v hv
      rcases only v hv with rfl | rfl
      · simpa [sl] using hm.1
      · simpa [sr] using hm.2
    · refine ⟨1, ?_⟩
      intro v hv
      rcases only v hv with rfl | rfl
      · simpa [sl] using hm.1
      · simpa [sr] using hm.2
  · have wd : width g j = 3 := by simp [width, ed]
    rw [wd]
    refine ⟨fun i v => if s v = false then i else i + 1, ?_⟩
    intro x hx
    have cross (a b : Fin t) (ga : g a = j) (gb : g b = j)
        (sa : s a = false) (sb : s b = true) : x a ≠ x b :=
      hx a b ga gb (by simp [sa, sb])
    by_cases left : ∀ v, g v = j → s v = false → x v = x l
    · refine ⟨x l + 2, ?_⟩
      intro v gv
      by_cases sv : s v = false
      · simp [sv, left v gv sv]
      · simpa only [ite_eq_right sv, cycle_step] using
          hx v l gv gl (fun e => sv (e.trans sl))
    · push Not at left
      obtain ⟨a, ga, sa, ha⟩ := left
      have right (v : Fin t) (gv : g v = j) (sv : s v = true) : x v = x r := by
        by_contra hv
        exact no_four (x a) (x l) (x v) (x r) ha hv
          (cross a v ga gv sa sv) (cross a r ga gr sa sr)
          (cross l v gl gv sl sv) (cross l r gl gr sl sr)
      refine ⟨x r, ?_⟩
      intro v gv
      by_cases sv : s v = false
      · simpa [sv] using cross v r gv gr sv sr
      · have st : s v = true := by cases b : s v <;> simp_all
        simp [sv, right v gv st]

theorem block_words {t h : Nat} (g : Fin t → Fin h) (s : Fin t → Bool) (j : Fin h)
    {l r : Fin t} (gl : g l = j) (gr : g r = j)
    (sl : s l = false) (sr : s r = true) :
    ∃ w : Fin 6 → Fin t → Q, (∀ a, proper g s j (w a)) ∧
      ∀ m : Fin t → Q, (Finset.univ.filter (fun i => avoids g j (w i) m)).card ≤ cap g j := by
  classical
  have lr : l ≠ r := fun e => by simp [e, sr] at sl
  by_cases ed : edge g j
  · refine ⟨fun i v => pattern i (labelSide (s v)), ?_, ?_⟩
    · intro i a b _ _ h
      exact pattern_ne i _ _ (labelSide_ne _ _ h)
    · intro m
      rw [cap, ite_eq_left ed]
      refine le_trans (Finset.card_le_card ?_) (pair_count (m l) (m r))
      intro i hi
      have hm := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [labelSide, sl, sr] using And.intro (hm l gl) (hm r gr)⟩
  · obtain ⟨c, gc, cl, cr⟩ : ∃ c, g c = j ∧ c ≠ l ∧ c ≠ r := by
      by_contra no
      have sub : block g j ⊆ ({l, r} : Finset (Fin t)) := by
        intro v hv
        have gv : g v = j := by simpa [block] using hv
        by_cases vl : v = l
        · simp [vl]
        by_cases vr : v = r
        · simp [vr]
        exact (no ⟨v, gv, vl, vr⟩).elim
      have eq := Finset.Subset.antisymm sub (pair_subset gl gr)
      apply ed
      change (block g j).card = 2
      rw [eq]
      simp [lr]
    let tag (v : Fin t) : Q := if v = c then 2 else labelSide (s v)
    have tl : tag l = 0 := by simp [tag, Ne.symm cl, labelSide, sl]
    have tr : tag r = 1 := by simp [tag, Ne.symm cr, labelSide, sr]
    have tc : tag c = 2 := by simp [tag]
    refine ⟨fun i v => pattern i (tag v), ?_, ?_⟩
    · intro i a b _ _ hs
      apply pattern_ne
      by_cases ea : a = c
      · by_cases eb : b = c
        · exact (hs (congrArg s (ea.trans eb.symm))).elim
        · cases sb : s b <;> simp [tag, ea, eb, labelSide, sb]
      · by_cases eb : b = c
        · cases sa : s a <;> simp [tag, ea, eb, labelSide, sa]
        · simpa [tag, ea, eb] using labelSide_ne _ _ hs
    · intro m
      rw [cap, ite_eq_right ed]
      refine le_trans (Finset.card_le_card ?_) (triple_count (m l) (m r) (m c))
      intro i hi
      have hm := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [tl, tr, tc] using And.intro (hm l gl) (And.intro (hm r gr) (hm c gc))⟩

theorem width_prod {t h : Nat} (g : Fin t → Fin h) :
    (∏ j, width g j) = price g := by
  classical
  let es := Finset.univ.filter (edge g)
  let fs := Finset.univ.filter (fun j => ¬ edge g j)
  have u : es ∪ fs = Finset.univ := by
    ext j
    by_cases ed : edge g j <;> simp [es, fs, ed]
  have d : Disjoint es fs := Finset.disjoint_left.mpr fun _ hj hk =>
    (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hj).2
  have hf : fs.card = h - es.card := by
    have hc : es.card + fs.card = h := by
      rw [← Finset.card_union_of_disjoint d, u, Finset.card_univ, Fintype.card_fin]
    omega
  have eprod : (∏ j ∈ es, width g j) = 2 ^ es.card := by
    calc
      _ = ∏ _j ∈ es, (2 : Nat) := Finset.prod_congr rfl fun _ hj => by
        simp [width, (Finset.mem_filter.mp hj).2]
      _ = _ := by simp
  have fprod : (∏ j ∈ fs, width g j) = 3 ^ fs.card := by
    calc
      _ = ∏ _j ∈ fs, (3 : Nat) := Finset.prod_congr rfl fun _ hj => by
        simp [width, (Finset.mem_filter.mp hj).2]
      _ = _ := by simp
  rw [← u, Finset.prod_union d, eprod, fprod, hf]
  rfl

theorem price_pos {t h : Nat} (g : Fin t → Fin h) : 0 < price g := by
  unfold price
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem cap_pos {t h : Nat} (g : Fin t → Fin h) : 0 < ∏ j, cap g j := by
  apply Finset.prod_pos
  intro j _
  by_cases ed : edge g j <;> simp [cap, ed]

theorem cap_product {t h : Nat} (g : Fin t → Fin h) :
    price g * (∏ j, cap g j) = Fintype.card (Fin h → Fin 6) := by
  rw [← width_prod, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ _j : Fin h, (6 : Nat) := Finset.prod_congr rfl fun j _ => by
      by_cases ed : edge g j <;> simp [width, cap, ed]
    _ = _ := by simp [Fintype.card_pi]

theorem cover_finite {X I : Type} [Fintype I] {n : Nat} {ok : (X → Q) → Prop}
    (m : I → X → Q) (bound : Fintype.card I ≤ n)
    (covered : ∀ x, ok x → ∃ i, ∀ v, x v ≠ m i v) : Cover X n ok := by
  classical
  let e := Fintype.equivFin I
  let emb (a : I) := Fin.castLE bound (e a)
  have inj : Function.Injective emb := by
    intro a b eq
    have values := congrArg (fun z : Fin n => z.val) eq
    exact e.injective (Fin.ext values)
  refine ⟨fun i v => if h : ∃ a, emb a = i then m h.choose v else 0, ?_⟩
  intro x hx
  obtain ⟨a, ha⟩ := covered x hx
  refine ⟨emb a, fun v => ?_⟩
  have he : ∃ b, emb b = emb a := ⟨a, rfl⟩
  simpa only [dite_eq_left he, inj he.choose_spec] using ha v

theorem sparse {h n p : Nat} (k : Fin h → Nat) (D : Fin n → Fin h → Finset (Fin 6))
    (lim : ∀ i j, (D i j).card ≤ k j)
    (total : p * (∏ j, k j) = Fintype.card (Fin h → Fin 6))
    (pp : 0 < p) (kp : 0 < ∏ j, k j) :
    ∃ w : Fin h → Fin 6, (Finset.univ.filter (fun i => ∀ j, w j ∈ D i j)).card ≤ n / p := by
  classical
  let W := Fin h → Fin 6
  let rows (w : W) := Finset.univ.filter (fun i => ∀ j, w j ∈ D i j)
  let cols (i : Fin n) : Finset W := Finset.univ.filter (fun w => ∀ j, w j ∈ D i j)
  have each (i : Fin n) : (cols i).card ≤ ∏ j, k j := by
    let e : (cols i : Type) ≃ (∀ j, (D i j : Type)) :=
      { toFun := fun w j => ⟨w.val j, (Finset.mem_filter.mp w.property).2 j⟩
        invFun := fun w => ⟨fun j => (w j).val,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (w j).property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc
      _ = ∏ j, (D i j).card := by
        simpa only [Fintype.card_coe, Fintype.card_pi] using Fintype.card_congr e
      _ ≤ _ := Finset.prod_le_prod (fun j _ => lim i j)
  let swap : (Σ w : W, (rows w : Type)) ≃ (Σ i : Fin n, (cols i : Type)) :=
    { toFun := fun ⟨w, i⟩ => ⟨i.val, w,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.property).2⟩⟩
      invFun := fun ⟨i, w⟩ => ⟨w.val, i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp w.property).2⟩⟩
      left_inv := by rintro ⟨w, i, hi⟩; rfl
      right_inv := by rintro ⟨i, w, hw⟩; rfl }
  have same : (∑ w, (rows w).card) = ∑ i, (cols i).card := by
    simpa only [Fintype.card_sigma, Fintype.card_coe] using Fintype.card_congr swap
  change ∃ w, (rows w).card ≤ n / p
  by_contra hn
  push Not at hn
  have lower : Fintype.card W * (n / p + 1) ≤ ∑ w, (rows w).card := by
    calc
      _ = ∑ _w : W, (n / p + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun w _ => Nat.succ_le_of_lt (hn w))
  have upper : (∑ i, (cols i).card) ≤ n * ∏ j, k j := by
    calc
      _ ≤ ∑ _i : Fin n, ∏ j, k j := Finset.sum_le_sum (fun i _ => each i)
      _ = _ := by simp
  have compare : (p * (n / p + 1)) * (∏ j, k j) ≤ n * ∏ j, k j := by
    rw [Nat.mul_right_comm p (n / p + 1), total]
    exact lower.trans (same.le.trans upper)
  have tooSmall : n < p * (n / p + 1) := by
    rw [Nat.mul_comm p]
    exact (Nat.div_lt_iff_lt_mul pp).mp (Nat.lt_succ_self _)
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right tooSmall kp)) compare

def combined {t h f : Nat} (g : Fin t → Fin h) (s : Fin t → Bool)
    (P : (Fin f → Q) → Prop) (x : Fin t ⊕ Fin f → Q) : Prop :=
  P (fun v => x (.inr v)) ∧
    ∀ a b, g a = g b → s a ≠ s b → x (.inl a) ≠ x (.inl b)

theorem assemble {t h f n : Nat} (g : Fin t → Fin h) (s : Fin t → Bool)
    (P : (Fin f → Q) → Prop) (full : ∀ j b, ∃ v, g v = j ∧ s v = b) :
    Cover (Fin t ⊕ Fin f) n (combined g s P) ↔ Cover (Fin f) (n / price g) P := by
  classical
  choose l hl using fun j => full j false
  choose r hr using fun j => full j true
  constructor
  · rintro ⟨m, hm⟩
    choose w hw using fun j =>
      block_words g s j (hl j).1 (hr j).1 (hl j).2 (hr j).2
    let D (i : Fin n) (j : Fin h) :=
      Finset.univ.filter (fun a => avoids g j (w j a) (fun v => m i (.inl v)))
    obtain ⟨u, hu⟩ := sparse (cap g) D
      (fun i j => (hw j).2 (fun v => m i (.inl v))) (cap_product g) (price_pos g) (cap_pos g)
    let S := Finset.univ.filter (fun i => ∀ j, u j ∈ D i j)
    refine cover_finite (fun i : S => fun v => m i.val (.inr v))
      (by simpa only [Fintype.card_coe] using hu) ?_
    intro x hx
    let z : Fin t ⊕ Fin f → Q := Sum.elim (fun v => w (g v) (u (g v)) v) x
    have hz : combined g s P z := by
      refine ⟨hx, fun a b gab sab => ?_⟩
      simpa only [z, Sum.elim_inl, gab] using (hw (g b)).1 (u (g b)) a b gab rfl sab
    obtain ⟨i, hi⟩ := hm z hz
    have hS : i ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v gv => ?_⟩
      simpa only [z, Sum.elim_inl, gv] using hi (Sum.inl v)
    exact ⟨⟨i, hS⟩, fun v => hi (Sum.inr v)⟩
  · rintro ⟨m, hm⟩
    choose box hbox using fun j =>
      block_cover g s j (hl j).1 (hr j).1 (hl j).2 (hr j).2
    let I := ∀ j, Fin (width g j)
    have bound : Fintype.card (I × Fin (n / price g)) ≤ n := by
      rw [Fintype.card_prod, Fintype.card_fin, show Fintype.card I = price g by
        simpa only [I, Fintype.card_pi, Fintype.card_fin] using width_prod g]
      rw [Nat.mul_comm (price g)]
      exact Nat.div_mul_le_self _ _
    refine cover_finite (fun p : I × Fin (n / price g) =>
      Sum.elim (fun v => box (g v) (p.1 (g v)) v) (m p.2)) bound ?_
    intro z hz
    obtain ⟨i, hi⟩ := hm _ hz.1
    have pro (j : Fin h) : proper g s j (fun v => z (.inl v)) :=
      fun a b ga gb sab => hz.2 a b (ga.trans gb.symm) sab
    choose a ha using fun j => hbox j _ (pro j)
    refine ⟨(a, i), ?_⟩
    rintro (v | v)
    · exact ha (g v) v rfl
    · exact hi v

end PEqualNP.Outside.L_lib_2864_aux

open PEqualNP.Outside.L_lib_2864_aux in
theorem PEqualNP.Outside.L_lib_2864 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ t h s N : Nat, let T := Fin t
  let F := Fin s
  let Q := Fin 3
  ∀ (grp : T → Fin h) (side : T → Bool) (P : (F → Q) → Prop),
  (∀ j b, ∃ v, grp v=j ∧ side v=b) →
  let edges := (Finset.univ.filter (fun j => (Finset.univ.filter (fun v => grp v=j)).card=2)).card
  let price := 2^edges * 3^(h-edges)
  let covers := fun (X : Type) (k : Nat) (ok : (X → Q) → Prop) =>
    ∃ miss : Fin k → X → Q, ∀ x, ok x → ∃ i, ∀ v, x v ≠ miss i v
  covers (T ⊕ F) N (fun x => P (fun v => x (.inr v)) ∧
      ∀ a b, grp a=grp b → side a≠side b → x (.inl a)≠x (.inl b)) ↔
    covers F (N / price) P := by
  intro t h s N T F C grp side P full es p covers
  have he : es = (Finset.univ.filter (edge grp)).card := by
    refine congrArg (fun z : Finset (Fin h) => z.card) ?_
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, edge]
    refine Iff.of_eq (congrArg (fun z : Finset (Fin t) => z.card = 2) ?_)
    ext v
    simp [block]
  have hp : p = price grp := by
    change 2 ^ es * 3 ^ (h - es) = _
    rw [he]
    rfl
  change Cover (Fin t ⊕ Fin s) N (combined grp side P) ↔ Cover (Fin s) (N / p) P
  rw [hp]
  exact assemble grp side P full
