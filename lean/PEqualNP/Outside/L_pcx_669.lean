import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_669_aux

open Finset

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

noncomputable def fiber {n : ℕ} (f : Fin n → Fin 3) (i : Fin 3) : Finset (Fin n) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  exact univ.filter (fun v => f v = i)

lemma mem_fiber {n : ℕ} {f : Fin n → Fin 3} {v i} : v ∈ fiber f i ↔ f v = i := by
  classical
  simp [fiber]

noncomputable def good {n : ℕ} (G : Edge n → Bool) (d : Fin 3 → ℕ) :
    Finset (Fin n → Fin 3) := by
  classical
  exact univ.filter (fun f => (∀ e : Edge n, G e = true → f e.val.1 ≠ f e.val.2) ∧
    ∀ i, (fiber f i).card = d i)

lemma mem_good {n : ℕ} {G : Edge n → Bool} {d f} :
    f ∈ good G d ↔ (∀ e : Edge n, G e = true → f e.val.1 ≠ f e.val.2) ∧
    ∀ i, (fiber f i).card = d i := by
  classical
  simp [good]

lemma fiber_comp {n : ℕ} (f : Fin n → Fin 3) (σ : Equiv.Perm (Fin 3)) (i) :
    fiber (σ ∘ f) (σ i) = fiber f i := by
  ext x
  simp [mem_fiber]

lemma sum_swap {n : ℕ} (G : Edge n → Bool) (d : Fin 3 → ℕ) (w : Finset (Fin n) → ℚ)
    (i : Fin 3) (hi : d i = d 2) :
    (good G d).sum (fun f => w (fiber f i)) = (good G d).sum (fun f => w (fiber f 2)) := by
  classical
  let σ := Equiv.swap i (2 : Fin 3)
  have hd (j) : d (σ j) = d j := by
    by_cases h : j = i
    · subst j
      simpa [σ] using hi.symm
    by_cases h' : j = 2
    · subst j
      simpa [σ] using hi
    simp [σ, Equiv.swap_apply_of_ne_of_ne h h']
  have maps f (hf : f ∈ good G d) : σ ∘ f ∈ good G d := by
    obtain ⟨hg,hc⟩ := mem_good.mp hf
    apply mem_good.mpr
    refine ⟨fun e he => fun h => hg e he (σ.injective h), ?_⟩
    intro j
    obtain ⟨k,rfl⟩ := σ.surjective j
    rw [fiber_comp, hc, hd]
  apply Finset.sum_bij' (fun f _ => σ ∘ f) (fun f _ => σ ∘ f)
  · exact fun f hf => maps f hf
  · exact fun f hf => maps f hf
  · intro f _
    funext x
    simp [σ]
  · intro f _
    funext x
    simp [σ]
  · intro f _
    have e := fiber_comp f σ i
    simpa [σ] using congrArg w e.symm

noncomputable def total {n : ℕ} (a : ℕ) (w : Finset (Fin n) → ℚ) (f : Fin n → Fin 3) :=
  ∑ i : Fin 3, if (fiber f i).card = a then w (fiber f i) else 0

lemma average {n : ℕ} (G : Edge n → Bool) (d : Fin 3 → ℕ) (w : Finset (Fin n) → ℚ) :
    (good G d).sum (total (d 2) w) =
    (∑ i : Fin 3, if d i = d 2 then (1 : ℚ) else 0) *
      (good G d).sum (fun f => w (fiber f 2)) := by
  classical
  unfold total
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : d i = d 2
  · simp only [hi, ite_true, one_mul]
    rw [← sum_swap G d w i hi]
    apply sum_congr rfl
    intro f hf
    simp [(mem_good.mp hf).2 i, hi]
  · simp only [hi, ite_false, zero_mul]
    apply sum_eq_zero
    intro f hf
    simp [(mem_good.mp hf).2 i, hi]

lemma mult_pos (d : Fin 3 → ℕ) :
    0 < (∑ i : Fin 3, if d i = d 2 then (1 : ℚ) else 0) := by
  rw [Fin.sum_univ_three]
  simp only [ite_true]
  split_ifs <;> norm_num

lemma surj_of_sizes {n : ℕ} (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i)
    (f : Fin n → Fin 3) (hc : ∀ i, (fiber f i).card = d i) : Function.Surjective f := by
  intro i
  have hpos : 0 < (fiber f i).card := by rw [hc]; exact hd i
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v,mem_fiber.mp hv⟩

lemma local_zero {n : ℕ} (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) (w : Finset (Fin n) → ℚ)
    (H : ∀ G, (good G d).sum (fun f => w (fiber f 2)) = 0)
    (f : Fin n → Fin 3) (hc : ∀ i, (fiber f i).card = d i) : total (d 2) w f = 0 := by
  classical
  let G : Edge n → Bool := fun e => decide (f e.val.1 ≠ f e.val.2)
  have hf : f ∈ good G d := mem_good.mpr ⟨fun e he => of_decide_eq_true he,hc⟩
  have hs := surj_of_sizes d hd f hc
  have constancy (g) (hg : g ∈ good G d) : total (d 2) w g = total (d 2) w f := by
    obtain ⟨hp,hgc⟩ := mem_good.mp hg
    have hg' := surj_of_sizes d hd g hgc
    choose r hr using hg'
    have equal (x y) (h : g x = g y) : f x = f y := by
      by_contra hn
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact hp ⟨(x,y),hxy⟩ (by simpa [G] using hn) h
      · exact hn rfl
      · exact hp ⟨(y,x),hyx⟩ (by simpa [G] using Ne.symm hn) h.symm
    let p : Fin 3 → Fin 3 := fun i => f (r i)
    have he (x) : p (g x) = f x := equal _ _ (hr _)
    have sur : Function.Surjective p := fun i => by
      obtain ⟨x,rfl⟩ := hs i
      exact ⟨g x, he x⟩
    let σ : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr sur, sur⟩
    have e : f = σ ∘ g := funext (fun x => (he x).symm)
    rw [e]
    unfold total
    apply Fintype.sum_equiv σ
    intro j
    rw [fiber_comp]
  have h := average G d w
  rw [H, mul_zero, Finset.sum_congr rfl constancy, Finset.sum_const, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (Finset.card_ne_zero.mpr ⟨f,hf⟩))

lemma global_zero {n : ℕ} (d : Fin 3 → ℕ) (w : Finset (Fin n) → ℚ)
    (H : ∀ f, (∀ i, (fiber f i).card = d i) → total (d 2) w f = 0) (G) :
    (good G d).sum (fun f => w (fiber f 2)) = 0 := by
  have h := average G d w
  rw [Finset.sum_eq_zero (fun f hf => H f (mem_good.mp hf).2)] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt (mult_pos d))

noncomputable def paint {n : ℕ} (S T : Finset (Fin n)) (x : Fin n) : Fin 3 :=
  if x ∈ S then 2 else if x ∈ T then 1 else 0

lemma paint_fibers {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) :
    fiber (paint S T) 2 = S ∧ fiber (paint S T) 1 = T ∧ fiber (paint S T) 0 = (S ∪ T)ᶜ := by
  classical
  refine ⟨?_,?_,?_⟩ <;> ext x <;>
    by_cases hx : x ∈ S <;> by_cases hy : x ∈ T <;>
    simp_all [mem_fiber, paint, Finset.disjoint_left]

lemma outside_set {n : ℕ} (B : Finset (Fin n)) (k : ℕ) (hk : B.card + k ≤ n) :
    ∃ A : Finset (Fin n), A.card = k ∧ Disjoint A B := by
  classical
  obtain ⟨A,hA,ha⟩ := Finset.exists_subset_card_eq (s := Bᶜ) (n := k) (by
    rw [Finset.card_compl, Fintype.card_fin]
    omega)
  exact ⟨A,ha,Finset.disjoint_left.mpr (fun _ hx => Finset.mem_compl.mp (hA hx))⟩

lemma three_sum {n : ℕ} (f : Fin n → Fin 3) (p : Fin n → ℚ) :
    (fiber f 0).sum p + (fiber f 1).sum p + (fiber f 2).sum p = univ.sum p := by
  classical
  simp only [fiber, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have e : f x = 0 ∨ f x = 1 ∨ f x = 2 := by omega
  rcases e with e | e | e <;> simp [e]

lemma exchange_repr {n k : ℕ} (hn : n = 3 * (k+1)) (w : Finset (Fin n) → ℚ)
    (H : ∀ S T : Finset (Fin n), S.card = k+1 → T.card = k+1 → Disjoint S T →
      w S + w T + w (S ∪ T)ᶜ = 3) :
    ∃ p : Fin n → ℚ, (∀ S : Finset (Fin n), S.card = k+1 → w S = S.sum p) ∧
      univ.sum p = 3 := by
  classical
  let inc (R : Finset (Fin n)) (x y : Fin n) := w (insert x R) - w (insert y R)
  have pair (R T : Finset (Fin n)) (x y : Fin n) (hr : R.card = k) (ht : T.card = k)
      (h : Disjoint R T) (hx : x ∉ R ∪ T) (hy : y ∉ R ∪ T) : inc R x y = inc T x y := by
    by_cases e : x = y
    · simp [e,inc]
    simp only [mem_union, not_or] at hx hy
    have d1 : Disjoint (insert x R) (insert y T) := by
      simp [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Ne.symm e, hx.2, hy.1, h]
    have d2 : Disjoint (insert y R) (insert x T) := by
      simp [Finset.disjoint_insert_left, Finset.disjoint_insert_right, e, hy.2, hx.1, h]
    have u : insert x R ∪ insert y T = insert y R ∪ insert x T := by
      ext z
      simp only [mem_union, mem_insert]
      tauto
    have h1 := H (insert x R) (insert y T) (by simp [hx.1,hr]) (by simp [hy.2,ht]) d1
    have h2 := H (insert y R) (insert x T) (by simp [hy.1,hr]) (by simp [hx.2,ht]) d2
    rw [u] at h1
    dsimp [inc]
    linarith
  have same (R T : Finset (Fin n)) (x y : Fin n) (hr : R.card = k) (ht : T.card = k)
      (hx : x ∉ R ∪ T) (hy : y ∉ R ∪ T) : inc R x y = inc T x y := by
    let B := insert x (insert y (R ∪ T))
    have hb : B.card ≤ k+k+2 := by
      have h1 := Finset.card_insert_le x (insert y (R ∪ T))
      have h2 := Finset.card_insert_le y (R ∪ T)
      have h3 := Finset.card_union_le R T
      dsimp [B]
      omega
    obtain ⟨A,ha,hd⟩ := outside_set B k (by omega)
    have hB : ∀ z ∈ A, z ≠ x ∧ z ≠ y ∧ z ∉ R ∧ z ∉ T := by
      intro z hz
      have h := Finset.disjoint_left.mp hd hz
      simpa [B, not_or] using h
    simp only [mem_union,not_or] at hx hy
    have hxA : x ∉ A := fun h => (hB x h).1 rfl
    have hyA : y ∉ A := fun h => (hB y h).2.1 rfl
    exact (pair R A x y hr ha (Finset.disjoint_right.mpr (fun z hz => (hB z hz).2.2.1))
      (by simp [hx.1,hxA]) (by simp [hy.1,hyA])).trans
      (pair T A x y ht ha (Finset.disjoint_right.mpr (fun z hz => (hB z hz).2.2.2))
      (by simp [hx.2,hxA]) (by simp [hy.2,hyA])).symm
  have np : 0 < n := by omega
  let o : Fin n := ⟨0,np⟩
  have ctx (x : Fin n) : ∃ R : Finset (Fin n), R.card = k ∧ x ∉ R ∧ o ∉ R := by
    obtain ⟨R,hr,hd⟩ := outside_set ({x,o} : Finset (Fin n)) k (by
      have h := card_insert_le x ({o} : Finset (Fin n))
      simp only [card_singleton] at h
      omega)
    exact ⟨R,hr,fun hx => Finset.disjoint_left.mp hd hx (by simp),
      fun ho => Finset.disjoint_left.mp hd ho (by simp)⟩
  choose C hC using ctx
  let q (x) := inc (C x) x o
  have diff (R : Finset (Fin n)) (x y : Fin n) (hr : R.card = k) (hx : x ∉ R) (hy : y ∉ R) :
      inc R x y = q x - q y := by
    obtain ⟨A,ha,hd⟩ := outside_set ({x,y,o} : Finset (Fin n)) k (by
      have h := card_insert_le x ({y,o} : Finset (Fin n))
      have j := card_insert_le y ({o} : Finset (Fin n))
      simp only [card_singleton] at j
      omega)
    have ax : x ∉ A := fun h => Finset.disjoint_left.mp hd h (by simp)
    have ay : y ∉ A := fun h => Finset.disjoint_left.mp hd h (by simp)
    have ao : o ∉ A := fun h => Finset.disjoint_left.mp hd h (by simp)
    rw [same R A x y hr ha (by simp [hx,ax]) (by simp [hy,ay])]
    dsimp only [q]
    rw [same (C x) A x o (hC x).1 ha (by simp [(hC x).2.1,ax]) (by simp [(hC x).2.2,ao]),
        same (C y) A y o (hC y).1 ha (by simp [(hC y).2.1,ay]) (by simp [(hC y).2.2,ao])]
    dsimp [inc]
    ring
  let err (S : Finset (Fin n)) := w S - S.sum q
  have stable (R : Finset (Fin n)) (x y : Fin n) (hr : R.card = k) (hx : x ∉ R) (hy : y ∉ R) :
      err (insert x R) = err (insert y R) := by
    have h := diff R x y hr hx hy
    dsimp [inc] at h
    simp only [err, Finset.sum_insert hx, Finset.sum_insert hy]
    linarith
  let rec conn (S T : Finset (Fin n)) (hs : S.card = k+1) (ht : T.card = k+1) :
      err S = err T := by
    by_cases e : S = T
    · rw [e]
    have ns : ¬ S ⊆ T := fun h => e (Finset.eq_of_subset_of_card_le h (by omega))
    have nt : ¬ T ⊆ S := fun h => e (Finset.eq_of_subset_of_card_le h (by omega)).symm
    obtain ⟨x,hx,hxT⟩ := Finset.not_subset.mp ns
    obtain ⟨y,hy,hyS⟩ := Finset.not_subset.mp nt
    let R := S.erase x
    have hr : R.card = k := by simp [R,card_erase_of_mem hx,hs]
    have hyR : y ∉ R := fun h => hyS (Finset.mem_of_mem_erase h)
    have ix : insert x R = S := Finset.insert_erase hx
    have hh := stable R x y hr (by simp [R]) hyR
    rw [ix] at hh
    exact hh.trans (conn (insert y R) T (by simp [hyR,hr]) ht)
  termination_by (S \ T).card
  decreasing_by
    have hh : (insert y R \ T) = (S \ T).erase x := by
      ext z
      simp [R]
      grind
    rw [hh, card_erase_of_mem (mem_sdiff.mpr ⟨hx,hxT⟩)]
    have hp := card_pos.mpr (show (S \ T).Nonempty from ⟨x,mem_sdiff.mpr ⟨hx,hxT⟩⟩)
    omega
  obtain ⟨S,hs,_⟩ := outside_set (∅ : Finset (Fin n)) (k+1) (by simp; omega)
  let p (x : Fin n) := q x + err S / (k+1 : ℕ)
  have rep (T : Finset (Fin n)) (ht : T.card = k+1) : w T = T.sum p := by
    have hh := conn T S ht hs
    simp only [p, Finset.sum_add_distrib, Finset.sum_const, ht, nsmul_eq_mul]
    have hp : ((k+1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hc : ((k+1 : ℕ) : ℚ) * (err S / (k+1 : ℕ)) = err S := by field_simp
    rw [hc]
    dsimp [err] at hh ⊢
    linarith
  obtain ⟨T,ht,hd⟩ := outside_set S (k+1) (by omega)
  have hu : (S ∪ T)ᶜ.card = k+1 := by
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint hd.symm]
    omega
  have h := H S T hs ht hd.symm
  rw [rep S hs,rep T ht,rep _ hu] at h
  have t := three_sum (paint S T) p
  obtain ⟨e2,e1,e0⟩ := paint_fibers hd.symm
  rw [e2,e1,e0] at t
  exact ⟨p,rep,by linarith⟩

def sizes (a b c : ℕ) : Fin 3 → ℕ := ![c,b,a]

lemma part_size {n a b c : ℕ} (hn : n = a+b+c) {S T : Finset (Fin n)}
    (hs : S.card = a) (ht : T.card = b) (hd : Disjoint S T) :
    ∀ i, (fiber (paint S T) i).card = sizes a b c i := by
  obtain ⟨e2,e1,e0⟩ := paint_fibers hd
  intro i
  fin_cases i
  · change (fiber (paint S T) 0).card = c
    rw [e0,card_compl,Fintype.card_fin,card_union_of_disjoint hd,hs,ht]
    omega
  · change (fiber (paint S T) 1).card = b
    simpa only [e1] using ht
  · change (fiber (paint S T) 2).card = a
    simpa only [e2] using hs

noncomputable def profile {n : ℕ} (a b c : ℕ) (G : Edge n → Bool) :
    Finset (Fin n → Fin 3) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  exact univ.filter (fun f : Fin n → Fin 3 =>
    (∀ e : Edge n, G e = true → f e.val.1 ≠ f e.val.2) ∧
    (fiber f 2).card = a ∧ (fiber f 1).card = b ∧ (fiber f 0).card = c)

lemma profile_eq {n : ℕ} (a b c : ℕ) (G : Edge n → Bool) :
    profile a b c G = good G (sizes a b c) := by
  classical
  ext f
  rw [mem_good]
  simp only [profile, Finset.mem_filter, Finset.mem_univ, true_and]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h2,h1,h0⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨h 2,h 1,h 0⟩

lemma point_eq {n a b c : ℕ} (hn : n = a+b+c) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (w : Finset (Fin n) → ℚ)
    (H : ∀ G, (good G (sizes a b c)).sum (fun f => w (fiber f 2)-1) = 0) :
    ∀ S T : Finset (Fin n), S.card = a → T.card = b → Disjoint S T →
      (if c = a then w (S ∪ T)ᶜ - 1 else 0) +
      (if b = a then w T - 1 else 0) + (w S - 1) = 0 := by
  intro S T hs ht hd
  have pos : ∀ i, 0 < sizes a b c i := by
    intro i
    fin_cases i <;> simp [sizes] <;> omega
  have h := local_zero _ pos (fun S => w S - 1) H (paint S T) (part_size hn hs ht hd)
  obtain ⟨e2,e1,e0⟩ := paint_fibers hd
  have h0 := part_size hn hs ht hd 0
  change (fiber (paint S T) 0).card = c at h0
  rw [e0] at h0
  unfold total at h
  rw [Fin.sum_univ_three, e0,e1,e2,hs,ht,h0] at h
  change (if c = a then _ else _) + (if b = a then _ else _) + (if a = a then _ else _) = 0 at h
  simpa [add_assoc] using h

end PEqualNP.Outside.L_pcx_669_aux

open PEqualNP.Outside.L_pcx_669_aux in
theorem PEqualNP.Outside.L_pcx_669 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ a b c : ℕ, 0 < a → a ≤ b → b ≤ c →
  let n := a + b + c
  let E := {p : Fin n × Fin n // p.1 < p.2}
  let cls := fun (f : Fin n → Fin 3) (i : Fin 3) =>
    Finset.univ.filter (fun v => f v = i)
  ∀ w : Finset (Fin n) → ℚ,
    (∀ G : E → Bool,
      let F := Finset.univ.filter (fun f : Fin n → Fin 3 =>
        (∀ e : E, G e = true → f e.val.1 ≠ f e.val.2) ∧
        (cls f 2).card = a ∧ (cls f 1).card = b ∧ (cls f 0).card = c)
      F.sum (fun f => w (cls f 2)) = (F.card : ℚ)) ↔
    (if a = c then
       ∃ p : Fin n → ℚ, Finset.univ.sum p = 3 ∧
         ∀ S : Finset (Fin n), S.card = a → w S = S.sum p
     else ∀ S : Finset (Fin n), S.card = a → w S = 1)) := by
  classical
  dsimp only
  intro a b c ha hab hbc w
  let n := a+b+c
  change (∀ G : Edge n → Bool,
    (profile a b c G).sum (fun f => w (fiber f 2)) = ((profile a b c G).card : ℚ)) ↔ _
  simp only [profile_eq]
  let d := sizes a b c
  let W (S : Finset (Fin n)) := w S - 1
  have ziff (G : Edge n → Bool) :
      (good G d).sum (fun f => w (fiber f 2)) = ((good G d).card : ℚ) ↔
      (good G d).sum (fun f => W (fiber f 2)) = 0 := by
    simp [W, Finset.sum_sub_distrib, sub_eq_zero]
  constructor
  · intro H
    have eqn := point_eq (n := n) rfl ha hab hbc w (fun G => (ziff G).mp (H G))
    by_cases e : a = c
    · simp only [eq_true e, ite_true]
      have eb : b = a := by omega
      subst c
      subst b
      cases a with
      | zero => omega
      | succ k =>
        obtain ⟨p,hrep,hp⟩ := exchange_repr (n := n) (k := k) (by dsimp [n]; omega) w (by
          intro S T hs ht hd
          have h := eqn S T hs ht hd
          simp only [ite_true] at h
          linarith)
        exact ⟨p,hp,hrep⟩
    · simp only [eq_false e, ite_false]
      intro S hs
      have ec : c ≠ a := Ne.symm e
      by_cases eb : b = a
      · have pair (X Y : Finset (Fin n)) (hx : X.card = a) (hy : Y.card = a)
            (hd : Disjoint X Y) : w X + w Y = 2 := by
          have h := eqn X Y hx (hy.trans eb.symm) hd
          simp [ec,eb] at h
          linarith
        obtain ⟨T,ht,hd⟩ := outside_set S a (by omega)
        obtain ⟨U,hu,huD⟩ := outside_set (S ∪ T) a (by
          rw [Finset.card_union_of_disjoint hd.symm]
          omega)
        have h1 := pair S T hs ht hd.symm
        have h2 := pair U S hu hs (Finset.disjoint_union_right.mp huD).1
        have h3 := pair U T hu ht (Finset.disjoint_union_right.mp huD).2
        linarith
      · obtain ⟨T,ht,hd⟩ := outside_set S b (by omega)
        have h := eqn S T hs ht hd.symm
        simp [ec,eb] at h
        linarith
  · intro H G
    apply (ziff G).mpr
    apply global_zero
    intro f hf
    have h2 : (fiber f 2).card = a := hf 2
    have h1 : (fiber f 1).card = b := hf 1
    have h0 : (fiber f 0).card = c := hf 0
    unfold total
    rw [Fin.sum_univ_three]
    change (if (fiber f 0).card = a then W (fiber f 0) else 0) +
      (if (fiber f 1).card = a then W (fiber f 1) else 0) +
      (if (fiber f 2).card = a then W (fiber f 2) else 0) = 0
    by_cases e : a = c
    · simp only [eq_true e, ite_true] at H
      obtain ⟨p,hp,hh⟩ := H
      have h1' : (fiber f 1).card = a := by omega
      have h0' : (fiber f 0).card = a := by omega
      simp only [h0',h1',h2,ite_true,W,hh _ h0',hh _ h1',hh _ h2]
      have eq := three_sum f p
      linarith
    · simp only [eq_false e, ite_false] at H
      have allzero (i : Fin 3) :
          (if (fiber f i).card = a then W (fiber f i) else 0) = 0 := by
        split_ifs with h
        · simp [W,H _ h]
        · rfl
      simp only [allzero, add_zero]
