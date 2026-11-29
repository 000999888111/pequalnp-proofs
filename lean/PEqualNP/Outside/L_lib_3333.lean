import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3333

lemma third {k : Nat} (hk : 4 ≤ k) (i j : Fin k) : ∃ m : Fin k, m ≠ i ∧ m ≠ j := by
  by_contra h
  have hs : (Finset.univ : Finset (Fin k)) ⊆ {i, j} := by
    intro m _
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra h'
    rw [not_or] at h'
    exact h ⟨m, h'.1, h'.2⟩
  have h1 := Finset.card_le_card hs
  have h2 : ({i, j} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

def Fits {k : Nat} (P : Finset (Fin k)) (t : (Fin k → Fin k → Fin 3) × (Fin k → Fin 3))
    (x : Fin k → Fin 3) : Prop :=
  (∀ i j, i < j → x i ≠ t.1 i j ∧ x j ≠ t.1 i j) ∧ ∀ i ∈ P, x i ≠ t.2 i

lemma fits_iff {k : Nat} (P : Finset (Fin k)) (p : Fin k → Fin k → Fin 3) (s x : Fin k → Fin 3)
    (hp : ∀ i j, p i j = p j i) :
    Fits P (p, s) x ↔ (∀ i j, i ≠ j → x i ≠ p i j) ∧ ∀ i ∈ P, x i ≠ s i := by
  unfold Fits
  refine and_congr ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩ Iff.rfl
  · rcases lt_or_gt_of_ne hij with h' | h'
    · exact (h i j h').1
    · have := (h j i h').2
      rw [hp i j]
      exact this
  · refine ⟨h i j (ne_of_lt hij), ?_⟩
    have := h j i (ne_of_gt hij)
    rw [hp j i] at this
    exact this

lemma sep {k : Nat} (hk : 4 ≤ k) (P : Finset (Fin k)) (w : Fin k → Fin 3) :
    ∃ t, Fits P t w ∧ ∀ x, Fits P t x → x = w ∨
      ((∃ i : Fin k, i ∉ P ∧ ∃ a : Fin 3, ∀ j, j ≠ i → w j = a) ∧ ∃ c, ∀ j, x j = c) := by
  classical
  by_cases hc : ∃ a, ∀ j, w j = a
  · obtain ⟨a, ha⟩ := hc
    let p : Fin k → Fin k → Fin 3 := fun i j => if i.val % 2 = j.val % 2 then a + 1 else a + 2
    have hp : ∀ i j, p i j = p j i := by
      intro i j
      simp only [p, eq_comm]
    have d1 : ∀ a : Fin 3, a ≠ a + 1 ∧ a ≠ a + 2 := by decide
    have d2 : ∀ a x : Fin 3, x ≠ a + 1 → x ≠ a + 2 → x = a := by decide
    refine ⟨(p, fun _ => a + 1), ?_, ?_⟩
    · rw [fits_iff P p _ _ hp]
      refine ⟨fun i j _ => ?_, fun i _ => ?_⟩
      · rw [ha i]
        simp only [p]
        split_ifs
        exacts [(d1 a).1, (d1 a).2]
      · rw [ha i]
        exact (d1 a).1
    · intro x hx
      rw [fits_iff P p _ _ hp] at hx
      left
      funext i
      rw [ha i]
      have hi := i.isLt
      have same : ∃ j : Fin k, i ≠ j ∧ i.val % 2 = j.val % 2 := by
        by_cases h : i.val + 2 < k
        · refine ⟨⟨i.val + 2, h⟩, ?_, ?_⟩
          · intro e
            have := congrArg Fin.val e
            simp at this
          · simp
        · refine ⟨⟨i.val - 2, by omega⟩, ?_, ?_⟩
          · intro e
            have := congrArg Fin.val e
            simp at this
            omega
          · simp only
            omega
      have diff : ∃ j : Fin k, i ≠ j ∧ ¬ i.val % 2 = j.val % 2 := by
        by_cases h : i.val + 1 < k
        · refine ⟨⟨i.val + 1, h⟩, ?_, ?_⟩
          · intro e
            have := congrArg Fin.val e
            simp at this
          · simp only
            omega
        · refine ⟨⟨i.val - 1, by omega⟩, ?_, ?_⟩
          · intro e
            have := congrArg Fin.val e
            simp at this
            omega
          · simp only
            omega
      obtain ⟨j, hj, hj'⟩ := same
      obtain ⟨l, hl, hl'⟩ := diff
      have e1 := hx.1 i j hj
      have e2 := hx.1 i l hl
      simp only [p, if_pos hj'] at e1
      simp only [p, if_neg hl'] at e2
      exact d2 a _ e1 e2
  · let f : Fin 3 → Fin 3 := fun a => if ∃ j, w j = a + 1 then a + 1 else a + 2
    let p : Fin k → Fin k → Fin 3 := fun i j => if w i = w j then f (w i) else -(w i + w j)
    have hp : ∀ i j, p i j = p j i := by
      intro i j
      simp only [p]
      by_cases h : w i = w j
      · rw [if_pos h, if_pos h.symm, h]
      · rw [if_neg h, if_neg (Ne.symm h), add_comm]
    have d1 : ∀ a : Fin 3, a + 1 ≠ a ∧ a + 2 ≠ a := by decide
    have d3 : ∀ a b : Fin 3, a ≠ b → -(a + b) ≠ a ∧ -(a + b) ≠ b := by decide
    have d4 : ∀ a d : Fin 3, d ≠ a → -(a + d) ≠ a ∧ -(a + -(a + d)) = d := by decide
    have d5 : ∀ a d m : Fin 3, d ≠ a → m ≠ a → m ≠ -(a + d) → m = d := by decide
    have d6 : ∀ a d : Fin 3, d ≠ a → d = a + 1 ∨ (d = a + 2 ∧ -(a + d) = a + 1) := by decide
    have hf : ∀ a, f a ≠ a := by
      intro a
      simp only [f]
      split_ifs
      exacts [(d1 a).1, (d1 a).2]
    have hpw : ∀ i j, w i ≠ p i j := by
      intro i j
      simp only [p]
      split_ifs with h
      · exact (hf _).symm
      · exact (d3 _ _ h).1.symm
    have cover : ∀ i d, d ≠ w i → (∃ j, i ≠ j ∧ p i j = d) ∨ (∀ j, j ≠ i → w j = d) := by
      intro i d hd
      by_cases he : ∃ j, w j = -(w i + d)
      · obtain ⟨j, hj⟩ := he
        left
        have hne : w i ≠ w j := by
          rw [hj]
          exact (d4 _ _ hd).1.symm
        refine ⟨j, fun e => hne (by rw [e]), ?_⟩
        simp only [p, if_neg hne]
        rw [hj]
        exact (d4 _ _ hd).2
      · by_cases hs : ∃ j, j ≠ i ∧ w j = w i
        · obtain ⟨j, hj, hj'⟩ := hs
          left
          refine ⟨j, hj.symm, ?_⟩
          simp only [p, if_pos hj'.symm]
          have : ∃ m, w m ≠ w i := by
            by_contra h
            exact hc ⟨w i, fun m => by_contra fun hm => h ⟨m, hm⟩⟩
          obtain ⟨m, hm⟩ := this
          have hmd : w m = d := d5 _ _ _ hd hm (fun e => he ⟨m, e⟩)
          simp only [f]
          rcases d6 _ _ hd with h | ⟨h, h'⟩
          · rw [if_pos ⟨m, hmd.trans h⟩, ← h]
          · rw [if_neg, ← h]
            rintro ⟨n, hn⟩
            exact he ⟨n, hn.trans h'.symm⟩
        · right
          intro j hj
          exact d5 _ _ _ hd (fun e => hs ⟨j, hj, e⟩) (fun e => he ⟨j, e⟩)
    let Al : Fin k → Prop := fun i => ∃ d, d ≠ w i ∧ ∀ j, j ≠ i → w j = d
    let s : Fin k → Fin 3 := fun i => if h : Al i then h.choose else w i + 1
    have hs : ∀ i, w i ≠ s i := by
      intro i
      simp only [s]
      split_ifs with h
      · exact h.choose_spec.1.symm
      · exact (d1 _).1.symm
    refine ⟨(p, s), ?_, ?_⟩
    · rw [fits_iff P p _ _ hp]
      exact ⟨fun i j _ => hpw i j, fun i _ => hs i⟩
    · intro x hx
      rw [fits_iff P p _ _ hp] at hx
      have pin : ∀ i, x i ≠ w i → ∀ j, j ≠ i → w j = x i := by
        intro i hi
        rcases cover i (x i) hi with ⟨j, hj, e⟩ | h
        · exact absurd e.symm (hx.1 i j hj)
        · exact h
      by_cases hxw : x = w
      · exact Or.inl hxw
      right
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxw
      have hall := pin i hi
      have hAl : Al i := ⟨x i, hi, hall⟩
      have hiP : i ∉ P := by
        intro hiP
        apply hx.2 i hiP
        simp only [s, dif_pos hAl]
        obtain ⟨m, hm, _⟩ := third hk i i
        rw [← hall m hm]
        exact hAl.choose_spec.2 m hm
      refine ⟨⟨i, hiP, x i, hall⟩, x i, fun j => ?_⟩
      by_cases hji : j = i
      · rw [hji]
      by_contra hxj
      have h2 : x j ≠ w j := by
        rw [hall j hji]
        exact hxj
      have h3 := pin j h2
      obtain ⟨m, hmi, hmj⟩ := third hk i j
      have e1 := h3 m hmj
      rw [hall m hmi] at e1
      exact hxj e1.symm

def q {k : Nat} (x : Fin k → Fin 3) : Finset (Fin k → Fin 3) :=
  Finset.univ.image (fun p : Equiv.Perm (Fin 3) => fun i => p (x i))

lemma mem_q {k : Nat} (x y : Fin k → Fin 3) :
    y ∈ q x ↔ ∃ p : Equiv.Perm (Fin 3), (fun i => p (x i)) = y := by
  simp [q]

lemma self_q {k : Nat} (x : Fin k → Fin 3) : x ∈ q x :=
  (mem_q x x).mpr ⟨1, rfl⟩

lemma q_perm {k : Nat} (x : Fin k → Fin 3) (p : Equiv.Perm (Fin 3)) :
    q (fun i => p (x i)) = q x := by
  ext y
  rw [mem_q, mem_q]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r * p, hr⟩
  · rintro ⟨r, hr⟩
    refine ⟨r * p⁻¹, ?_⟩
    rw [← hr]
    funext i
    simp

lemma q_of_mem {k : Nat} (x y : Fin k → Fin 3) (h : y ∈ q x) : q y = q x := by
  obtain ⟨p, rfl⟩ := (mem_q x y).mp h
  exact q_perm x p

lemma move01 : ∀ a b : Fin 3, a ≠ b → ∃ p : Equiv.Perm (Fin 3), p 0 = a ∧ p 1 = b := by
  decide

lemma perm_ext3 : ∀ p r : Equiv.Perm (Fin 3), ∀ a b : Fin 3, a ≠ b → p a = r a → p b = r b →
    p = r := by decide

lemma card_q {k : Nat} (x : Fin k → Fin 3) (h : ∃ i j, x i ≠ x j) : (q x).card = 6 := by
  obtain ⟨i, j, hij⟩ := h
  have hinj : Function.Injective
      (fun p : Equiv.Perm (Fin 3) => fun m : Fin k => p (x m)) := by
    intro p r e
    exact perm_ext3 p r (x i) (x j) hij (congrFun e i) (congrFun e j)
  unfold q
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  rfl

lemma arith1 (n h : Nat) (hle : h + 1 ≤ n) :
    2 ^ (n - 1) + 2 ^ (n - (h + 1)) = 2 ^ (n - h - 1) * (1 + 2 ^ h) := by
  have e1 : n - 1 = (n - h - 1) + h := by omega
  have e2 : n - (h + 1) = n - h - 1 := by omega
  rw [e1, e2, pow_add]
  ring

lemma arith2 (m n : Nat) (hpos : 0 < n) (e : 3 + (n - 1) * 6 = m) : n = (m + 3) / 6 := by
  omega

end PEqualNP.Outside.L_lib_3333

open PEqualNP.Outside.L_lib_3333 in
theorem PEqualNP.Outside.L_lib_3333 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat, 4 ≤ k → ∀ P : Finset (Fin k),
  let W := Fin k → Fin 3
  let rels := (Finset.univ : Finset (Finset W)).filter (fun R =>
    ∀ x ∈ R, ∀ p : Equiv.Perm (Fin 3), (fun i => p (x i)) ∈ R)
  let Q := (Fin k → Fin k → Fin 3) × (Fin k → Fin 3)
  let ans := fun (R : Finset W) (t : Q) => decide (∃ x ∈ R,
    (∀ i j, i < j → x i ≠ t.1 i j ∧ x j ≠ t.1 i j) ∧
      ∀ i ∈ P, x i ≠ t.2 i)
  let singletons := (Finset.univ : Finset W).filter (fun x =>
    ∃ i : Fin k, i ∉ P ∧ ∃ a : Fin 3, ∀ j, j ≠ i → x j = a)
  let enlarge := fun (R : Finset W) =>
    if (fun _ : Fin k => (0 : Fin 3)) ∈ R then R ∪ singletons else R
  let h := k-P.card
  let O := (3^k+3)/6
  (∀ R ∈ rels, ∀ S ∈ rels, ans R = ans S ↔ enlarge R = enlarge S) ∧
    (rels.image ans).card = 2^(O-h-1)*(1+2^h)) := by
  intro k hk P W rels Q ans singletons enlarge h O
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let c0 : W := fun _ => 0
  have hrels : ∀ R : Finset W, R ∈ rels ↔
      ∀ x ∈ R, ∀ p : Equiv.Perm (Fin 3), (fun i => p (x i)) ∈ R := by
    intro R
    simp only [rels, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsing : ∀ x : W, x ∈ singletons ↔
      ∃ i : Fin k, i ∉ P ∧ ∃ a : Fin 3, ∀ j, j ≠ i → x j = a := by
    intro x
    simp only [singletons, Finset.mem_filter, Finset.mem_univ, true_and]
  have hans : ∀ A B : Finset W, ans A = ans B ↔
      ∀ t : Q, ((∃ x ∈ A, Fits P t x) ↔ (∃ x ∈ B, Fits P t x)) := by
    intro A B
    rw [funext_iff]
    refine forall_congr' (fun t => ?_)
    simp only [ans, decide_eq_decide]
    exact Iff.rfl
  have henl : ∀ R : Finset W, enlarge R = if c0 ∈ R then R ∪ singletons else R := by
    intro R
    rfl
  have hconst : ∀ R ∈ rels, ∀ x ∈ R, ∀ a : Fin 3, (∀ j, x j = a) → ∀ b : Fin 3,
      (fun _ : Fin k => b) ∈ R := by
    intro R hR x hx a ha b
    have := (hrels R).mp hR x hx (Equiv.swap a b)
    have e : (fun i => Equiv.swap a b (x i)) = (fun _ : Fin k => b) := by
      funext i
      rw [ha i, Equiv.swap_apply_left]
    rwa [e] at this
  have hred : ∀ R ∈ rels, ans (enlarge R) = ans R := by
    intro R hR
    rw [hans]
    intro t
    rw [henl]
    split_ifs with hc
    · constructor
      · rintro ⟨x, hx, hf⟩
        rcases Finset.mem_union.mp hx with hx | hx
        · exact ⟨x, hx, hf⟩
        obtain ⟨i, hi, a, ha⟩ := (hsing x).mp hx
        refine ⟨fun _ => a, hconst R hR c0 hc 0 (fun _ => rfl) a, ?_, ?_⟩
        · intro u v huv
          have key : a ≠ t.1 u v := by
            by_cases hu : u = i
            · have hv : v ≠ i := fun e => (ne_of_lt huv) (hu.trans e.symm)
              rw [← ha v hv]
              exact (hf.1 u v huv).2
            · rw [← ha u hu]
              exact (hf.1 u v huv).1
          exact ⟨key, key⟩
        · intro u hu
          have hui : u ≠ i := fun e => hi (e ▸ hu)
          show a ≠ t.2 u
          rw [← ha u hui]
          exact hf.2 u hu
      · rintro ⟨x, hx, hf⟩
        exact ⟨x, Finset.mem_union_left _ hx, hf⟩
    · exact Iff.rfl
  have hsub : ∀ R ∈ rels, ∀ S ∈ rels, ans R = ans S → enlarge R ⊆ enlarge S := by
    intro R hR S hS hRS
    rw [hans] at hRS
    have hz : c0 ∈ R → c0 ∈ S := by
      intro hc
      obtain ⟨t, ht, hu⟩ := sep hk P c0
      obtain ⟨x, hx, hf⟩ := (hRS t).mp ⟨c0, hc, ht⟩
      rcases hu x hf with e | ⟨_, c, hcx⟩
      · rwa [e] at hx
      · exact hconst S hS x hx c hcx 0
    have hSE : S ⊆ enlarge S := by
      intro y hy
      rw [henl]
      split_ifs
      · exact Finset.mem_union_left _ hy
      · exact hy
    have hSs : c0 ∈ S → singletons ⊆ enlarge S := by
      intro hc y hy
      rw [henl, if_pos hc]
      exact Finset.mem_union_right _ hy
    have hRsub : R ⊆ enlarge S := by
      intro w hw
      obtain ⟨t, ht, hu⟩ := sep hk P w
      obtain ⟨x, hx, hf⟩ := (hRS t).mp ⟨w, hw, ht⟩
      rcases hu x hf with e | ⟨hws, c, hcx⟩
      · rw [e] at hx
        exact hSE hx
      · exact hSs (hconst S hS x hx c hcx 0) ((hsing w).mpr hws)
    intro w hw
    rw [henl] at hw
    split_ifs at hw with hc
    · rcases Finset.mem_union.mp hw with hw | hw
      · exact hRsub hw
      · exact hSs (hz hc) hw
    · exact hRsub hw
  have hiff : ∀ R ∈ rels, ∀ S ∈ rels, ans R = ans S ↔ enlarge R = enlarge S := by
    intro R hR S hS
    constructor
    · intro e
      exact Finset.Subset.antisymm (hsub R hR S hS e) (hsub S hS R hR e.symm)
    · intro e
      rw [← hred R hR, ← hred S hS, e]
  refine ⟨hiff, ?_⟩
  have hsinv : ∀ x ∈ singletons, ∀ p : Equiv.Perm (Fin 3), (fun i => p (x i)) ∈ singletons := by
    intro x hx p
    obtain ⟨i, hi, a, ha⟩ := (hsing x).mp hx
    exact (hsing _).mpr ⟨i, hi, p a, fun j hj => by rw [ha j hj]⟩
  have henlrel : ∀ R ∈ rels, enlarge R ∈ rels := by
    intro R hR
    rw [henl]
    split_ifs
    · rw [hrels]
      intro x hx p
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ ((hrels R).mp hR x hx p)
      · exact Finset.mem_union_right _ (hsinv x hx p)
    · exact hR
  have himg : rels.image enlarge = rels.filter (fun R => c0 ∈ R → singletons ⊆ R) := by
    ext A
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨R, hR, rfl⟩
      refine ⟨henlrel R hR, fun hc => ?_⟩
      rw [henl] at hc ⊢
      split_ifs at hc ⊢ with h0
      · exact Finset.subset_union_right
      · exact absurd hc h0
    · rintro ⟨hA, hc⟩
      refine ⟨A, hA, ?_⟩
      rw [henl]
      split_ifs with h0
      · exact Finset.union_eq_left.mpr (hc h0)
      · rfl
  have hcard1 : (rels.image ans).card = (rels.image enlarge).card := by
    have e : rels.image ans = (rels.image enlarge).image ans := by
      rw [Finset.image_image]
      exact Finset.image_congr (fun R hR => (hred R hR).symm)
    rw [e]
    apply Finset.card_image_of_injOn
    intro A hA B hB hAB
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hB
    rw [hred R hR, hred S hS] at hAB
    exact (hiff R hR S hS).mp hAB
  let orbs : Finset (Finset W) := Finset.univ.image (fun x : W => q x)
  let phi : Finset (Finset W) → Finset W := fun T => Finset.univ.filter (fun x => q x ∈ T)
  have hphi : ∀ T x, x ∈ phi T ↔ q x ∈ T := by
    intro T x
    simp only [phi, Finset.mem_filter, Finset.mem_univ, true_and]
  have hqR : ∀ R ∈ rels, ∀ x : W, q x ∈ R.image (fun y : W => q y) ↔ x ∈ R := by
    intro R hR x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, e⟩
      have : x ∈ q y := by
        rw [e]
        exact self_q x
      obtain ⟨p, hp⟩ := (mem_q y x).mp this
      rw [← hp]
      exact (hrels R).mp hR y hy p
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hphiimg : ∀ R ∈ rels, phi (R.image (fun y : W => q y)) = R := by
    intro R hR
    ext x
    rw [hphi, hqR R hR]
  have himgphi : ∀ T ⊆ orbs, (phi T).image (fun y : W => q y) = T := by
    intro T hT
    ext o
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hphi T x).mp hx
    · intro ho
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hT ho)
      exact ⟨x, (hphi T _).mpr ho, rfl⟩
  have hphirel : ∀ T, phi T ∈ rels := by
    intro T
    rw [hrels]
    intro x hx p
    rw [hphi] at hx ⊢
    rwa [q_perm]
  have hsubo : ∀ R : Finset W, R.image (fun y : W => q y) ⊆ orbs := by
    intro R
    exact Finset.image_subset_image (Finset.subset_univ R)
  let u : Fin k → W := fun i => Function.update c0 i 1
  let A : Finset (Finset W) := insert (q c0) (Pᶜ.image (fun i => q (u i)))
  have huu : ∀ i, u i i = 1 := fun i => by simp [u]
  have huo : ∀ i m, m ≠ i → u i m = 0 := fun i m hm => by simp [u, c0, hm]
  have hAorb : A ⊆ orbs := by
    intro o ho
    rcases Finset.mem_insert.mp ho with rfl | ho
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ho
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hAcard : A.card = h + 1 := by
    have hnot : q c0 ∉ Pᶜ.image (fun i => q (u i)) := by
      intro hm
      obtain ⟨i, _, e⟩ := Finset.mem_image.mp hm
      have : u i ∈ q c0 := by
        rw [← e]
        exact self_q (u i)
      obtain ⟨p, hp⟩ := (mem_q _ _).mp this
      obtain ⟨m, hm, _⟩ := third hk i i
      have e1 := congrFun hp i
      have e2 := congrFun hp m
      rw [huu] at e1
      rw [huo i m hm] at e2
      exact absurd (e1.symm.trans e2) one_ne_zero
    have hinj : Set.InjOn (fun i => q (u i)) (Pᶜ : Finset (Fin k)) := by
      intro i _ j _ e
      by_contra hij
      have e' : q (u i) = q (u j) := e
      have : u j ∈ q (u i) := by
        rw [e']
        exact self_q (u j)
      obtain ⟨p, hp⟩ := (mem_q _ _).mp this
      obtain ⟨m, hmi, hmj⟩ := third hk i j
      have e1 := congrFun hp m
      have e2 := congrFun hp j
      rw [huo i m hmi, huo j m hmj] at e1
      rw [huo i j (Ne.symm hij), huu] at e2
      exact absurd (e1.symm.trans e2) zero_ne_one
    show (insert (q c0) (Pᶜ.image (fun i => q (u i)))).card = h + 1
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj,
      Finset.card_compl, Fintype.card_fin]
  have hAiff : ∀ R ∈ rels, (c0 ∈ R ∧ singletons ⊆ R) ↔ A ⊆ R.image (fun y : W => q y) := by
    intro R hR
    constructor
    · rintro ⟨hc, hs⟩ o ho
      rcases Finset.mem_insert.mp ho with rfl | ho
      · exact (hqR R hR _).mpr hc
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
        refine (hqR R hR _).mpr (hs ((hsing _).mpr ?_))
        exact ⟨i, Finset.mem_compl.mp hi, 0, fun j hj => huo i j hj⟩
    · intro hA
      have hc : c0 ∈ R := (hqR R hR _).mp (hA (Finset.mem_insert_self _ _))
      refine ⟨hc, fun x hx => ?_⟩
      obtain ⟨i, hi, a, ha⟩ := (hsing x).mp hx
      by_cases hxi : x i = a
      · have e : x = (fun _ => a) := by
          funext j
          by_cases hj : j = i
          · rw [hj, hxi]
          · exact ha j hj
        rw [e]
        exact hconst R hR c0 hc 0 (fun _ => rfl) a
      · obtain ⟨p, p0, p1⟩ := move01 a (x i) (Ne.symm hxi)
        have hu : u i ∈ R := (hqR R hR _).mp (hA (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hi))))
        have e : (fun j => p (u i j)) = x := by
          funext j
          by_cases hj : j = i
          · rw [hj, huu, p1]
          · rw [huo i j hj, p0, ha j hj]
        rw [← e]
        exact (hrels R).mp hR _ hu p
  have hc0o : q c0 ∈ orbs := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hN : (rels.filter (fun R => c0 ∉ R)).card = 2 ^ (orbs.card - 1) := by
    rw [← Finset.card_erase_of_mem hc0o, ← Finset.card_powerset]
    refine Finset.card_bij' (fun R _ => R.image (fun y : W => q y)) (fun T _ => phi T)
      ?_ ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter] at hR
      rw [Finset.mem_powerset]
      intro o ho
      refine Finset.mem_erase.mpr ⟨fun e => ?_, hsubo R ho⟩
      rw [e] at ho
      exact hR.2 ((hqR R hR.1 _).mp ho)
    · intro T hT
      rw [Finset.mem_powerset] at hT
      rw [Finset.mem_filter]
      refine ⟨hphirel T, fun hc => ?_⟩
      exact (Finset.mem_erase.mp (hT ((hphi T _).mp hc))).1 rfl
    · intro R hR
      exact hphiimg R (Finset.mem_filter.mp hR).1
    · intro T hT
      exact himgphi T ((Finset.mem_powerset.mp hT).trans (Finset.erase_subset _ _))
  have hY : (rels.filter (fun R => c0 ∈ R ∧ singletons ⊆ R)).card
      = 2 ^ (orbs.card - A.card) := by
    rw [← Finset.card_Icc_finset hAorb]
    refine Finset.card_bij' (fun R _ => R.image (fun y : W => q y)) (fun T _ => phi T)
      ?_ ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter] at hR
      exact Finset.mem_Icc.mpr ⟨(hAiff R hR.1).mp hR.2, hsubo R⟩
    · intro T hT
      rw [Finset.mem_Icc] at hT
      rw [Finset.mem_filter]
      refine ⟨hphirel T, (hAiff _ (hphirel T)).mpr ?_⟩
      rw [himgphi T hT.2]
      exact hT.1
    · intro R hR
      exact hphiimg R (Finset.mem_filter.mp hR).1
    · intro T hT
      exact himgphi T (Finset.mem_Icc.mp hT).2
  have hsplit : (rels.filter (fun R => c0 ∈ R → singletons ⊆ R)).card
      = (rels.filter (fun R => c0 ∉ R)).card
        + (rels.filter (fun R => c0 ∈ R ∧ singletons ⊆ R)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext R
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro R h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
  have z : Fin k := ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos 3) hk⟩
  have hn : orbs.card = O := by
    have h3 : (q c0).card = 3 := by
      have e : q c0 = Finset.univ.image (fun c : Fin 3 => (fun _ : Fin k => c)) := by
        ext y
        rw [mem_q, Finset.mem_image]
        constructor
        · rintro ⟨p, rfl⟩
          exact ⟨p 0, Finset.mem_univ _, rfl⟩
        · rintro ⟨c, _, rfl⟩
          refine ⟨Equiv.swap 0 c, ?_⟩
          funext i
          exact Equiv.swap_apply_left 0 c
      rw [e, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro a b hab
      exact congrFun hab z
    have h6 : ∀ o ∈ orbs.erase (q c0), o.card = 6 := by
      intro o ho
      obtain ⟨hne, ho⟩ := Finset.mem_erase.mp ho
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ho
      have : ∃ i j, x i ≠ x j := by
        by_contra hcon
        apply hne
        symm
        apply q_of_mem
        rw [mem_q]
        refine ⟨Equiv.swap (x z) 0, ?_⟩
        funext i
        have e : x i = x z := by
          by_contra h'
          exact hcon ⟨i, z, h'⟩
        show Equiv.swap (x z) 0 (x i) = 0
        rw [e, Equiv.swap_apply_left]
      obtain ⟨i, j, hij⟩ := this
      exact card_q x ⟨i, j, hij⟩
    have hfib : (Finset.univ : Finset W).card = ∑ o ∈ orbs, o.card := by
      rw [Finset.card_eq_sum_card_image (fun x : W => q x)]
      refine Finset.sum_congr rfl (fun o ho => ?_)
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ho
      congr 1
      ext y
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨_, e⟩
        rw [← e]
        exact self_q y
      · intro hy
        exact ⟨Finset.mem_univ _, q_of_mem x y hy⟩
    rw [← Finset.add_sum_erase _ _ hc0o, h3, Finset.sum_congr rfl h6, Finset.sum_const,
      Finset.card_erase_of_mem hc0o, smul_eq_mul, Finset.card_univ] at hfib
    have hW : Fintype.card W = 3 ^ k := by
      simp [W]
    rw [hW] at hfib
    have hpos : 0 < orbs.card := Finset.card_pos.mpr ⟨_, hc0o⟩
    exact arith2 _ _ hpos hfib.symm
  have hle := Finset.card_le_card hAorb
  rw [hAcard] at hle
  rw [hcard1, himg, hsplit, hN, hY, hAcard, ← hn]
  exact arith1 _ _ hle
