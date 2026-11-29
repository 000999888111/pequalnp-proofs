import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_546

open Classical

noncomputable section

def legal {V : Type} (X : Finset (V × V)) : Prop :=
  ∃ s : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ s i = j

def pos {V : Type} [Fintype V] [DecidableEq V] (low : V → Prop) :
    Finset (V × V) :=
  Finset.univ.filter (fun e => low e.1 ↔ low e.2)

def mix {V : Type} [DecidableEq V] (P X Y : Finset (V × V)) :
    Finset (V × V) := ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)

def mix' {V : Type} [DecidableEq V] (P X Y : Finset (V × V)) :
    Finset (V × V) := ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)

def readTop {V : Type} [DecidableEq V] (low : V → Prop)
    (X : Finset (V × V)) : Finset V :=
  (X.filter (fun e => low e.1 ∧ low e.2)).image Prod.fst

lemma mem_pos {V : Type} [Fintype V] [DecidableEq V] (low : V → Prop) (i j : V) :
    (i,j) ∈ pos low ↔ (low i ↔ low j) := by
  simp [pos]

lemma row_unique {V : Type} {X : Finset (V × V)} (hX : legal X)
    {e f : V × V} (he : e ∈ X) (hf : f ∈ X) (h : e.1 = f.1) : e = f := by
  rcases hX with ⟨s, hs⟩
  exact Prod.ext h ((hs e.1 e.2).mp he ▸ (hs f.1 f.2).mp hf ▸ congrArg s h)

lemma col_unique {V : Type} {X : Finset (V × V)} (hX : legal X)
    {e f : V × V} (he : e ∈ X) (hf : f ∈ X) (h : e.2 = f.2) : e = f := by
  rcases hX with ⟨s, hs⟩
  exact Prod.ext (s.injective (((hs e.1 e.2).mp he).trans (h.trans ((hs f.1 f.2).mp hf).symm))) h

lemma diff_sign {V K : Type} [DecidableEq V] (P X Y : Finset (V × V))
    (key : V × V → K)
    (hM : ∀ {e f}, e ∈ mix P X Y → f ∈ mix P X Y → key e = key f → e = f)
    (hJ : ∀ {e f}, e ∈ mix' P X Y → f ∈ mix' P X Y → key e = key f → e = f)
    {e f : V × V} (ex : e ∈ X) (fx : f ∉ X) (_ey : e ∉ Y) (fy : f ∈ Y)
    (keyEq : key e = key f) : e ∈ P ↔ f ∉ P := by
  have hne : e ≠ f := fun h => fx (h ▸ ex)
  constructor
  · intro ep fp
    apply hne (hM ?_ ?_ keyEq)
    · simp [mix, ex, ep]
    · simp [mix, fy, fp]
  · intro fp
    by_contra ep
    apply hne (hJ ?_ ?_ keyEq)
    · simp [mix', ex, ep]
    · simp [mix', fy, fp]

lemma readTop_spec {V : Type} [DecidableEq V] (low : V → Prop)
    {X : Finset (V × V)} (s : Equiv.Perm V) (hs : ∀ i j, (i,j) ∈ X ↔ s i = j)
    (i : V) : i ∈ readTop low X ↔ low i ∧ low (s i) := by
  constructor
  · intro hi
    obtain ⟨⟨r,c⟩, hrc, hr⟩ := Finset.mem_image.mp hi
    change r = i at hr
    subst r
    obtain ⟨hX, ht, hc⟩ := Finset.mem_filter.mp hrc
    exact ⟨ht, (hs i c).mp hX ▸ hc⟩
  · rintro ⟨hi,hsi⟩
    exact Finset.mem_image.mpr ⟨(i,s i), Finset.mem_filter.mpr ⟨(hs i (s i)).mpr rfl,hi,hsi⟩,rfl⟩

lemma on_diff_top {V : Type} [Fintype V] [DecidableEq V] (low : V → Prop)
    {X Y : Finset (V × V)}
    (s t : Equiv.Perm V) (hs : ∀ i j, (i,j) ∈ X ↔ s i = j)
    (ht : ∀ i j, (i,j) ∈ Y ↔ t i = j)
    (hM : legal (mix (pos low) X Y)) (hJ : legal (mix' (pos low) X Y))
    (hr : readTop low X = readTop low Y) :
    ∀ i, (low i ↔ low (s i)) → s i = t i := by
  intro i hp
  by_contra hd
  have rowSign (r : V) (hd' : s r ≠ t r) : (low r ↔ low (s r)) ↔ ¬(low r ↔ low (t r)) := by
    have hh := diff_sign (pos low) X Y Prod.fst
      (fun he hf h => row_unique hM he hf h) (fun he hf h => row_unique hJ he hf h)
      ((hs r _).mpr rfl) (fun h => hd' ((hs r _).mp h))
      (fun h => hd' ((ht r _).mp h).symm) ((ht r _).mpr rfl) rfl
    simpa only [mem_pos] using hh
  have agree (r : V) (h : low r) : low (s r) ↔ low (t r) := by
    have heq : r ∈ readTop low X ↔ r ∈ readTop low Y := by rw [hr]
    have hh := (readTop_spec low s hs r).symm.trans (heq.trans (readTop_spec low t ht r))
    simpa [h] using hh
  have hi : ¬low i := by
    intro hi
    apply (rowSign i hd).mp hp
    simpa [hi] using (agree i hi).mp (hp.mp hi)
  have hj : ¬low (s i) := fun h => hi (hp.mpr h)
  let r := t.symm (s i)
  have htr : t r = s i := t.apply_symm_apply (s i)
  have hri : r ≠ i := fun h => hd ((congrArg t h).symm.trans htr).symm
  have hsr : s r ≠ s i := fun h => hri (s.injective h)
  have hcol := diff_sign (pos low) X Y Prod.snd
      (fun he hf h => col_unique hM he hf h) (fun he hf h => col_unique hJ he hf h)
      ((hs i _).mpr rfl) (fun h => hsr ((hs r _).mp h))
      (fun h => hd ((ht i _).mp h).symm) ((ht r _).mpr htr) rfl
  have hrOff : ¬(low r ↔ low (s i)) := (mem_pos low r (s i)).not.mp
    (hcol.mp ((mem_pos low i (s i)).mpr hp))
  have hrlow : low r := by by_contra hh; exact hrOff (iff_of_false hh hj)
  have hdiff : s r ≠ t r := htr ▸ hsr
  have hrt : ¬low (t r) := htr ▸ hj
  have hrs : ¬low (s r) := fun h => hrt ((agree r hrlow).mp h)
  have hh := rowSign r hdiff
  have hOff : ¬(low r ↔ low (t r)) := fun h => hrt (h.mp hrlow)
  exact hrs ((hh.mpr hOff).mp hrlow)

lemma readTop_inj {V : Type} [Fintype V] [DecidableEq V] (low : V → Prop)
    {X Y : Finset (V × V)} (hX : legal X) (hY : legal Y)
    (hM : legal (mix (pos low) X Y)) (hJ : legal (mix' (pos low) X Y))
    (hr : readTop low X = readTop low Y) : X = Y := by
  obtain ⟨s, hs⟩ := hX
  obtain ⟨t, ht⟩ := hY
  have hmSwap : mix (pos low) Y X = mix (pos low) X Y := by simp [mix, Finset.inter_comm, Finset.union_comm]
  have hjSwap : mix' (pos low) Y X = mix' (pos low) X Y := by simp [mix', Finset.inter_comm, Finset.union_comm]
  have eq (i : V) : s i = t i := by
    by_cases hp : low i ↔ low (s i)
    · exact on_diff_top low s t hs ht hM hJ hr i hp
    · by_contra hne
      have hh := diff_sign (pos low) X Y Prod.fst
        (fun he hf h => row_unique hM he hf h) (fun he hf h => row_unique hJ he hf h)
        ((hs i _).mpr rfl) (fun h => hne ((hs i _).mp h))
        (fun h => hne ((ht i _).mp h).symm) ((ht i _).mpr rfl) rfl
      have htp : low i ↔ low (t i) := by
        by_contra h
        exact hp ((mem_pos low i (s i)).mp (hh.mpr fun f => h ((mem_pos low i (t i)).mp f)))
      apply hne
      exact (on_diff_top low t s ht hs (hmSwap ▸ hM) (hjSwap ▸ hJ) hr.symm i htp).symm
  ext ⟨i,j⟩
  rw [hs, ht, eq]

lemma mem_readTop_iff {V : Type} [DecidableEq V] (low : V → Prop)
    (X : Finset (V × V)) (i : V) :
    i ∈ readTop low X ↔ ∃ j, (i,j) ∈ X ∧ low i ∧ low j := by
  constructor
  · intro hi
    obtain ⟨⟨r,c⟩, hrc, hr⟩ := Finset.mem_image.mp hi
    change r = i at hr
    subst r
    exact ⟨c, Finset.mem_filter.mp hrc⟩
  · rintro ⟨j,h⟩
    exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr h, rfl⟩

lemma on_mix_mem {V : Type} [DecidableEq V] (P X Y : Finset (V × V))
    {e : V × V} (h : e ∈ P) :
    (e ∈ mix P X Y ↔ e ∈ X ∨ e ∈ Y) ∧
      (e ∈ mix' P X Y ↔ e ∈ X ∧ e ∈ Y) := by
  simp [mix, mix', h]

lemma readTop_mix {V : Type} [Fintype V] [DecidableEq V] (low : V → Prop)
    (X Y : Finset (V × V)) :
    readTop low (mix (pos low) X Y) = readTop low X ∪ readTop low Y := by
  ext i
  simp only [Finset.mem_union, mem_readTop_iff]
  constructor
  · rintro ⟨j,h,hi,hj⟩
    rcases (on_mix_mem (pos low) X Y ((mem_pos low i j).mpr (iff_of_true hi hj))).1.mp h with hx | hy
    · exact Or.inl ⟨j,hx,hi,hj⟩
    · exact Or.inr ⟨j,hy,hi,hj⟩
  · rintro (⟨j,h,hi,hj⟩ | ⟨j,h,hi,hj⟩)
    · exact ⟨j,(on_mix_mem (pos low) X Y ((mem_pos low i j).mpr (iff_of_true hi hj))).1.mpr (Or.inl h),hi,hj⟩
    · exact ⟨j,(on_mix_mem (pos low) X Y ((mem_pos low i j).mpr (iff_of_true hi hj))).1.mpr (Or.inr h),hi,hj⟩

lemma readTop_mix' {V : Type} [Fintype V] [DecidableEq V] (low : V → Prop)
    (X Y : Finset (V × V)) (hM : legal (mix (pos low) X Y)) :
    readTop low (mix' (pos low) X Y) = readTop low X ∩ readTop low Y := by
  ext i
  simp only [Finset.mem_inter, mem_readTop_iff]
  constructor
  · rintro ⟨j,h,hi,hj⟩
    have hm := (on_mix_mem (pos low) X Y ((mem_pos low i j).mpr (iff_of_true hi hj))).2.mp h
    exact ⟨⟨j,hm.1,hi,hj⟩,⟨j,hm.2,hi,hj⟩⟩
  · rintro ⟨⟨j,hx,hi,hj⟩, ⟨k,hy,_,hk⟩⟩
    have hjP := (mem_pos low i j).mpr (iff_of_true hi hj)
    have hkP := (mem_pos low i k).mpr (iff_of_true hi hk)
    have hej := (on_mix_mem (pos low) X Y hjP).1.mpr (Or.inl hx)
    have hek := (on_mix_mem (pos low) X Y hkP).1.mpr (Or.inr hy)
    have he : j = k := congrArg Prod.snd (row_unique hM hej hek rfl)
    subst k
    exact ⟨j,(on_mix_mem (pos low) X Y hjP).2.mpr ⟨hx,hy⟩,hi,hj⟩

lemma readTop_card {V : Type} [DecidableEq V] (low : V → Prop)
    {X : Finset (V × V)} (hX : legal X) :
    (readTop low X).card = (X.filter (fun e => low e.1 ∧ low e.2)).card := by
  apply Finset.card_image_iff.mpr
  intro e he f hf h
  exact row_unique hX (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 h

def graph {V : Type} [Fintype V] [DecidableEq V] (s : Equiv.Perm V) :
    Finset (V × V) := Finset.univ.image (fun i => (i,s i))

lemma mem_graph {V : Type} [Fintype V] [DecidableEq V] (s : Equiv.Perm V) (i j : V) :
    (i,j) ∈ graph s ↔ s i = j := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    exact congrArg s (congrArg Prod.fst hk).symm |>.trans (congrArg Prod.snd hk)
  · rintro rfl
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

lemma legal_graph {V : Type} [Fintype V] [DecidableEq V] (s : Equiv.Perm V) :
    legal (graph s) := ⟨s,mem_graph s⟩

lemma legal_eq_graph {V : Type} [Fintype V] [DecidableEq V] {X : Finset (V × V)} :
    legal X ↔ ∃ s, graph s = X := by
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s,?_⟩
    ext ⟨i,j⟩
    rw [mem_graph,hs]
  · rintro ⟨s,rfl⟩
    exact legal_graph s

lemma graph_injective {V : Type} [Fintype V] [DecidableEq V] :
    Function.Injective (graph : Equiv.Perm V → Finset (V × V)) := by
  intro s t h
  ext i
  exact (mem_graph s i (t i)).mp (h ▸ (mem_graph t i (t i)).mpr rfl)

def lowRows (n q : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val < q)

def smallTop {n q : ℕ} (h : q ≤ n) (X : Finset (Fin n × Fin n)) : Finset (Fin q) :=
  Finset.univ.filter (fun i => Fin.castLE h i ∈ readTop (fun r : Fin n => r.val < q) X)

lemma readTop_cast {n q : ℕ} (h : q ≤ n) (X : Finset (Fin n × Fin n)) :
    (smallTop h X).image (Fin.castLE h) = readTop (fun r : Fin n => r.val < q) X := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hj).2
  · intro hi
    obtain ⟨j,hx,hlo,hlj⟩ := (mem_readTop_iff _ _ _).mp hi
    exact Finset.mem_image.mpr ⟨⟨i.val,hlo⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩

lemma smallTop_card {n q : ℕ} (h : q ≤ n) {X : Finset (Fin n × Fin n)} (hX : legal X) :
    (smallTop h X).card = (X.filter (fun e => e.1.val < q ∧ e.2.val < q)).card := by
  have hc := readTop_card (fun i : Fin n => i.val < q) hX
  rw [← readTop_cast h, Finset.card_image_of_injective _ (Fin.castLE_injective h)] at hc
  rw [hc]
  congr 1
  ext e
  simp

lemma readTop_graph {n q : ℕ} (s : Equiv.Perm (Fin n)) :
    readTop (fun r : Fin n => r.val < q) (graph s) = ((lowRows n q).image s.symm) ∩ lowRows n q := by
  ext i
  simp only [readTop_spec _ s (mem_graph s), Finset.mem_inter]
  constructor
  · intro hi
    exact ⟨Finset.mem_image.mpr ⟨s i, by simp [lowRows,hi.2], s.symm_apply_apply i⟩,
      by simp [lowRows,hi.1]⟩
  · intro hi
    obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hi.1
    have hjEq : j = s i := by rw [← heq, s.apply_symm_apply]
    exact ⟨by simpa [lowRows] using hi.2, by simpa [lowRows, hjEq] using hj⟩

end

end PEqualNP.Outside.L_pcx_546

namespace PEqualNP.Outside.L_pcx_546

lemma card_perm_image_eq (N : ℕ) (S U : Finset (Fin N)) (hSU : S.card = U.card) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin N) => S.image p = U)).card =
      S.card.factorial * (N - S.card).factorial := by
  classical
  let e1 : {p : Equiv.Perm (Fin N) // S.image p = U} ≃
      ({x : Fin N // x ∈ S} ≃ {x : Fin N // x ∈ U}) ×
      ({x : Fin N // x ∉ S} ≃ {x : Fin N // x ∉ U}) :=
    { toFun := fun ⟨p, hp⟩ =>
        (⟨fun x => ⟨p x.1, by rw [← hp]; exact Finset.mem_image_of_mem p x.2⟩,
          fun y => ⟨p.symm y.1, by
            have hy : y.1 ∈ S.image p := by rw [hp]; exact y.2
            rcases Finset.mem_image.mp hy with ⟨x, hx, hpx⟩
            have : p.symm y.1 = x := by rw [← hpx, p.symm_apply_apply]
            rwa [this]⟩,
          fun x => by ext; simp,
          fun y => by ext; simp⟩,
         ⟨fun x => ⟨p x.1, by
            intro hmem
            rw [← hp] at hmem
            rcases Finset.mem_image.mp hmem with ⟨z, hz, hpz⟩
            have : z = x.1 := p.injective hpz
            exact x.2 (this ▸ hz)⟩,
          fun y => ⟨p.symm y.1, by
            intro hmem
            have h1 : p (p.symm y.1) ∈ S.image p := Finset.mem_image_of_mem p hmem
            rw [hp, p.apply_symm_apply] at h1
            exact y.2 h1⟩,
          fun x => by ext; simp,
          fun y => by ext; simp⟩)
      invFun := fun ⟨f, g⟩ =>
        ⟨⟨fun x => if hx : x ∈ S then (f ⟨x, hx⟩).1 else (g ⟨x, hx⟩).1,
          fun y => if hy : y ∈ U then (f.symm ⟨y, hy⟩).1 else (g.symm ⟨y, hy⟩).1,
          fun x => by
            by_cases hx : x ∈ S
            · simp only [hx, ↓reduceDIte, (f ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
            · simp only [hx, ↓reduceDIte, (g ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply],
          fun y => by
            by_cases hy : y ∈ U
            · simp only [hy, ↓reduceDIte, (f.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
            · simp only [hy, ↓reduceDIte, (g.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]⟩,
         by
           ext y
           simp only [Finset.mem_image, Equiv.coe_fn_mk]
           constructor
           · rintro ⟨x, hx, rfl⟩
             simp only [hx, ↓reduceDIte, (f ⟨x, hx⟩).2]
           · intro hy
             refine ⟨(f.symm ⟨y, hy⟩).1, (f.symm ⟨y, hy⟩).2, ?_⟩
             simp only [(f.symm ⟨y, hy⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]⟩
      left_inv := fun ⟨p, hp⟩ => by
        ext x
        by_cases hx : x ∈ S <;> simp [hx]
      right_inv := fun ⟨f, g⟩ => by
        ext x
        · simp [x.2]
        · simp [x.2] }
  have hc1 : (Finset.univ.filter (fun p : Equiv.Perm (Fin N) => S.image p = U)).card =
      Fintype.card {p : Equiv.Perm (Fin N) // S.image p = U} := by
    rw [Fintype.card_subtype]
  rw [hc1, Fintype.card_congr e1, Fintype.card_prod]
  have hS : Fintype.card {x : Fin N // x ∈ S} = S.card := Fintype.card_coe S
  have hU : Fintype.card {x : Fin N // x ∈ U} = U.card := Fintype.card_coe U
  have hSc : Fintype.card {x : Fin N // x ∉ S} = N - S.card := by
    have := Fintype.card_subtype_compl (fun x : Fin N => x ∈ S)
    rw [Fintype.card_fin, hS] at this
    exact this
  have hUc : Fintype.card {x : Fin N // x ∉ U} = N - U.card := by
    have := Fintype.card_subtype_compl (fun x : Fin N => x ∈ U)
    rw [Fintype.card_fin, hU] at this
    exact this
  have he1 : Fintype.card ({x : Fin N // x ∈ S} ≃ {x : Fin N // x ∈ U}) = S.card.factorial := by
    have eS : {x : Fin N // x ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq hS
    have eU : {x : Fin N // x ∈ U} ≃ Fin S.card := Fintype.equivFinOfCardEq (hU.trans hSU.symm)
    rw [Fintype.card_congr (Equiv.equivCongr eS eU), Fintype.card_perm, Fintype.card_fin]
  have he2 : Fintype.card ({x : Fin N // x ∉ S} ≃ {x : Fin N // x ∉ U}) =
      (N - S.card).factorial := by
    have eSc : {x : Fin N // x ∉ S} ≃ Fin (N - S.card) := Fintype.equivFinOfCardEq hSc
    have eUc : {x : Fin N // x ∉ U} ≃ Fin (N - S.card) :=
      Fintype.equivFinOfCardEq (by rw [hUc, hSU])
    rw [Fintype.card_congr (Equiv.equivCongr eSc eUc), Fintype.card_perm, Fintype.card_fin]
  rw [he1, he2]

lemma card_perm_preimage_eq (n : ℕ) (L U : Finset (Fin n)) (hLU : L.card = U.card) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => L.image p.symm = U)).card =
      L.card.factorial * (n - L.card).factorial := by
  classical
  have hb :
      (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => L.image p.symm = U)).card =
      (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => L.image p = U)).card := by
    refine Finset.card_bij (fun p _ => p.symm) ?_ ?_ ?_
    · intro p hp
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hp
    · intro p hp q hq heq
      simpa using congrArg Equiv.symm heq
    · intro p hp
      refine ⟨p.symm, ?_, by simp⟩
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_symm] using hp
  rw [hb, card_perm_image_eq n L U hLU]

lemma card_low_low_fiber (n : ℕ) (L S : Finset (Fin n)) (hSL : S ⊆ L) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
      (L.image p.symm) ∩ L = S)).card =
      L.card.factorial * (n - L.card).factorial *
        (n - L.card).choose (L.card - S.card) := by
  classical
  let B := (Finset.univ : Finset (Fin n)) \ L
  let Q := B.powersetCard (L.card - S.card)
  let D := Q.image (fun T => S ∪ T)
  let A := Finset.univ.filter (fun p : Equiv.Perm (Fin n) => (L.image p.symm) ∩ L = S)
  have memB (x : Fin n) : x ∈ B ↔ x ∉ L := by simp [B]
  have memD (U : Finset (Fin n)) : U ∈ D ↔ U.card = L.card ∧ U ∩ L = S := by
    constructor
    · intro h
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hTB, hTc⟩ := Finset.mem_powersetCard.mp hT
      have dj : Disjoint S T := Finset.disjoint_left.mpr
        (fun {_} hx ht => (memB _).mp (hTB ht) (hSL hx))
      refine ⟨?_,?_⟩
      · rw [Finset.card_union_of_disjoint dj, hTc]
        have := Finset.card_le_card hSL
        omega
      · ext x
        have hTn (ht : x ∈ T) := (memB x).mp (hTB ht)
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hl⟩
          · exact hx
          · exact (hTn hx hl).elim
        · intro hx
          exact ⟨Or.inl hx, hSL hx⟩
    · rintro ⟨hcard,hinter⟩
      refine Finset.mem_image.mpr ⟨U \ L, Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
      · intro x hx
        exact (memB x).mpr (Finset.mem_sdiff.mp hx).2
      · rw [Finset.card_sdiff, Finset.inter_comm, hinter, hcard]
      · rw [← hinter]
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
  have hDcard : D.card = (n - L.card).choose (L.card - S.card) := by
    have hinj : Set.InjOn (fun T => S ∪ T) (Q : Set (Finset (Fin n))) := by
      intro T hT U hU heq
      have hbT := (Finset.mem_powersetCard.mp (show T ∈ Q from hT)).1
      have hbU := (Finset.mem_powersetCard.mp (show U ∈ Q from hU)).1
      ext x
      have h := Finset.ext_iff.mp heq x
      simp only [Finset.mem_union] at h
      constructor
      · intro hx
        exact ((h.mp (Or.inr hx)).resolve_left (fun hs => (memB x).mp (hbT hx) (hSL hs)))
      · intro hx
        exact ((h.mpr (Or.inr hx)).resolve_left (fun hs => (memB x).mp (hbU hx) (hSL hs)))
    have hbcard : B.card = n - L.card := by
      dsimp only [B]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    dsimp only [D]
    rw [Finset.card_image_iff.mpr hinj]
    dsimp only [Q]
    rw [Finset.card_powersetCard, hbcard]
  have maps : (A : Set (Equiv.Perm (Fin n))).MapsTo (fun p => L.image p.symm) D := by
    intro p hp
    change L.image p.symm ∈ D
    exact (memD _).mpr ⟨Finset.card_image_of_injective _ p.symm.injective,
      (Finset.mem_filter.mp (show p ∈ A from hp)).2⟩
  have hterm (U : Finset (Fin n)) (hU : U ∈ D) :
      (A.filter (fun p => L.image p.symm = U)).card = L.card.factorial * (n - L.card).factorial := by
    have hfilter : A.filter (fun p => L.image p.symm = U) =
        Finset.univ.filter (fun p : Equiv.Perm (Fin n) => L.image p.symm = U) := by
      ext p
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_,h⟩
        rw [h]
        exact (memD U).mp hU |>.2
    rw [hfilter, card_perm_preimage_eq n L U ((memD U).mp hU).1.symm]
  change A.card = _
  rw [Finset.card_eq_sum_card_fiberwise maps]
  calc
    _ = ∑ U ∈ D, L.card.factorial * (n - L.card).factorial := Finset.sum_congr rfl hterm
    _ = _ := by simp [hDcard, Nat.mul_comm]

end PEqualNP.Outside.L_pcx_546

namespace PEqualNP.Outside.L_pcx_546

private lemma central_intersections {q : ℕ} {F H : Finset (Finset (Fin q))}
    (hcl : ∀ S ∈ F, ∀ T ∈ F, S ∩ T ∈ F ∧ S ∪ T ∈ F)
    (hn : H.Nonempty) (hsub : H ⊆ F) :
    ∃ U ∈ F, ∀ i, i ∈ U ↔ ∀ V ∈ H, i ∈ V := by
  classical
  induction H using Finset.induction_on with
  | empty => simp at hn
  | @insert a H ha ih =>
    have haf := hsub (Finset.mem_insert_self a H)
    by_cases he : H.Nonempty
    · obtain ⟨B, hbf, hrep⟩ := ih he (fun x hx => hsub (Finset.mem_insert_of_mem hx))
      refine ⟨a ∩ B, (hcl a haf B hbf).1, ?_⟩
      intro i
      simp only [Finset.mem_inter, hrep, Finset.forall_mem_insert]
    · have h := Finset.not_nonempty_iff_eq_empty.mp he
      subst H
      exact ⟨a, haf, by simp⟩

private lemma central_forbidden_pair {q : ℕ} (hq : 2 ≤ q) (F : Finset (Finset (Fin q)))
    (hcl : ∀ S ∈ F, ∀ T ∈ F, S ∩ T ∈ F ∧ S ∪ T ∈ F)
    (hproper : F ≠ Finset.univ) :
    ∃ x y : Fin q, x ≠ y ∧ ∀ S ∈ F, x ∈ S → y ∈ S := by
  classical
  by_contra h
  have separates (x y : Fin q) (hxy : x ≠ y) : ∃ S ∈ F, x ∈ S ∧ y ∉ S := by
    by_contra hs
    apply h
    refine ⟨x, y, hxy, fun S hSF hx => ?_⟩
    by_contra hy
    exact hs ⟨S, hSF, hx, hy⟩
  let a : Fin q := ⟨0, by omega⟩
  let b : Fin q := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro he
    have he' := congrArg Fin.val he
    change (0 : ℕ) = 1 at he'
    omega
  have hasMember (x : Fin q) : ∃ S ∈ F, x ∈ S := by
    by_cases hxa : x = a
    · obtain ⟨S, hSF, hxS, _⟩ := separates x b (by simpa [hxa] using hab)
      exact ⟨S, hSF, hxS⟩
    · obtain ⟨S, hSF, hxS, _⟩ := separates x a hxa
      exact ⟨S, hSF, hxS⟩
  have singletonMem (x : Fin q) : {x} ∈ F := by
    let H := F.filter (fun S => x ∈ S)
    obtain ⟨S, hSF, hxS⟩ := hasMember x
    have nh : H.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨hSF, hxS⟩⟩
    obtain ⟨U, hUF, hU⟩ := central_intersections hcl nh (fun _ hv => (Finset.mem_filter.mp hv).1)
    have heq : U = {x} := by
      ext z
      simp only [Finset.mem_singleton]
      constructor
      · intro hz
        by_contra hzx
        obtain ⟨V, hVF, hxV, hzV⟩ := separates x z (Ne.symm hzx)
        exact hzV ((hU z).mp hz V (Finset.mem_filter.mpr ⟨hVF, hxV⟩))
      · intro hz
        subst z
        exact (hU x).mpr (fun V hV => (Finset.mem_filter.mp hV).2)
    exact heq ▸ hUF
  have emptyMem : (∅ : Finset (Fin q)) ∈ F := by
    have he : ({a} : Finset (Fin q)) ∩ {b} = ∅ := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, he⟩
      exact hab he
    rw [← he]
    exact (hcl {a} (singletonMem a) {b} (singletonMem b)).1
  apply hproper
  apply Finset.ext
  intro S
  simp only [Finset.mem_univ, iff_true]
  induction S using Finset.induction_on with
  | empty => exact emptyMem
  | @insert x S hx ih =>
    simpa only [Finset.singleton_union] using (hcl {x} (singletonMem x) S ih).2

private lemma central_forbidden_card {q j : ℕ} (hj : 0 < j) {x y : Fin q} (hxy : x ≠ y) :
    (((Finset.univ : Finset (Fin q)).powersetCard j).filter
        (fun S => x ∈ S ∧ y ∉ S)).card = (q - 2).choose (j - 1) := by
  classical
  let H := (((Finset.univ : Finset (Fin q)).erase x).erase y)
  have hHy : y ∈ (Finset.univ : Finset (Fin q)).erase x :=
    Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ _⟩
  have hH : H.card = q - 2 := by
    simp only [H, Finset.card_erase_of_mem hHy, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hmem (z : Fin q) : z ∈ H ↔ z ≠ y ∧ z ≠ x := by simp [H]
  have hbij : (((Finset.univ : Finset (Fin q)).powersetCard j).filter
      (fun S => x ∈ S ∧ y ∉ S)).card = (H.powersetCard (j - 1)).card := by
    apply Finset.card_bij (fun S _ => S.erase x)
    · intro S hS
      obtain ⟨hS, hx, hy⟩ := Finset.mem_filter.mp hS
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro z hz
        obtain ⟨hzx, hzS⟩ := Finset.mem_erase.mp hz
        exact (hmem z).mpr ⟨fun e => hy (e ▸ hzS), hzx⟩
      · rw [Finset.card_erase_of_mem hx, (Finset.mem_powersetCard.mp hS).2]
    · intro S hS T hT ht
      have hxS := (Finset.mem_filter.mp hS).2.1
      have hxT := (Finset.mem_filter.mp hT).2.1
      calc
        S = insert x (S.erase x) := (Finset.insert_erase hxS).symm
        _ = insert x (T.erase x) := congrArg (insert x) ht
        _ = T := Finset.insert_erase hxT
    · intro T hT
      obtain ⟨hTH, hTcard⟩ := Finset.mem_powersetCard.mp hT
      have hxT : x ∉ T := fun hx => ((hmem x).mp (hTH hx)).2 rfl
      have hyT : y ∉ T := fun hy => ((hmem y).mp (hTH hy)).1 rfl
      refine ⟨insert x T, ?_, Finset.erase_insert hxT⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_insert_self _ _, ?_⟩
      · rw [Finset.card_insert_of_notMem hxT, hTcard]
        omega
      · simpa [Ne.symm hxy] using hyT
  rw [hbij, Finset.card_powersetCard, hH]

private lemma central_choose_bound {q j : ℕ} (hq : 2 ≤ q)
    (hj : j = q / 2 ∨ j = (q + 1) / 2) : q.choose j ≤ 4 * (q - 2).choose (j - 1) := by
  let m := q - 2
  let k := j - 1
  have hqm : q = m + 2 := by dsimp [m]; omega
  have hjk : j = k + 1 := by
    dsimp [k]
    rcases hj with hj | hj <;> omega
  have maximum (i : ℕ) : m.choose i ≤ m.choose k := by
    have hc := Nat.choose_le_middle i m
    rcases hj with hj | hj
    · have hk : k = m / 2 := by omega
      simpa [hk] using hc
    · have hkm : k ≤ m := by omega
      have hk : m - k = m / 2 := by omega
      rw [← Nat.choose_symm hkm, hk]
      exact hc
  have hleft : (m + 1).choose k ≤ 2 * m.choose k := by
    by_cases hk : k = 0
    · simp [hk]
    · have hk' : k = (k - 1) + 1 := by omega
      calc
        (m + 1).choose k = (m + 1).choose ((k - 1) + 1) :=
          congrArg (fun r => Nat.choose (m + 1) r) hk'
        _ = m.choose (k - 1) + m.choose k := by
          rw [Nat.choose_succ_succ', ← hk']
        _ ≤ 2 * m.choose k := by have := maximum (k - 1); omega
  have hright : (m + 1).choose (k + 1) ≤ 2 * m.choose k := by
    rw [Nat.choose_succ_succ']
    have := maximum (k + 1)
    omega
  change q.choose j ≤ 4 * m.choose k
  rw [hqm, hjk, show m + 2 = (m + 1) + 1 by omega, Nat.choose_succ_succ']
  omega

lemma central_proper_bound {q j : ℕ} (hq : 2 ≤ q)
    (hj : j = q / 2 ∨ j = (q + 1) / 2) (F : Finset (Finset (Fin q)))
    (hcl : ∀ S ∈ F, ∀ T ∈ F, S ∩ T ∈ F ∧ S ∪ T ∈ F)
    (hproper : F ≠ Finset.univ) :
    4 * (F.filter fun S => S.card = j).card ≤ 3 * q.choose j := by
  classical
  obtain ⟨x, y, hxy, hforce⟩ := central_forbidden_pair hq F hcl hproper
  let A := (Finset.univ : Finset (Fin q)).powersetCard j
  let bad := fun S : Finset (Fin q) => x ∈ S ∧ y ∉ S
  have hsize : A.card = q.choose j := by simp [A, Finset.card_powersetCard]
  have hsub : (F.filter fun S => S.card = j) ⊆ A.filter (fun S => ¬ bad S) := by
    intro S hS
    obtain ⟨hSF, hcard⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
      fun hbad => hbad.2 (hforce S hSF hbad.1)⟩
  have hpos : 0 < j := by rcases hj with hj | hj <;> omega
  have hc := central_forbidden_card hpos hxy
  change (A.filter bad).card = _ at hc
  have hpart := Finset.card_filter_add_card_filter_not (s := A) bad
  have hb := central_choose_bound hq hj
  have hf := Finset.card_le_card hsub
  omega

end PEqualNP.Outside.L_pcx_546

namespace PEqualNP.Outside.L_pcx_546

lemma incidence_double_count {X I : Type*} [Fintype X] [Fintype I]
    [DecidableEq X] [DecidableEq I] (T : Finset X) (F : I → Finset X) :
    (∑ x ∈ T, (Finset.univ.filter (fun i => x ∈ F i)).card) =
      ∑ i, (T.filter (fun x => x ∈ F i)).card := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]

lemma central_charge {X I : Type*} [Fintype X] [Fintype I]
    [DecidableEq X] [DecidableEq I]
    (T : Finset X) (F : I → Finset X) (Full : Finset I)
    (b W C : ℕ) (hC : 0 < C) (hT : T.card = W*C)
    (hcover : ∀ x ∈ T, b ≤ (Finset.univ.filter (fun i => x ∈ F i)).card)
    (hgap : ∀ i, 4 * (T.filter (fun x => x ∈ F i)).card ≤
       3*C + if i ∈ Full then C else 0) :
    4*b*W ≤ 3*Fintype.card I + Full.card := by
  classical
  have hlow : b*T.card ≤ ∑ x ∈ T, (Finset.univ.filter (fun i => x ∈ F i)).card := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum hcover)
  have hsum : ∑ i, 4 * (T.filter (fun x => x ∈ F i)).card ≤
      ∑ i, (3*C + if i ∈ Full then C else 0) :=
    Finset.sum_le_sum (fun i _ => hgap i)
  have hu : 4 * (∑ i, (T.filter (fun x => x ∈ F i)).card) ≤
      (3*Fintype.card I + Full.card)*C := by
    simpa [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite,
      Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hsum
  rw [incidence_double_count T F, hT] at hlow
  nlinarith

lemma layer_average {X I : Type*} [Fintype X] [Fintype I]
    [DecidableEq X] [DecidableEq I]
    (T : Finset X) (F : I → Finset X) (Full : Finset I)
    (K Q : ℕ) (hT : T.card = K*Q) (hK : 0 < K) (hQ : 0 < Q)
    (hfull : ∀ i ∈ Full, Q ≤ (T.filter (fun x => x ∈ F i)).card) :
    ∃ x ∈ T, K * (Finset.univ.filter (fun i => x ∈ F i)).card ≥ Full.card := by
  classical
  have hs : Full.card * Q ≤ ∑ i, (T.filter (fun x => x ∈ F i)).card := by
    calc
      Full.card * Q = ∑ _i ∈ Full, Q := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ Full, (T.filter (fun x => x ∈ F i)).card :=
        Finset.sum_le_sum hfull
      _ ≤ ∑ i, (T.filter (fun x => x ∈ F i)).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
  rw [← incidence_double_count T F] at hs
  by_contra hn
  push Not at hn
  have hstrict : ∀ x ∈ T, K * (Finset.univ.filter (fun i => x ∈ F i)).card < Full.card := by
    intro x hx
    exact hn x hx
  have hQpos : 0 < T.card := by
    rw [hT]
    exact Nat.mul_pos hK hQ
  have hsum : K * (∑ x ∈ T, (Finset.univ.filter (fun i => x ∈ F i)).card) <
      T.card * Full.card := by
    simpa [Finset.mul_sum, Nat.mul_comm] using
      (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hQpos) hstrict)
  rw [hT] at hsum
  nlinarith

end PEqualNP.Outside.L_pcx_546

namespace PEqualNP.Outside.L_pcx_546.Uniform

lemma fiber_card_mul_multiplicity {X I : Type*} [Fintype X] [Fintype I]
    [DecidableEq X] [DecidableEq I] (T : Finset X) (F : I → Finset X)
    (x : X) (hx : x ∈ T)
    (hone : ∀ i, (T.filter (fun y => y ∈ F i)).card = 1)
    (huniform : ∀ y ∈ T,
      (Finset.univ.filter (fun i => y ∈ F i)).card =
      (Finset.univ.filter (fun i => x ∈ F i)).card) :
    T.card * (Finset.univ.filter (fun i => x ∈ F i)).card = Fintype.card I := by
  classical
  let m : X → ℕ := fun y => (Finset.univ.filter (fun i => y ∈ F i)).card
  have hcount : (∑ y ∈ T, m y) = ∑ i, (T.filter (fun y => y ∈ F i)).card := by
    dsimp [m]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hleft : (∑ y ∈ T, m y) = T.card * m x := by
    calc
      (∑ y ∈ T, m y) = ∑ _y ∈ T, m x := by
        apply Finset.sum_congr rfl
        intro y hy
        exact huniform y hy
      _ = T.card * m x := by simp
  have hright : (∑ i, (T.filter (fun y => y ∈ F i)).card) = Fintype.card I := by
    simp [hone]
  rw [hleft, hright] at hcount
  exact hcount

lemma factorial_normalization (h A : ℕ) :
    let b := (h/2).factorial * (h-h/2).factorial
    0 < b ∧ b * (A * h.choose (h/2)) = A * h.factorial := by
  dsimp
  constructor
  · exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  · have hc := Nat.choose_mul_factorial_mul_factorial (show h/2 ≤ h by omega)
    calc
      ((h/2).factorial * (h-h/2).factorial) * (A * h.choose (h/2)) =
          A * (h.choose (h/2) * (h/2).factorial * (h-h/2).factorial) := by ring
      _ = A * h.factorial := by rw [hc]

end PEqualNP.Outside.L_pcx_546.Uniform

namespace PEqualNP.Outside.L_pcx_546

open Classical
noncomputable section

lemma lowRows_eq_cast_image {n q : ℕ} (hq : q ≤ n) :
    lowRows n q = (Finset.univ : Finset (Fin q)).image (Fin.castLE hq) := by
  ext i
  simp only [lowRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hi
    exact ⟨⟨i.val, hi⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact j.isLt

lemma lowRows_card {n q : ℕ} (hq : q ≤ n) : (lowRows n q).card = q := by
  rw [lowRows_eq_cast_image hq, Finset.card_image_of_injective _ (Fin.castLE_injective hq)]
  simp

lemma cast_mask_subset {n q : ℕ} (hq : q ≤ n) (S : Finset (Fin q)) :
    S.image (Fin.castLE hq) ⊆ lowRows n q := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  simp [lowRows, j.isLt]

lemma smallTop_graph_iff {n q : ℕ} (hq : q ≤ n) (S : Finset (Fin q))
    (s : Equiv.Perm (Fin n)) :
    smallTop hq (graph s) = S ↔
      (lowRows n q).image s.symm ∩ lowRows n q = S.image (Fin.castLE hq) := by
  constructor
  · intro hs
    rw [← readTop_graph, ← readTop_cast hq, hs]
  · intro hs
    apply Finset.image_injective (Fin.castLE_injective hq)
    rw [readTop_cast hq, readTop_graph]
    exact hs

lemma legal_mask_fiber_card {n q : ℕ} (hq : q ≤ n) (S : Finset (Fin q)) :
    (Finset.univ.filter (fun X : Finset (Fin n × Fin n) =>
      legal X ∧ smallTop hq X = S)).card =
      q.factorial * (n-q).factorial * (n-q).choose (q-S.card) := by
  let P := Finset.univ.filter (fun s : Equiv.Perm (Fin n) =>
    (lowRows n q).image s.symm ∩ lowRows n q = S.image (Fin.castLE hq))
  let G := Finset.univ.filter (fun X : Finset (Fin n × Fin n) =>
    legal X ∧ smallTop hq X = S)
  have hcard : P.card = G.card := by
    refine Finset.card_bij (fun s _ => graph s) ?_ ?_ ?_
    · intro s hs
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨legal_graph s, (smallTop_graph_iff hq S s).mpr hs⟩
    · intro s hs t ht heq
      exact graph_injective heq
    · intro X hX
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hX
      obtain ⟨s, hs⟩ := legal_eq_graph.mp hX.1
      refine ⟨s, ?_, hs⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      apply (smallTop_graph_iff hq S s).mp
      rw [hs]
      exact hX.2
  have hfiber := card_low_low_fiber n (lowRows n q)
    (S.image (Fin.castLE hq)) (cast_mask_subset hq S)
  rw [lowRows_card hq, Finset.card_image_of_injective _ (Fin.castLE_injective hq)] at hfiber
  change P.card = _ at hfiber
  change G.card = _
  rw [← hcard]
  exact hfiber

def legalLayer {n q : ℕ} (hqn : q ≤ n) (j : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  Finset.univ.filter (fun X => legal X ∧ (smallTop hqn X).card = j)

lemma legal_layer_card {n q : ℕ} (hqn : q ≤ n) (j : ℕ) (hj : j ≤ q) :
    (legalLayer hqn j).card =
      q.factorial * (n-q).factorial * (n-q).choose (q-j) * q.choose j := by
  let Masks := (Finset.univ : Finset (Fin q)).powersetCard j
  have maps : ((legalLayer hqn j : Finset (Finset (Fin n × Fin n))) :
      Set (Finset (Fin n × Fin n))).MapsTo (smallTop hqn) Masks := by
    intro X hX
    change X ∈ legalLayer hqn j at hX
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hX).2.2⟩
  have hfiber (S : Finset (Fin q)) (hS : S ∈ Masks) :
      ((legalLayer hqn j).filter (fun X => smallTop hqn X = S)).card =
      q.factorial * (n-q).factorial * (n-q).choose (q-j) := by
    have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
    have hset : (legalLayer hqn j).filter (fun X => smallTop hqn X = S) =
        Finset.univ.filter (fun X : Finset (Fin n × Fin n) =>
          legal X ∧ smallTop hqn X = S) := by
      ext X
      simp only [legalLayer, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hleg, _⟩, hmask⟩
        exact ⟨hleg, hmask⟩
      · rintro ⟨hleg, hmask⟩
        exact ⟨⟨hleg, by rw [hmask, hScard]⟩, hmask⟩
    rw [hset, legal_mask_fiber_card hqn S, hScard]
  rw [Finset.card_eq_sum_card_fiberwise maps]
  calc
    _ = ∑ _S ∈ Masks, q.factorial * (n-q).factorial * (n-q).choose (q-j) :=
      Finset.sum_congr rfl hfiber
    _ = q.factorial * (n-q).factorial * (n-q).choose (q-j) * q.choose j := by
      simp [Masks, Finset.card_powersetCard, Nat.mul_comm]

end
end PEqualNP.Outside.L_pcx_546

namespace PEqualNP.Outside.L_pcx_546

open Classical

noncomputable section

private def cubeMate {n q : ℕ} (h : 2 * q ≤ n) (i : Fin n) : Fin n :=
  if hi : i.val < q then ⟨i.val + q, by omega⟩
  else if hm : i.val < 2 * q then ⟨i.val - q, by have := i.isLt; omega⟩
  else i

private lemma cubeMate_top {n q : ℕ} (h : 2 * q ≤ n) (i : Fin n) (hi : i.val < q) :
    (cubeMate h i).val = i.val + q := by simp [cubeMate, hi]

private lemma cubeMate_middle {n q : ℕ} (h : 2 * q ≤ n) (i : Fin n)
    (hi : ¬ i.val < q) (hm : i.val < 2 * q) :
    (cubeMate h i).val = i.val - q := by simp [cubeMate, hi, hm]

private lemma cubeMate_bottom {n q : ℕ} (h : 2 * q ≤ n) (i : Fin n)
    (hi : ¬ i.val < q) (hm : ¬ i.val < 2 * q) :
    cubeMate h i = i := by simp [cubeMate, hi, hm]

private lemma cubeMate_involutive {n q : ℕ} (h : 2 * q ≤ n) :
    Function.Involutive (cubeMate h) := by
  intro i
  by_cases hi : i.val < q
  · have hlow : ¬ (cubeMate h i).val < q := by rw [cubeMate_top h i hi]; omega
    have hmid : (cubeMate h i).val < 2 * q := by rw [cubeMate_top h i hi]; omega
    apply Fin.ext
    rw [cubeMate_middle h _ hlow hmid, cubeMate_top h i hi]
    omega
  · by_cases hm : i.val < 2 * q
    · have hlow : (cubeMate h i).val < q := by rw [cubeMate_middle h i hi hm]; omega
      apply Fin.ext
      rw [cubeMate_top h _ hlow, cubeMate_middle h i hi hm]
      omega
    · simp only [cubeMate_bottom h i hi hm]

private def cubeKey {n q : ℕ} (h : 2 * q ≤ n) (i : Fin n) : Fin n :=
  if i.val < q then i else cubeMate h i

private lemma cubeKey_mate {n q : ℕ} (h : 2 * q ≤ n) (i : Fin n) :
    cubeKey h (cubeMate h i) = cubeKey h i := by
  by_cases hi : i.val < q
  · have hlow : ¬ (cubeMate h i).val < q := by rw [cubeMate_top h i hi]; omega
    simp only [cubeKey, hi, hlow, if_true, if_false, cubeMate_involutive h i]
  · by_cases hm : i.val < 2 * q
    · have hlow : (cubeMate h i).val < q := by rw [cubeMate_middle h i hi hm]; omega
      simp only [cubeKey, hi, hlow, if_true, if_false]
    · rw [cubeMate_bottom h i hi hm]

private lemma cubeMate_sign {n q : ℕ} (h : 2 * q ≤ n) (i : Fin n) :
    cubeMate h i = i ∨ ¬ (i.val < q ↔ (cubeMate h i).val < q) := by
  by_cases hi : i.val < q
  · right
    have hlow : ¬ (cubeMate h i).val < q := by rw [cubeMate_top h i hi]; omega
    simp [hi, hlow]
  · by_cases hm : i.val < 2 * q
    · right
      have hlow : (cubeMate h i).val < q := by rw [cubeMate_middle h i hi hm]; omega
      simp [hi, hlow]
    · exact Or.inl (cubeMate_bottom h i hi hm)

private def cubeStep {n q : ℕ} (h : 2 * q ≤ n) (S : Finset (Fin n)) (i : Fin n) : Fin n :=
  if cubeKey h i ∈ S then i else cubeMate h i

private lemma cubeStep_involutive {n q : ℕ} (h : 2 * q ≤ n) (S : Finset (Fin n)) :
    Function.Involutive (cubeStep h S) := by
  intro i
  by_cases hs : cubeKey h i ∈ S
  · simp [cubeStep, hs]
  · simp [cubeStep, hs, cubeKey_mate h i, cubeMate_involutive h i]

def cubePerm {n q : ℕ} (h : 2 * q ≤ n) (S : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  (cubeStep_involutive h S).toPerm (cubeStep h S)

def cubeGraph {n q : ℕ} (h : 2 * q ≤ n) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  graph (cubePerm h S)

private lemma mem_cubeGraph {n q : ℕ} (h : 2 * q ≤ n) (S : Finset (Fin n)) (i j : Fin n) :
    (i,j) ∈ cubeGraph h S ↔ cubeStep h S i = j := mem_graph (cubePerm h S) i j

lemma cubeGraph_legal {n q : ℕ} (h : 2 * q ≤ n) (S : Finset (Fin n)) :
    legal (cubeGraph h S) := legal_graph (cubePerm h S)

private lemma cubeGraph_pos {n q : ℕ} (h : 2 * q ≤ n) (S : Finset (Fin n)) {i j : Fin n}
    (hp : (i,j) ∈ pos (fun k : Fin n => k.val < q)) :
    (i,j) ∈ cubeGraph h S ↔ i = j ∧ (cubeKey h i ∈ S ∨ cubeMate h i = i) := by
  rw [mem_cubeGraph]
  by_cases hs : cubeKey h i ∈ S
  · simp [cubeStep, hs]
  · simp only [cubeStep, hs, if_false, false_or]
    constructor
    · intro hm
      have heq : cubeMate h i = i := by
        rcases cubeMate_sign h i with hfix | hsign
        · exact hfix
        · apply False.elim
          apply hsign
          rw [hm]
          exact (mem_pos _ _ _).mp hp
      exact ⟨heq.symm.trans hm, heq⟩
    · exact fun ⟨hij, hm⟩ => hm.trans hij

private lemma cubeGraph_neg {n q : ℕ} (h : 2 * q ≤ n) (S : Finset (Fin n)) {i j : Fin n}
    (hp : (i,j) ∉ pos (fun k : Fin n => k.val < q)) :
    (i,j) ∈ cubeGraph h S ↔ cubeMate h i = j ∧ cubeKey h i ∉ S := by
  rw [mem_cubeGraph]
  have hd : i ≠ j := by
    rintro rfl
    exact hp ((mem_pos _ _ _).mpr Iff.rfl)
  by_cases hs : cubeKey h i ∈ S <;> simp [cubeStep, hs, hd]

lemma cubeGraph_mix {n q : ℕ} (h : 2 * q ≤ n) (S T : Finset (Fin n)) :
    mix (pos (fun i : Fin n => i.val < q)) (cubeGraph h S) (cubeGraph h T) =
      cubeGraph h (S ∪ T) := by
  ext ⟨i,j⟩
  by_cases hp : (i,j) ∈ pos (fun k : Fin n => k.val < q)
  · simp [mix, hp, cubeGraph_pos h _ hp] <;> tauto
  · simp [mix, hp, cubeGraph_neg h _ hp] <;> tauto

lemma cubeGraph_mix' {n q : ℕ} (h : 2 * q ≤ n) (S T : Finset (Fin n)) :
    mix' (pos (fun i : Fin n => i.val < q)) (cubeGraph h S) (cubeGraph h T) =
      cubeGraph h (S ∩ T) := by
  ext ⟨i,j⟩
  by_cases hp : (i,j) ∈ pos (fun k : Fin n => k.val < q)
  · simp [mix', hp, cubeGraph_pos h _ hp] <;> tauto
  · simp [mix', hp, cubeGraph_neg h _ hp] <;> tauto

def cubeFamily {n q : ℕ} (h : 2 * q ≤ n) : Finset (Finset (Fin n × Fin n)) :=
  (lowRows n q).powerset.image (cubeGraph h)

lemma cubeGraph_readTop {n q : ℕ} (h : 2 * q ≤ n) {S : Finset (Fin n)}
    (hS : S ⊆ lowRows n q) :
    readTop (fun i : Fin n => i.val < q) (cubeGraph h S) = S := by
  ext i
  rw [readTop_spec _ (cubePerm h S) (mem_cubeGraph h S)]
  change (i.val < q ∧ (cubeStep h S i).val < q) ↔ i ∈ S
  by_cases hi : i.val < q
  · have hkey : cubeKey h i = i := by simp [cubeKey, hi]
    have hlow : ¬ (cubeMate h i).val < q := by rw [cubeMate_top h i hi]; omega
    by_cases hs : i ∈ S <;> simp [cubeStep, hkey, hi, hs, hlow]
  · have hs : i ∉ S := fun hs => hi ((Finset.mem_filter.mp (hS hs)).2)
    simp [hi, hs]

lemma cubeFamily_legal {n q : ℕ} (h : 2 * q ≤ n) {X : Finset (Fin n × Fin n)}
    (hX : X ∈ cubeFamily h) : legal X := by
  obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hX
  exact cubeGraph_legal h S

lemma cubeFamily_closed {n q : ℕ} (h : 2 * q ≤ n) {X Y : Finset (Fin n × Fin n)}
    (hX : X ∈ cubeFamily h) (hY : Y ∈ cubeFamily h) :
    mix (pos (fun i : Fin n => i.val < q)) X Y ∈ cubeFamily h ∧
      mix' (pos (fun i : Fin n => i.val < q)) X Y ∈ cubeFamily h := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hY
  have hs := Finset.mem_powerset.mp hS
  have ht := Finset.mem_powerset.mp hT
  rw [cubeGraph_mix, cubeGraph_mix']
  exact ⟨Finset.mem_image.mpr ⟨S ∪ T, Finset.mem_powerset.mpr (Finset.union_subset hs ht), rfl⟩,
    Finset.mem_image.mpr ⟨S ∩ T, Finset.mem_powerset.mpr (Finset.inter_subset_left.trans hs), rfl⟩⟩

lemma cubeFamily_existsUnique {n q : ℕ} (h : 2 * q ≤ n) {S : Finset (Fin n)}
    (hS : S ⊆ lowRows n q) :
    ∃! X, X ∈ cubeFamily h ∧ readTop (fun i : Fin n => i.val < q) X = S := by
  refine ⟨cubeGraph h S, ⟨Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hS, rfl⟩,
    cubeGraph_readTop h hS⟩, ?_⟩
  intro X hX
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hX.1
  have ht : T = S := (cubeGraph_readTop h (Finset.mem_powerset.mp hT)).symm.trans hX.2
  rw [ht]

lemma cubeFamily_mask_card {n q : ℕ} (h : 2 * q ≤ n) {S : Finset (Fin n)}
    (hS : S ⊆ lowRows n q) :
    ((cubeFamily h).filter (fun X => readTop (fun i : Fin n => i.val < q) X = S)).card = 1 := by
  obtain ⟨X, hX, huniq⟩ := cubeFamily_existsUnique h hS
  have hEq : (cubeFamily h).filter (fun Y => readTop (fun i : Fin n => i.val < q) Y = S) = {X} := by
    ext Y
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hY => huniq Y hY, fun hY => hY.symm ▸ hX⟩
  rw [hEq, Finset.card_singleton]

lemma cube_lowRows_card {n q : ℕ} (h : q ≤ n) : (lowRows n q).card = q := by
  have heq : lowRows n q = (Finset.univ : Finset (Fin q)).map (Fin.castLEEmb h) := by
    ext i
    constructor
    · intro hi
      have hi' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_map.mpr ⟨⟨i.val, hi'⟩, Finset.mem_univ _, rfl⟩
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma cubeFamily_card {n q : ℕ} (h : 2 * q ≤ n) : (cubeFamily h).card = 2 ^ q := by
  have hinj : Set.InjOn (cubeGraph h) ((lowRows n q).powerset : Set (Finset (Fin n))) := by
    intro S hS T hT hEq
    have hs := cubeGraph_readTop h (Finset.mem_powerset.mp hS)
    have ht := cubeGraph_readTop h (Finset.mem_powerset.mp hT)
    rw [hEq, ht] at hs
    exact hs.symm
  rw [cubeFamily, Finset.card_image_iff.mpr hinj, Finset.card_powerset,
    cube_lowRows_card (show q ≤ n by omega)]

lemma cubeFamily_layer_card {n q : ℕ} (h : 2 * q ≤ n) (j : ℕ) :
    ((cubeFamily h).filter (fun X => (readTop (fun i : Fin n => i.val < q) X).card = j)).card =
      q.choose j := by
  let masks := (lowRows n q).powersetCard j
  have hinj : Set.InjOn (cubeGraph h) (masks : Set (Finset (Fin n))) := by
    intro S hS T hT hEq
    change S ∈ masks at hS
    change T ∈ masks at hT
    rw [← cubeGraph_readTop h (Finset.mem_powersetCard.mp hS).1,
      ← cubeGraph_readTop h (Finset.mem_powersetCard.mp hT).1, hEq]
  have hEq : (cubeFamily h).filter (fun X => (readTop (fun i : Fin n => i.val < q) X).card = j) =
      masks.image (cubeGraph h) := by
    ext X
    constructor
    · intro hX
      obtain ⟨hX, hcard⟩ := Finset.mem_filter.mp hX
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hX
      have hsub := Finset.mem_powerset.mp hS
      rw [cubeGraph_readTop h hsub] at hcard
      exact Finset.mem_image.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, rfl⟩
    · intro hX
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hsub, rfl⟩, ?_⟩
      rwa [cubeGraph_readTop h hsub]
  rw [hEq, Finset.card_image_iff.mpr hinj, Finset.card_powersetCard,
    cube_lowRows_card (show q ≤ n by omega)]

end

end PEqualNP.Outside.L_pcx_546

namespace PEqualNP.Outside.L_pcx_546

section Relabeling

variable {V : Type} {low : V → Prop}

abbrev Relabeling (low : V → Prop) :=
  Equiv.Perm {i : V // ¬ low i} ×
    (Equiv.Perm {i : V // low i} × Equiv.Perm {i : V // ¬ low i})

def relRows [DecidablePred low] (a : Relabeling low) : Equiv.Perm V :=
  Equiv.Perm.subtypeCongr (p := low) (Equiv.refl {i : V // low i}) a.1

def relCols [DecidablePred low] (a : Relabeling low) : Equiv.Perm V :=
  Equiv.Perm.subtypeCongr (p := low) a.2.1 a.2.2

def relApply [DecidablePred low] (a : Relabeling low) (s : Equiv.Perm V) : Equiv.Perm V :=
  ((relRows a).symm.trans s).trans (relCols a)

lemma relRows_fix [DecidablePred low] (a : Relabeling low) {i : V} (hi : low i) :
    relRows a i = i := by
  exact Equiv.Perm.subtypeCongr.left_apply _ _ hi

lemma relRows_symm_fix [DecidablePred low] (a : Relabeling low) {i : V} (hi : low i) :
    (relRows a).symm i = i := by
  apply (relRows a).injective
  rw [Equiv.apply_symm_apply, relRows_fix a hi]

lemma relRows_preserves [DecidablePred low] (a : Relabeling low) (i : V) :
    low (relRows a i) ↔ low i := by
  constructor
  · intro hi
    have h := (relRows a).injective (relRows_fix a hi)
    exact h ▸ hi
  · intro hi
    simpa only [relRows_fix a hi] using hi

lemma relCols_preserves [DecidablePred low] (a : Relabeling low) (i : V) :
    low (relCols a i) ↔ low i := by
  unfold relCols
  by_cases hi : low i
  · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hi]
    exact iff_of_true (a.2.1 ⟨i, hi⟩).2 hi
  · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hi]
    exact iff_of_false (a.2.2 ⟨i, hi⟩).2 hi

lemma relApply_preserves [DecidablePred low] (a : Relabeling low) (s : Equiv.Perm V)
    {i : V} (hi : low i) : low (relApply a s i) ↔ low (s i) := by
  simpa only [relApply, Equiv.trans_apply, relRows_symm_fix a hi] using
    relCols_preserves a (s i)

lemma exists_relabeling [Finite V] [DecidablePred low] (s t : Equiv.Perm V)
    (h : ∀ i, low i → (low (s i) ↔ low (t i))) :
    ∃ a : Relabeling low, relApply a s = t := by
  let U := {i : V // low i ∧ low (s i)}
  let D := {i : V // low i ∧ ¬ low (s i)}
  let fU (i : U) : {j : V // low j} := ⟨s i, i.2.2⟩
  let gU (i : U) : {j : V // low j} := ⟨t i, (h i i.2.1).mp i.2.2⟩
  let fD (i : D) : {j : V // ¬ low j} := ⟨s i, i.2.2⟩
  let gD (i : D) : {j : V // ¬ low j} := ⟨t i, fun ht => i.2.2 ((h i i.2.1).mpr ht)⟩
  obtain ⟨cU, hcU⟩ := Equiv.Perm.exists_extending_pair fU gU
    (fun _ _ e => Subtype.ext (s.injective (congrArg Subtype.val e)))
    (fun _ _ e => Subtype.ext (t.injective (congrArg Subtype.val e)))
  obtain ⟨cD, hcD⟩ := Equiv.Perm.exists_extending_pair fD gD
    (fun _ _ e => Subtype.ext (s.injective (congrArg Subtype.val e)))
    (fun _ _ e => Subtype.ext (t.injective (congrArg Subtype.val e)))
  let c : Equiv.Perm V := cU.subtypeCongr cD
  have hc (i : V) (hi : low i) : c (s i) = t i := by
    by_cases hs : low (s i)
    · change cU.subtypeCongr cD (s i) = t i
      rw [Equiv.Perm.subtypeCongr.left_apply _ _ hs]
      exact congrArg Subtype.val (hcU ⟨i, hi, hs⟩)
    · change cU.subtypeCongr cD (s i) = t i
      rw [Equiv.Perm.subtypeCongr.right_apply _ _ hs]
      exact congrArg Subtype.val (hcD ⟨i, hi, hs⟩)
  let r : Equiv.Perm V := (s.trans c).trans t.symm
  have hr (i : V) (hi : low i) : r i = i := by
    change t.symm (c (s i)) = i
    rw [hc i hi, Equiv.symm_apply_apply]
  have hrD (i : V) : ¬ low i ↔ ¬ low (r i) := by
    constructor
    · intro hi hri
      have he := r.injective (hr (r i) hri)
      exact hi (he ▸ hri)
    · intro hri hi
      exact hri ((hr i hi).symm ▸ hi)
  let rD : Equiv.Perm {i : V // ¬ low i} := r.subtypeEquiv hrD
  let a : Relabeling low := (rD, cU, cD)
  have ha : relRows a = r := by
    apply Equiv.ext
    intro i
    by_cases hi : low i
    · rw [relRows_fix a hi, hr i hi]
    · change (Equiv.refl {j : V // low j}).subtypeCongr rD i = r i
      exact (Equiv.Perm.subtypeCongr.right_apply (p := low) (Equiv.refl _) rD hi).trans rfl
  refine ⟨a, Equiv.ext fun i => ?_⟩
  change c (s ((relRows a).symm i)) = t i
  rw [ha]
  have he : r (r.symm i) = i := r.apply_symm_apply i
  change t.symm (c (s (r.symm i))) = i at he
  exact (t.symm_apply_eq).mp he

def relComp (a b : Relabeling low) : Relabeling low :=
  (a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2)

def relInv (a : Relabeling low) : Relabeling low :=
  (a.1.symm, a.2.1.symm, a.2.2.symm)

lemma relApply_comp [DecidablePred low] (a b : Relabeling low) (s : Equiv.Perm V) :
    relApply (relComp a b) s = relApply b (relApply a s) := by
  have hr : relRows (relComp a b) = (relRows a).trans (relRows b) := by
    simp only [relRows, relComp, Equiv.Perm.subtypeCongr.trans, Equiv.refl_trans]
  have hc : relCols (relComp a b) = (relCols a).trans (relCols b) := by
    simp [relCols, relComp]
  apply Equiv.ext
  intro i
  simp only [relApply, hr, hc, Equiv.symm_trans, Equiv.trans_apply]

def relAfter (b : Relabeling low) : Equiv.Perm (Relabeling low) where
  toFun a := relComp a b
  invFun a := relComp a (relInv b)
  left_inv a := by
    rcases a with ⟨ar, au, ad⟩
    rcases b with ⟨br, bu, bd⟩
    simp [relComp, relInv, Equiv.trans_assoc]
  right_inv a := by
    rcases a with ⟨ar, au, ad⟩
    rcases b with ⟨br, bu, bd⟩
    simp [relComp, relInv, Equiv.trans_assoc]

lemma relApply_edge [DecidablePred low] (a : Relabeling low) (s : Equiv.Perm V)
    (i j : V) : relApply a s (relRows a i) = relCols a j ↔ s i = j := by
  simp only [relApply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]

lemma relApply_injective [DecidablePred low] (a : Relabeling low) :
    Function.Injective (relApply a) := by
  intro s t h
  apply Equiv.ext
  intro i
  apply (relCols a).injective
  have he := congrArg (fun e : Equiv.Perm V => e (relRows a i)) h
  simpa only [relApply, Equiv.trans_apply, Equiv.symm_apply_apply] using he

noncomputable def relHits [Fintype V] [DecidablePred low]
    (C : Finset (Equiv.Perm V)) (s : Equiv.Perm V) : Finset (Relabeling low) := by
  classical
  exact Finset.univ.filter (fun a => ∃ p ∈ C, relApply a p = s)

lemma mem_relHits [Fintype V] [DecidablePred low]
    (C : Finset (Equiv.Perm V)) (s : Equiv.Perm V) (a : Relabeling low) :
    a ∈ relHits (low := low) C s ↔ ∃ p ∈ C, relApply a p = s := by
  classical
  simp only [relHits, Finset.mem_filter, Finset.mem_univ, true_and]

lemma relHits_card_eq [Fintype V] [DecidablePred low]
    (C : Finset (Equiv.Perm V)) (s t : Equiv.Perm V)
    (h : ∀ i, low i → (low (s i) ↔ low (t i))) :
    (relHits (low := low) C s).card = (relHits (low := low) C t).card := by
  classical
  obtain ⟨b, hb⟩ := exists_relabeling s t h
  refine Finset.card_bij (fun a _ => relAfter b a) ?_ ?_ ?_
  · intro a ha
    obtain ⟨p, hp, he⟩ := (mem_relHits C s a).mp ha
    apply (mem_relHits C t (relAfter b a)).mpr
    refine ⟨p, hp, ?_⟩
    change relApply (relComp a b) p = t
    rw [relApply_comp, he, hb]
  · intro a _ a' _ he
    exact (relAfter b).injective he
  · intro a ha
    obtain ⟨p, hp, he⟩ := (mem_relHits C t a).mp ha
    refine ⟨(relAfter b).symm a, ?_, (relAfter b).apply_symm_apply a⟩
    apply (mem_relHits C s ((relAfter b).symm a)).mpr
    refine ⟨p, hp, (relApply_injective b) ?_⟩
    rw [← relApply_comp, hb]
    change relApply (relAfter b ((relAfter b).symm a)) p = t
    rw [Equiv.apply_symm_apply, he]

lemma relabeling_card [Fintype V] [DecidableEq V] [DecidablePred low] :
    Fintype.card (Relabeling low) = (Fintype.card {i : V // low i}).factorial *
      (Fintype.card {i : V // ¬ low i}).factorial * (Fintype.card {i : V // ¬ low i}).factorial := by
  simp only [Relabeling, Fintype.card_prod, Fintype.card_perm]
  ac_rfl

private def relabelLowFin {n q : ℕ} (hqn : q ≤ n) : {i : Fin n // i.val < q} ≃ Fin q where
  toFun i := ⟨i.1.val, i.2⟩
  invFun i := ⟨Fin.castLE hqn i, i.isLt⟩
  left_inv i := Subtype.ext (Fin.ext rfl)
  right_inv i := Fin.ext rfl

lemma relabeling_card_fin (n q : ℕ) (hqn : q ≤ n) :
    Fintype.card (Relabeling (fun i : Fin n => i.val < q)) =
      q.factorial * (n - q).factorial * (n - q).factorial := by
  have hlo : Fintype.card {i : Fin n // i.val < q} = q :=
    (Fintype.card_congr (relabelLowFin hqn)).trans (Fintype.card_fin q)
  have hhi := Fintype.card_subtype_compl (fun i : Fin n => i.val < q)
  rw [Fintype.card_fin, hlo] at hhi
  rw [relabeling_card, hlo, hhi]

end Relabeling

end PEqualNP.Outside.L_pcx_546

namespace PEqualNP.Outside.L_pcx_546

open Classical

noncomputable section

private lemma smallTop_signed_mix {n q : ℕ} (hqn : q ≤ n)
    (X Y : Finset (Fin n × Fin n))
    (hM : legal (mix (pos (fun i : Fin n => i.val < q)) X Y)) :
    smallTop hqn (mix (pos (fun i : Fin n => i.val < q)) X Y) =
      smallTop hqn X ∪ smallTop hqn Y ∧
    smallTop hqn (mix' (pos (fun i : Fin n => i.val < q)) X Y) =
      smallTop hqn X ∩ smallTop hqn Y := by
  constructor
  · ext i
    simp only [smallTop, Finset.mem_filter, Finset.mem_univ, true_and, readTop_mix,
      Finset.mem_union]
  · ext i
    simp only [smallTop, Finset.mem_filter, Finset.mem_univ, true_and, readTop_mix' _ X Y hM,
      Finset.mem_inter]

lemma rectangle_cover_lower {n q b r : ℕ} (hn : 4 ≤ n) (hq : q = n/2)
    (F : Fin r → Finset (Finset (Fin n × Fin n)))
    (hFamilies : ∀ a, (∀ X ∈ F a, legal X) ∧ ∀ X ∈ F a, ∀ Y ∈ F a,
      mix (pos (fun i : Fin n => i.val < q)) X Y ∈ F a ∧
      mix' (pos (fun i : Fin n => i.val < q)) X Y ∈ F a)
    (hCover : ∀ X, legal X → b ≤ (Finset.univ.filter (fun a => X ∈ F a)).card) :
    ∀ j : ℕ, j ≤ q → ∃ X : Finset (Fin n × Fin n), legal X ∧
      (X.filter (fun e => e.1.val < q ∧ e.2.val < q)).card = j ∧
      4*b*(q.factorial * (n-q).factorial * (n-q).choose ((n-q)/2)) ≤
        3*r + q.factorial * (n-q).factorial * (n-q).choose (q-j) *
          (Finset.univ.filter (fun a => X ∈ F a)).card := by
  classical
  have hqn : q ≤ n := by omega
  have hq2 : 2 ≤ q := by omega
  let low : Fin n → Prop := fun i => i.val < q
  let h := n - q
  let A := q.factorial * h.factorial
  let W := A * h.choose (h/2)
  let mid := q - h/2
  let Masks := fun a : Fin r => (F a).image (smallTop hqn)
  let Full := Finset.univ.filter (fun a => Masks a = Finset.univ)

  have memLayer (k : ℕ) (X : Finset (Fin n × Fin n)) :
      X ∈ legalLayer hqn k ↔ legal X ∧ (smallTop hqn X).card = k := by
    simp [legalLayer]
  have maskInj (a : Fin r) : Set.InjOn (smallTop hqn) (F a : Set (Finset (Fin n × Fin n))) := by
    intro X hX Y hY hEq
    change X ∈ F a at hX
    change Y ∈ F a at hY
    obtain ⟨hM, hJ⟩ := (hFamilies a).2 X hX Y hY
    exact readTop_inj low ((hFamilies a).1 X hX) ((hFamilies a).1 Y hY)
      ((hFamilies a).1 _ hM) ((hFamilies a).1 _ hJ) (by
        change readTop (fun i : Fin n => i.val < q) X = readTop (fun i : Fin n => i.val < q) Y
        rw [← readTop_cast hqn X, ← readTop_cast hqn Y, hEq])
  have maskClosed (a : Fin r) : ∀ S ∈ Masks a, ∀ T ∈ Masks a,
      S ∩ T ∈ Masks a ∧ S ∪ T ∈ Masks a := by
    intro S hS T hT
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hM, hJ⟩ := (hFamilies a).2 X hX Y hY
    obtain ⟨hUnion, hInter⟩ := smallTop_signed_mix hqn X Y ((hFamilies a).1 _ hM)
    exact ⟨Finset.mem_image.mpr ⟨_, hJ, hInter⟩, Finset.mem_image.mpr ⟨_, hM, hUnion⟩⟩
  have memberCount (a : Fin r) (k : ℕ) :
      ((legalLayer hqn k).filter (fun X => X ∈ F a)).card =
        ((Masks a).filter (fun S => S.card = k)).card := by
    refine Finset.card_bij (fun X _ => smallTop hqn X) ?_ ?_ ?_
    · intro X hX
      obtain ⟨hLayer, hF⟩ := Finset.mem_filter.mp hX
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨X, hF, rfl⟩, ((memLayer k X).mp hLayer).2⟩
    · intro X hX Y hY hEq
      exact maskInj a (Finset.mem_filter.mp hX).2 (Finset.mem_filter.mp hY).2 hEq
    · intro S hS
      obtain ⟨hMask, hCard⟩ := Finset.mem_filter.mp hS
      obtain ⟨X, hX, hEq⟩ := Finset.mem_image.mp hMask
      have hLayer : X ∈ legalLayer hqn k := (memLayer k X).mpr
        ⟨(hFamilies a).1 X hX, congrArg Finset.card hEq |>.trans hCard⟩
      exact ⟨X, Finset.mem_filter.mpr ⟨hLayer, hX⟩, hEq⟩
  have fullCount (a : Fin r) (k : ℕ) (ha : a ∈ Full) :
      ((legalLayer hqn k).filter (fun X => X ∈ F a)).card = q.choose k := by
    have hFull : Masks a = Finset.univ := (Finset.mem_filter.mp ha).2
    have hRank : (Finset.univ : Finset (Finset (Fin q))).filter (fun S => S.card = k) =
        (Finset.univ : Finset (Fin q)).powersetCard k := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [memberCount, hFull, hRank, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

  have hh : h = q ∨ h = q + 1 := by
    change n - q = q ∨ n - q = q + 1
    omega
  have hqh : q ≤ h := by rcases hh with he | he <;> omega
  have hmid : mid ≤ q := Nat.sub_le _ _
  have hmidOther : q - mid = h/2 := by
    change q - (q - h/2) = h/2
    rcases hh with he | he <;> omega
  have hmidRank : mid = q/2 ∨ mid = (q+1)/2 := by
    change q - h/2 = q/2 ∨ q - h/2 = (q+1)/2
    rcases hh with he | he <;> omega
  have midCard : (legalLayer hqn mid).card = W * q.choose mid := by
    have hc := legal_layer_card hqn mid hmid
    rw [hmidOther] at hc
    exact hc
  have midBound (a : Fin r) :
      4 * ((legalLayer hqn mid).filter (fun X => X ∈ F a)).card ≤
        3 * q.choose mid + if a ∈ Full then q.choose mid else 0 := by
    by_cases ha : a ∈ Full
    · rw [if_pos ha, fullCount a mid ha]
      omega
    · rw [if_neg ha, Nat.add_zero, memberCount]
      exact central_proper_bound hq2 hmidRank (Masks a) (maskClosed a)
        (fun heq => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
  have hcharge : 4*b*W ≤ 3*r + Full.card := by
    simpa using central_charge (legalLayer hqn mid) F Full b W (q.choose mid)
      (Nat.choose_pos hmid) midCard (fun X hX => hCover X ((memLayer mid X).mp hX).1) midBound

  intro j hj
  let K := A * h.choose (q-j)
  have hK : 0 < K := by
    change 0 < (q.factorial * h.factorial) * h.choose (q-j)
    exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.choose_pos ((Nat.sub_le q j).trans hqh))
  have hLayerCard : (legalLayer hqn j).card = K * q.choose j := legal_layer_card hqn j hj
  obtain ⟨X, hX, hBest⟩ := layer_average (legalLayer hqn j) F Full K (q.choose j) hLayerCard hK
    (Nat.choose_pos hj) (fun a ha => (fullCount a j ha).ge)
  obtain ⟨hLegal, hCard⟩ := (memLayer j X).mp hX
  refine ⟨X, hLegal, ?_, ?_⟩
  · rw [← smallTop_card hqn hLegal]
    exact hCard
  · exact hcharge.trans (Nat.add_le_add_left hBest (3*r))

end

end PEqualNP.Outside.L_pcx_546

namespace PEqualNP.Outside.L_pcx_546

open Classical

noncomputable section

section Transport

variable {V : Type} {low : V → Prop} [Fintype V] [DecidableEq V] [DecidablePred low]

def relCells (a : Relabeling low) : Equiv.Perm (V × V) :=
  (relRows a).prodCongr (relCols a)

lemma relCells_pos (a : Relabeling low) (e : V × V) :
    relCells a e ∈ pos low ↔ e ∈ pos low := by
  obtain ⟨i,j⟩ := e
  change (relRows a i, relCols a j) ∈ pos low ↔ (i,j) ∈ pos low
  simp only [mem_pos, relRows_preserves, relCols_preserves]

lemma relCells_map_pos (a : Relabeling low) :
    (pos low).map (relCells a).toEmbedding = pos low := by
  ext e
  obtain ⟨x,rfl⟩ := (relCells a).surjective e
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, relCells_pos]

lemma relCells_map_graph (a : Relabeling low) (s : Equiv.Perm V) :
    (graph s).map (relCells a).toEmbedding = graph (relApply a s) := by
  ext e
  obtain ⟨⟨i,j⟩,rfl⟩ := (relCells a).surjective e
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  change (i,j) ∈ graph s ↔ (relRows a i, relCols a j) ∈ graph (relApply a s)
  simp only [mem_graph, relApply_edge]

lemma relCells_map_mix (a : Relabeling low) (X Y : Finset (V × V)) :
    (mix (pos low) X Y).map (relCells a).toEmbedding =
      mix (pos low) (X.map (relCells a).toEmbedding) (Y.map (relCells a).toEmbedding) := by
  simp only [mix, Finset.map_union, Finset.map_inter, Finset.map_sdiff, relCells_map_pos]

lemma relCells_map_mix' (a : Relabeling low) (X Y : Finset (V × V)) :
    (mix' (pos low) X Y).map (relCells a).toEmbedding =
      mix' (pos low) (X.map (relCells a).toEmbedding) (Y.map (relCells a).toEmbedding) := by
  simp only [mix', Finset.map_union, Finset.map_inter, Finset.map_sdiff, relCells_map_pos]

lemma relReadTop (a : Relabeling low) (s : Equiv.Perm V) :
    readTop low (graph (relApply a s)) = readTop low (graph s) := by
  ext i
  simp only [readTop_spec low _ (mem_graph _)]
  exact and_congr_right fun hi => relApply_preserves a s hi

end Transport

private abbrev cubeLow (n q : ℕ) : Fin n → Prop := fun i => i.val < q

private abbrev cubeIndex (n q : ℕ) := Relabeling (cubeLow n q)

def relCubeFamily {n q : ℕ} (h : 2 * q ≤ n) (a : cubeIndex n q) :
    Finset (Finset (Fin n × Fin n)) :=
  (lowRows n q).powerset.image (fun S => graph (relApply a (cubePerm h S)))

lemma relCube_legal {n q : ℕ} (h : 2 * q ≤ n) (a : cubeIndex n q)
    {X : Finset (Fin n × Fin n)} (hX : X ∈ relCubeFamily h a) : legal X := by
  obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hX
  exact legal_graph _

lemma relCube_closed {n q : ℕ} (h : 2 * q ≤ n) (a : cubeIndex n q)
    {X Y : Finset (Fin n × Fin n)} (hX : X ∈ relCubeFamily h a) (hY : Y ∈ relCubeFamily h a) :
    mix (pos (cubeLow n q)) X Y ∈ relCubeFamily h a ∧
      mix' (pos (cubeLow n q)) X Y ∈ relCubeFamily h a := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hY
  have hMap (U : Finset (Fin n)) :
      (cubeGraph h U).map (relCells a).toEmbedding = graph (relApply a (cubePerm h U)) :=
    relCells_map_graph a (cubePerm h U)
  have hs := Finset.mem_powerset.mp hS
  have ht := Finset.mem_powerset.mp hT
  constructor
  · rw [← hMap S, ← hMap T, ← relCells_map_mix, cubeGraph_mix, hMap]
    exact Finset.mem_image.mpr ⟨S ∪ T, Finset.mem_powerset.mpr (Finset.union_subset hs ht), rfl⟩
  · rw [← hMap S, ← hMap T, ← relCells_map_mix', cubeGraph_mix', hMap]
    exact Finset.mem_image.mpr ⟨S ∩ T, Finset.mem_powerset.mpr (Finset.inter_subset_left.trans hs), rfl⟩

lemma relCube_mask_fiber_one {n q : ℕ} (h : 2 * q ≤ n) (hq : q ≤ n)
    (a : cubeIndex n q) (S : Finset (Fin q)) :
    ((Finset.univ.filter (fun X : Finset (Fin n × Fin n) => legal X ∧ smallTop hq X = S)).filter
      (fun X => X ∈ relCubeFamily h a)).card = 1 := by
  let U := S.image (Fin.castLE hq)
  let T := Finset.univ.filter (fun X : Finset (Fin n × Fin n) => legal X ∧ smallTop hq X = S)
  let X₀ := graph (relApply a (cubePerm h U))
  have hU : U ⊆ lowRows n q := cast_mask_subset hq S
  have hRead (W : Finset (Fin n)) (hW : W ⊆ lowRows n q) :
      readTop (cubeLow n q) (graph (relApply a (cubePerm h W))) = W :=
    (relReadTop a (cubePerm h W)).trans (cubeGraph_readTop h hW)
  have hEq : T.filter (fun X => X ∈ relCubeFamily h a) = {X₀} := by
    ext X
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hmask⟩, hX⟩
      obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hX
      have h' := congrArg (fun M : Finset (Fin q) => M.image (Fin.castLE hq)) hmask
      rw [readTop_cast hq, hRead W (Finset.mem_powerset.mp hW)] at h'
      change W = U at h'
      rw [h']
    · rintro rfl
      refine ⟨⟨legal_graph _, ?_⟩, Finset.mem_image.mpr ⟨U, Finset.mem_powerset.mpr hU, rfl⟩⟩
      apply Finset.image_injective (Fin.castLE_injective hq)
      rw [readTop_cast hq]
      exact hRead U hU
  change (T.filter (fun X => X ∈ relCubeFamily h a)).card = 1
  rw [hEq, Finset.card_singleton]

lemma smallTop_agrees {n q : ℕ} (hq : q ≤ n) (s t : Equiv.Perm (Fin n))
    (h : smallTop hq (graph s) = smallTop hq (graph t)) :
    ∀ i : Fin n, i.val < q → ((s i).val < q ↔ (t i).val < q) := by
  have himg := congrArg (fun M : Finset (Fin q) => M.image (Fin.castLE hq)) h
  simp only [readTop_cast] at himg
  intro i hi
  have hm : i ∈ readTop (cubeLow n q) (graph s) ↔
      i ∈ readTop (cubeLow n q) (graph t) := by rw [himg]
  simpa only [readTop_spec _ _ (mem_graph _), cubeLow, hi, true_and] using hm

lemma relCube_hit_set {n q : ℕ} (h : 2 * q ≤ n) (s : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun a : cubeIndex n q => graph s ∈ relCubeFamily h a)) =
      relHits (low := cubeLow n q) ((lowRows n q).powerset.image (cubePerm h)) s := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_relHits, relCubeFamily,
    Finset.mem_image]
  constructor
  · rintro ⟨S,hS,hEq⟩
    exact ⟨cubePerm h S, ⟨S,hS,rfl⟩, graph_injective hEq⟩
  · rintro ⟨p,⟨S,hS,rfl⟩,hEq⟩
    exact ⟨S,hS,congrArg graph hEq⟩

lemma relCube_exact {n q : ℕ} (h : 2 * q ≤ n) (hq : q ≤ n)
    (X : Finset (Fin n × Fin n)) (hX : legal X) :
    q.factorial * (n-q).factorial *
      (n-q).choose (q-(X.filter (fun e => e.1.val < q ∧ e.2.val < q)).card) *
      (Finset.univ.filter (fun a : cubeIndex n q => X ∈ relCubeFamily h a)).card =
      q.factorial * (n-q).factorial * (n-q).factorial := by
  classical
  let S := smallTop hq X
  let T := Finset.univ.filter (fun Y : Finset (Fin n × Fin n) => legal Y ∧ smallTop hq Y = S)
  have hx : X ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX, rfl⟩
  have hcardT : T.card = q.factorial * (n-q).factorial * (n-q).choose (q-S.card) :=
    legal_mask_fiber_card hq S
  have huniform (Y : Finset (Fin n × Fin n)) (hy : Y ∈ T) :
      (Finset.univ.filter (fun a : cubeIndex n q => Y ∈ relCubeFamily h a)).card =
        (Finset.univ.filter (fun a : cubeIndex n q => X ∈ relCubeFamily h a)).card := by
    obtain ⟨hY, hmY⟩ := (Finset.mem_filter.mp (show Y ∈ T from hy)).2
    obtain ⟨s, hs⟩ := legal_eq_graph.mp hY
    obtain ⟨t, ht⟩ := legal_eq_graph.mp hX
    have hmask : smallTop hq (graph s) = smallTop hq (graph t) := by
      rw [hs, ht]
      exact hmY
    have hagree := smallTop_agrees hq s t hmask
    rw [← hs, ← ht, relCube_hit_set, relCube_hit_set]
    exact relHits_card_eq _ s t hagree
  have hcount := Uniform.fiber_card_mul_multiplicity T (relCubeFamily h) X hx
    (fun a => relCube_mask_fiber_one h hq a S) huniform
  rw [hcardT, relabeling_card_fin n q hq] at hcount
  change (q.factorial * (n-q).factorial * (n-q).choose (q-(smallTop hq X).card)) * _ = _ at hcount
  rwa [smallTop_card hq hX] at hcount

lemma equality_cover {n q : ℕ} (hcube : 2 * q ≤ n) :
    let h := n - q
    let A := q.factorial * h.factorial
    let W := A * h.choose (h/2)
    ∃ b : ℕ, 0 < b ∧ ∃ F : Fin (b*W) → Finset (Finset (Fin n × Fin n)),
      ((∀ a, (∀ X ∈ F a, legal X) ∧ ∀ X ∈ F a, ∀ Y ∈ F a,
        mix (pos (cubeLow n q)) X Y ∈ F a ∧ mix' (pos (cubeLow n q)) X Y ∈ F a) ∧
        ∀ X, legal X → b ≤ (Finset.univ.filter (fun a => X ∈ F a)).card) ∧
      ∀ X, legal X → A * h.choose (q-(X.filter (fun e => e.1.val < q ∧ e.2.val < q)).card) *
        (Finset.univ.filter (fun a => X ∈ F a)).card = b*W := by
  classical
  intro h A W
  have hq : q ≤ n := by omega
  let b := (h/2).factorial * (h-h/2).factorial
  have hnorm := Uniform.factorial_normalization h A
  change 0 < b ∧ b * W = A * h.factorial at hnorm
  have hR : Fintype.card (cubeIndex n q) = b*W :=
    (relabeling_card_fin n q hq).trans hnorm.2.symm
  let e : cubeIndex n q ≃ Fin (b*W) := Fintype.equivFinOfCardEq hR
  let F := fun a : Fin (b*W) => relCubeFamily hcube (e.symm a)
  have hfreq (X : Finset (Fin n × Fin n)) :
      (Finset.univ.filter (fun a => X ∈ F a)).card =
        (Finset.univ.filter (fun a : cubeIndex n q => X ∈ relCubeFamily hcube a)).card := by
    refine Finset.card_bij (fun a _ => e.symm a) ?_ ?_ ?_
    · intro a ha
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, F] using ha
    · intro a _ a' _ he
      exact e.symm.injective he
    · intro a ha
      refine ⟨e a, ?_, e.symm_apply_apply a⟩
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, F, Equiv.symm_apply_apply] using ha
  have hExact (X : Finset (Fin n × Fin n)) (hX : legal X) :
      A * h.choose (q-(X.filter (fun c => c.1.val < q ∧ c.2.val < q)).card) *
        (Finset.univ.filter (fun a => X ∈ F a)).card = b*W := by
    rw [hfreq, hnorm.2]
    exact relCube_exact hcube hq X hX
  refine ⟨b, hnorm.1, F, ⟨?_,?_⟩, hExact⟩
  · intro a
    exact ⟨fun _ hX => relCube_legal hcube (e.symm a) hX,
      fun _ hX _ hY => relCube_closed hcube (e.symm a) hX hY⟩
  · intro X hX
    let j := (X.filter (fun c => c.1.val < q ∧ c.2.val < q)).card
    let m := (Finset.univ.filter (fun a => X ∈ F a)).card
    have hW : 0 < W := Nat.mul_pos
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.choose_pos (by omega))
    have hKm : A * h.choose (q-j) ≤ W :=
      Nat.mul_le_mul_left A (Nat.choose_le_middle (q-j) h)
    have hbm : b*W ≤ m*W := by
      calc
        b*W = (A * h.choose (q-j)) * m := (hExact X hX).symm
        _ ≤ W*m := Nat.mul_le_mul_right m hKm
        _ = m*W := Nat.mul_comm _ _
    exact le_of_mul_le_mul_right hbm hW

end

end PEqualNP.Outside.L_pcx_546

theorem PEqualNP.Outside.L_pcx_546 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : Nat, 4 ≤ n →
  let V := Fin n
  let Cell := V × V
  let q := n/2
  let h := n-q
  let A := q.factorial * h.factorial
  let W := A * h.choose (h/2)
  let P := Finset.univ.filter (fun e : Cell => (e.1.val < q ↔ e.2.val < q))
  let legal := fun (X : Finset Cell) =>
    ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j
  let layer := fun (X : Finset Cell) =>
    (X.filter (fun e => e.1.val < q ∧ e.2.val < q)).card
  let cover := fun (b r : Nat) (F : Fin r → Finset (Finset Cell)) =>
    (∀ a, (∀ X ∈ F a, legal X) ∧ ∀ X ∈ F a, ∀ Y ∈ F a,
      (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F a ∧
      (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F a) ∧
    ∀ X, legal X → b ≤ (Finset.univ.filter (fun a => X ∈ F a)).card
  (∀ (b r : Nat) (F : Fin r → Finset (Finset Cell)), cover b r F →
    ∀ j : Nat, j ≤ q → ∃ X, legal X ∧ layer X = j ∧
      4*b*W ≤ 3*r + A * h.choose (q-j) * (Finset.univ.filter (fun a => X ∈ F a)).card) ∧
  ∃ b : Nat, 0 < b ∧ ∃ F : Fin (b*W) → Finset (Finset Cell), cover b (b*W) F ∧
    ∀ X, legal X → A * h.choose (q-layer X) * (Finset.univ.filter (fun a => X ∈ F a)).card = b*W) := by

  intro n hn
  dsimp only
  constructor
  · intro b r F h j hj
    have hFamilies : ∀ a, (∀ X ∈ F a, PEqualNP.Outside.L_pcx_546.legal X) ∧
        ∀ X ∈ F a, ∀ Y ∈ F a,
          PEqualNP.Outside.L_pcx_546.mix (PEqualNP.Outside.L_pcx_546.pos
            (fun i : Fin n => i.val < n/2)) X Y ∈ F a ∧
          PEqualNP.Outside.L_pcx_546.mix' (PEqualNP.Outside.L_pcx_546.pos
            (fun i : Fin n => i.val < n/2)) X Y ∈ F a := by
      intro a
      refine ⟨(h.1 a).1,?_⟩
      intro X hX Y hY
      obtain ⟨hM,hJ⟩ := (h.1 a).2 X hX Y hY
      constructor
      · convert hM using 2 <;> ext e <;>
          simp [PEqualNP.Outside.L_pcx_546.mix, PEqualNP.Outside.L_pcx_546.pos]
      · convert hJ using 2 <;> ext e <;>
          simp [PEqualNP.Outside.L_pcx_546.mix', PEqualNP.Outside.L_pcx_546.pos]
    have hCover (X : Finset (Fin n × Fin n)) (hX : PEqualNP.Outside.L_pcx_546.legal X) :
        b ≤ (Finset.univ.filter (fun a => X ∈ F a)).card := by
      convert h.2 X hX using 3 <;> ext a <;> simp
    obtain ⟨X, hLegal, hLayer, hBound⟩ :=
      PEqualNP.Outside.L_pcx_546.rectangle_cover_lower (q := n/2) hn rfl F hFamilies hCover j hj
    refine ⟨X, hLegal, ?_, ?_⟩
    · convert hLayer using 3 <;> ext e <;> simp
    · convert hBound using 6 <;> try rfl <;> try apply Subsingleton.elim
  · have hhalf : 2*(n/2) ≤ n := by omega
    obtain ⟨b, hb, F, hCover, hEq⟩ :=
      PEqualNP.Outside.L_pcx_546.equality_cover (n := n) (q := n/2) hhalf
    refine ⟨b,hb,F,⟨?_,?_⟩,?_⟩
    · intro a
      refine ⟨(hCover.1 a).1,?_⟩
      intro X hX Y hY
      obtain ⟨hM,hJ⟩ := (hCover.1 a).2 X hX Y hY
      constructor
      · convert hM using 2 <;> ext e <;>
          simp [PEqualNP.Outside.L_pcx_546.mix, PEqualNP.Outside.L_pcx_546.pos,
            PEqualNP.Outside.L_pcx_546.cubeLow]
      · convert hJ using 2 <;> ext e <;>
          simp [PEqualNP.Outside.L_pcx_546.mix', PEqualNP.Outside.L_pcx_546.pos,
            PEqualNP.Outside.L_pcx_546.cubeLow]
    · intro X hX
      convert hCover.2 X hX using 3 <;> ext a <;> simp
    · intro X hX
      convert hEq X hX using 6 <;> try rfl <;> try apply Subsingleton.elim
      all_goals ext e <;> simp
