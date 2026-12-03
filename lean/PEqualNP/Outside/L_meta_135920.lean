import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135920_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped BigOperators
open Classical

abbrev Fn := (ℕ → Bool) → Bool

def z0 : ℕ → Bool := fun _ => false

def N (f : Fn) : Fn := fun y => Bool.xor (f z0) (f y)

def Triv (f : Fn) : Prop :=
  (∃ c : Bool, f = fun _ => c) ∨ ∃ (i : ℕ) (s : Bool), f = fun y => Bool.xor s (y i)

def Step (A : Fn → Prop) (f : Fn) : Prop :=
  ∃ u v : Fn, A u ∧ A v ∧ ∃ s su sv : Bool,
    f = fun y => Bool.xor s (Bool.xor su (u y) && Bool.xor sv (v y))

def SC (S : Finset Fn) : Prop :=
  (∀ f ∈ S, ¬ Triv f ∧ f z0 = false) ∧
  ∀ T : Finset Fn, T ⊆ S → T.Nonempty →
    ∃ f ∈ T, Step (fun u => Triv u ∨ (u ∈ S ∧ u ∉ T)) f

def res (i : ℕ) (β : Bool) (f : Fn) : Fn := fun y => f (Function.update y i β)

def Ind (i : ℕ) (f : Fn) : Prop :=
  ∀ y, f (Function.update y i true) = f (Function.update y i false)

theorem bx1 : ∀ a b c : Bool, Bool.xor (Bool.xor a b) (Bool.xor a c) = Bool.xor b c := by decide

theorem bx2 : ∀ a b : Bool, Bool.xor a (Bool.xor a b) = b := by decide

theorem bx3 : ∀ s su sv a1 a2 b1 b2 : Bool,
    Bool.xor (Bool.xor s (Bool.xor su a1 && Bool.xor sv b1)) (Bool.xor s (Bool.xor su a2 && Bool.xor sv b2)) =
    Bool.xor (Bool.xor (Bool.xor s (Bool.xor su a1 && Bool.xor sv b1)) s)
      (Bool.xor (Bool.xor su a1) (Bool.xor a1 a2) && Bool.xor (Bool.xor sv b1) (Bool.xor b1 b2)) := by decide

theorem bx4 : ∀ s su t w : Bool, Bool.xor s (Bool.xor su (Bool.xor t (Bool.xor su t)) && w) = s := by decide

theorem bx5 : ∀ s sv t w : Bool, Bool.xor s (w && Bool.xor sv (Bool.xor t (Bool.xor sv t))) = s := by decide

theorem bx6 : ∀ w sa sb x y : Bool, Bool.xor w (Bool.xor sa x || Bool.xor sb y) =
    Bool.xor (Bool.xor w true) (Bool.xor (Bool.xor true sa) x && Bool.xor (Bool.xor true sb) y) := by decide

theorem upd_self {z : ℕ → Bool} {i : ℕ} {β : Bool} (h : z i = β) : Function.update z i β = z := by
  subst h; exact Function.update_eq_self i z

theorem N_z0 (f : Fn) : N f z0 = false := by simp [N]

theorem N_of_norm {f : Fn} (h : f z0 = false) : N f = f := by
  funext y; simp [N, h]

theorem f_eq_xor_N (f : Fn) : f = fun y => Bool.xor (f z0) (N f y) := by
  funext y; exact (bx2 (f z0) (f y)).symm

theorem N_xor (s : Bool) (f : Fn) : N (fun y => Bool.xor s (f y)) = N f := by
  funext y; exact bx1 s (f z0) (f y)

theorem N_const (κ : Bool) : N (fun _ => κ) = fun _ => false := by
  funext y; simp [N]

theorem triv_xor {f : Fn} (h : Triv f) (s : Bool) : Triv (fun y => Bool.xor s (f y)) := by
  rcases h with ⟨c, rfl⟩ | ⟨k, t, rfl⟩
  · exact Or.inl ⟨Bool.xor s c, rfl⟩
  · exact Or.inr ⟨k, Bool.xor s t, by funext y; simp⟩

theorem triv_N {f : Fn} (h : Triv f) : Triv (N f) := triv_xor h (f z0)

theorem triv_of_N {f : Fn} (h : Triv (N f)) : Triv f := by
  rw [f_eq_xor_N f]; exact triv_xor h (f z0)

theorem N_res_N (i : ℕ) (β : Bool) (f : Fn) : N (res i β (N f)) = N (res i β f) := by
  funext y
  exact bx1 (f z0) (f (Function.update z0 i β)) (f (Function.update y i β))

theorem res_of_ind {i : ℕ} {f : Fn} (h : Ind i f) (β : Bool) : res i β f = f := by
  funext y
  show f (Function.update y i β) = f y
  have a1 := h y
  have e : f (Function.update y i (y i)) = f y := by rw [Function.update_eq_self]
  rw [← e]
  cases β <;> cases y i
  · rfl
  · exact a1.symm
  · exact a1
  · rfl

theorem ind_step {i : ℕ} {u v : Fn} (hu : Ind i u) (hv : Ind i v) (s su sv : Bool) :
    Ind i (fun y => Bool.xor s (Bool.xor su (u y) && Bool.xor sv (v y))) := by
  intro y
  show Bool.xor s (Bool.xor su (u _) && Bool.xor sv (v _)) = Bool.xor s (Bool.xor su (u _) && Bool.xor sv (v _))
  rw [hu y, hv y]

theorem ind_of_N {i : ℕ} {f : Fn} (h : Ind i (N f)) : Ind i f := by
  intro y
  have := h y
  simp only [N] at this
  have e := congrArg (Bool.xor (f z0)) this
  rw [bx2, bx2] at e
  exact e

theorem res_pi (i : ℕ) (β s : Bool) : res i β (fun y => Bool.xor s (y i)) = fun _ => Bool.xor s β := by
  funext y; simp [res]

theorem triv_res {i : ℕ} {β : Bool} {f : Fn} (h : Triv f) : Triv (res i β f) := by
  rcases h with ⟨c, rfl⟩ | ⟨k, s, rfl⟩
  · exact Or.inl ⟨c, rfl⟩
  · by_cases hk : k = i
    · subst hk; exact Or.inl ⟨Bool.xor s β, res_pi k β s⟩
    · exact Or.inr ⟨k, s, by funext y; simp [res, Function.update_of_ne hk]⟩

theorem triv_dep {i : ℕ} {f : Fn} (h : Triv f) (hd : ¬ Ind i f) :
    ∃ s : Bool, f = fun y => Bool.xor s (y i) := by
  rcases h with ⟨c, rfl⟩ | ⟨k, s, rfl⟩
  · exact absurd (fun _ => rfl) hd
  · by_cases hk : k = i
    · subst hk; exact ⟨s, rfl⟩
    · exact absurd (fun y => by simp [Function.update_of_ne hk]) hd

theorem sc_cut {S : Finset Fn} (h : SC S) (i : ℕ) (β : Bool) : SC (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f))) := by
  refine ⟨fun f hf => ?_, ?_⟩
  · refine ⟨(Finset.mem_filter.mp hf).2, ?_⟩
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hf).1
    exact N_z0 _
  intro T' hT' hne
  have hTS : S.filter (fun f => N (res i β f) ∈ T') ⊆ S := Finset.filter_subset _ _
  have hTne : (S.filter (fun f => N (res i β f) ∈ T')).Nonempty := by
    obtain ⟨h0, hh0⟩ := hne
    obtain ⟨f, hfS, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hT' hh0)).1
    exact ⟨f, Finset.mem_filter.mpr ⟨hfS, hh0⟩⟩
  obtain ⟨f, hfT, u, v, hu, hv, s, su, sv, hop⟩ := h.2 _ hTS hTne
  have hfT' := (Finset.mem_filter.mp hfT).2
  have conv : ∀ w : Fn, (Triv w ∨ (w ∈ S ∧ w ∉ S.filter (fun f => N (res i β f) ∈ T'))) →
      (Triv (N (res i β w)) ∨ (N (res i β w) ∈ ((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)) ∧ N (res i β w) ∉ T')) := by
    intro w hw
    rcases hw with hw | ⟨hwS, hwT⟩
    · exact Or.inl (triv_N (triv_res hw))
    · by_cases ht : Triv (N (res i β w))
      · exact Or.inl ht
      · refine Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hwS, ht⟩, ?_⟩
        intro hin; exact hwT (Finset.mem_filter.mpr ⟨hwS, hin⟩)
  refine ⟨N (res i β f), hfT', N (res i β u), N (res i β v), conv u hu, conv v hv,
    Bool.xor (Bool.xor s (Bool.xor su (res i β u z0) && Bool.xor sv (res i β v z0))) s,
    Bool.xor su (res i β u z0), Bool.xor sv (res i β v z0), ?_⟩
  rw [hop]
  funext y
  exact bx3 s su sv (res i β u z0) (res i β u y) (res i β v z0) (res i β v y)

theorem direct {S : Finset Fn} (h : SC S) {i : ℕ} {c : Fn} (hc : c ∈ S) (hd : ¬ Ind i c) :
    ∃ f ∈ S, ¬ Ind i f ∧ ∃ β κ, res i β f = fun _ => κ := by
  obtain ⟨f, hfD, u, v, hu, hv, s, su, sv, hop⟩ :=
    h.2 (S.filter (fun f => ¬ Ind i f)) (Finset.filter_subset _ _)
    ⟨c, Finset.mem_filter.mpr ⟨hc, hd⟩⟩
  have hfS := (Finset.mem_filter.mp hfD).1
  have hfd := (Finset.mem_filter.mp hfD).2
  have cls : ∀ w : Fn, (Triv w ∨ (w ∈ S ∧ w ∉ S.filter (fun f => ¬ Ind i f))) →
      (Ind i w ∨ ∃ t : Bool, w = fun y => Bool.xor t (y i)) := by
    intro w hw
    by_cases hdw : Ind i w
    · exact Or.inl hdw
    · rcases hw with hw | ⟨hwS, hwD⟩
      · exact Or.inr (triv_dep hw hdw)
      · exact absurd (Finset.mem_filter.mpr ⟨hwS, hdw⟩) hwD
  refine ⟨f, hfS, hfd, ?_⟩
  rcases cls u hu with hu' | ⟨t, rfl⟩
  · rcases cls v hv with hv' | ⟨t, rfl⟩
    · exact absurd (hop ▸ ind_step hu' hv' s su sv) hfd
    · refine ⟨Bool.xor sv t, s, ?_⟩
      rw [hop]; funext y
      show Bool.xor s (Bool.xor su (u _) && Bool.xor sv (Bool.xor t (Function.update y i (Bool.xor sv t) i))) = s
      rw [Function.update_self]; exact bx5 s sv t _
  · refine ⟨Bool.xor su t, s, ?_⟩
    rw [hop]; funext y
    show Bool.xor s (Bool.xor su (Bool.xor t (Function.update y i (Bool.xor su t) i)) && Bool.xor sv (v _)) = s
    rw [Function.update_self]; exact bx4 s su t _

theorem loss1 {S : Finset Fn} (h : SC S) {i : ℕ} {c : Fn} (hc : c ∈ S) (hd : ¬ Ind i c) :
    ∃ β, (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f))).card + 1 ≤ S.card := by
  obtain ⟨f, hfS, -, β, κ, hκ⟩ := direct h hc hd
  refine ⟨β, ?_⟩
  have sub : ((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)) ⊆ (S.erase f).image (fun f => N (res i β f)) := by
    intro g hg
    obtain ⟨hg1, hg2⟩ := Finset.mem_filter.mp hg
    obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp hg1
    have hne : e ≠ f := by
      rintro rfl; apply hg2; rw [hκ, N_const]; exact Or.inl ⟨false, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, heS⟩)
  have c1 := Finset.card_le_card sub
  have c2 : ((S.erase f).image (fun f => N (res i β f))).card ≤ (S.erase f).card := Finset.card_image_le
  have c3 := Finset.card_erase_of_mem hfS
  have c4 : 0 < S.card := Finset.card_pos.mpr ⟨f, hfS⟩
  omega

theorem loss2 {S : Finset Fn} (h : SC S) {i : ℕ} {c : Fn} (hc : c ∈ S) (hd : ¬ Ind i c)
    (hnc : ∀ β κ, res i β c ≠ fun _ => κ) :
    ∃ β, (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f))).card + 2 ≤ S.card := by
  obtain ⟨f, hfS, hfd, β, κ, hκ⟩ := direct h hc hd
  refine ⟨β, ?_⟩
  have hcf : c ≠ f := by
    rintro rfl; exact hnc β κ hκ
  have hcD : c ∈ (S.filter (fun f => ¬ Ind i f)).erase f :=
    Finset.mem_erase.mpr ⟨hcf, Finset.mem_filter.mpr ⟨hc, hd⟩⟩
  obtain ⟨g, hgD, u, v, hu, hv, s, su, sv, hg⟩ := h.2 ((S.filter (fun f => ¬ Ind i f)).erase f)
    ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _)) ⟨c, hcD⟩
  have hgf : g ≠ f := (Finset.mem_erase.mp hgD).1
  have hgS : g ∈ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hgD).2).1
  have hgd : ¬ Ind i g := (Finset.mem_filter.mp (Finset.mem_erase.mp hgD).2).2
  have cls : ∀ w : Fn, (Triv w ∨ (w ∈ S ∧ w ∉ (S.filter (fun f => ¬ Ind i f)).erase f)) →
      ((Ind i w ∧ (Triv w ∨ (w ∈ S ∧ w ≠ f ∧ w ≠ g))) ∨ ∃ κ', res i β w = fun _ => κ') := by
    intro w hw
    by_cases hdw : Ind i w
    · left
      refine ⟨hdw, ?_⟩
      rcases hw with hw | ⟨hwS, -⟩
      · exact Or.inl hw
      · refine Or.inr ⟨hwS, ?_, ?_⟩
        · rintro rfl; exact hfd hdw
        · rintro rfl; exact hgd hdw
    · right
      rcases hw with hw | ⟨hwS, hwD⟩
      · obtain ⟨t, rfl⟩ := triv_dep hw hdw
        exact ⟨Bool.xor t β, res_pi i β t⟩
      · have : w = f := by
          by_contra hne
          exact hwD (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hwS, hdw⟩⟩)
        rw [this]; exact ⟨κ, hκ⟩
  have constR : ∀ κ' : Bool, res i β g = (fun _ => κ') →
      (Triv (N (res i β g)) ∨ ∃ w ∈ S, w ≠ f ∧ w ≠ g ∧ N (res i β w) = N (res i β g)) := by
    intro κ' e
    left; rw [e, N_const]; exact Or.inl ⟨false, rfl⟩
  have keepR : ∀ w : Fn, (Ind i w ∧ (Triv w ∨ (w ∈ S ∧ w ≠ f ∧ w ≠ g))) →
      ∀ s' : Bool, res i β g = (fun y => Bool.xor s' (w y)) →
      (Triv (N (res i β g)) ∨ ∃ w ∈ S, w ≠ f ∧ w ≠ g ∧ N (res i β w) = N (res i β g)) := by
    intro w hw s' e
    rcases hw.2 with ht | ⟨hwS, h1, h2⟩
    · left; rw [e]; exact triv_N (triv_xor ht s')
    · right
      refine ⟨w, hwS, h1, h2, ?_⟩
      rw [e, N_xor, res_of_ind hw.1]
  have hres : res i β g = fun y => Bool.xor s (Bool.xor su (res i β u y) && Bool.xor sv (res i β v y)) := by
    rw [hg]; rfl
  have R : Triv (N (res i β g)) ∨ ∃ w ∈ S, w ≠ f ∧ w ≠ g ∧ N (res i β w) = N (res i β g) := by
    rcases cls u hu with hu' | ⟨κu, hκu⟩
    · rcases cls v hv with hv' | ⟨κv, hκv⟩
      · exact absurd (hg ▸ ind_step hu'.1 hv'.1 s su sv) hgd
      · rw [hκv, res_of_ind hu'.1] at hres
        cases hb : Bool.xor sv κv
        · apply constR s
          rw [hres]; funext y; simp [hb]
        · apply keepR u hu' (Bool.xor s su)
          rw [hres]; funext y; simp [hb]
    · rw [hκu] at hres
      cases ha : Bool.xor su κu
      · apply constR s
        rw [hres]; funext y; simp [ha]
      · rcases cls v hv with hv' | ⟨κv, hκv⟩
        · rw [res_of_ind hv'.1] at hres
          apply keepR v hv' (Bool.xor s sv)
          rw [hres]; funext y; simp [ha]
        · rw [hκv] at hres
          exact constR _ hres
  have sub : ((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)) ⊆ ((S.erase f).erase g).image (fun f => N (res i β f)) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
    obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp hk1
    have hne : e ≠ f := by
      rintro rfl; apply hk2; rw [hκ, N_const]; exact Or.inl ⟨false, rfl⟩
    by_cases heg : e = g
    · subst heg
      rcases R with ht | ⟨w, hwS, h1, h2, e2⟩
      · exact absurd ht hk2
      · rw [← e2]
        exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hwS⟩⟩)
    · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨heg, Finset.mem_erase.mpr ⟨hne, heS⟩⟩)
  have c1 := Finset.card_le_card sub
  have c2 : (((S.erase f).erase g).image (fun f => N (res i β f))).card ≤ ((S.erase f).erase g).card :=
    Finset.card_image_le
  have c3 := Finset.card_erase_of_mem hfS
  have c4 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hgf, hgS⟩)
  have c5 : 1 < S.card := Finset.one_lt_card.mpr ⟨f, hfS, g, hgS, fun e => hgf e.symm⟩
  omega

def H1 (c : Fn) (V : Finset ℕ) : Prop :=
  ∀ i ∈ V, ∀ y : ℕ → Bool, ∃ y' : ℕ → Bool, (∀ t ∈ V, t ≠ i → y' t = y t) ∧
    c (Function.update y' i true) ≠ c (Function.update y' i false)

def H2 (c : Fn) (V : Finset ℕ) : Prop :=
  ∀ i ∈ V, ∀ (y : ℕ → Bool) (s : Bool), ∃ y' : ℕ → Bool, (∀ t ∈ V, t ≠ i → y' t = y t) ∧
    c y' ≠ Bool.xor s (y' i)

theorem h1_dep {c : Fn} {V : Finset ℕ} (h : H1 c V) {i : ℕ} (hi : i ∈ V) : ¬ Ind i c := by
  obtain ⟨y', -, hy'⟩ := h i hi (fun _ => false)
  exact fun hind => hy' (hind y')

theorem h1_res {c : Fn} {V : Finset ℕ} (h : H1 c V) {i0 : ℕ} (hi0 : i0 ∈ V) (β : Bool) :
    H1 (res i0 β c) (V.erase i0) := by
  intro i hi y
  obtain ⟨hne, hiV⟩ := Finset.mem_erase.mp hi
  obtain ⟨y', hy1, hy2⟩ := h i hiV (Function.update y i0 β)
  have hb : y' i0 = β := by rw [hy1 i0 hi0 (Ne.symm hne)]; simp
  refine ⟨y', ?_, ?_⟩
  · intro t ht hti
    obtain ⟨ht0, htV⟩ := Finset.mem_erase.mp ht
    rw [hy1 t htV hti, Function.update_of_ne ht0]
  · have e : ∀ b : Bool, res i0 β c (Function.update y' i b) = c (Function.update y' i b) := by
      intro b
      show c (Function.update (Function.update y' i b) i0 β) = _
      rw [upd_self (by rw [Function.update_of_ne (Ne.symm hne)]; exact hb)]
    rw [e true, e false]; exact hy2

theorem h2_res {c : Fn} {V : Finset ℕ} (h : H2 c V) {i0 : ℕ} (hi0 : i0 ∈ V) (β : Bool) :
    H2 (res i0 β c) (V.erase i0) := by
  intro i hi y s
  obtain ⟨hne, hiV⟩ := Finset.mem_erase.mp hi
  obtain ⟨y', hy1, hy2⟩ := h i hiV (Function.update y i0 β) s
  have hb : y' i0 = β := by rw [hy1 i0 hi0 (Ne.symm hne)]; simp
  refine ⟨y', ?_, ?_⟩
  · intro t ht hti
    obtain ⟨ht0, htV⟩ := Finset.mem_erase.mp ht
    rw [hy1 t htV hti, Function.update_of_ne ht0]
  · show c (Function.update y' i0 β) ≠ Bool.xor s (y' i)
    rw [upd_self hb]; exact hy2

theorem ind_res {i i0 : ℕ} {β : Bool} {f : Fn} (h : Ind i f) : Ind i (res i0 β f) := by
  intro y
  by_cases e : i = i0
  · subst e; show f (Function.update (Function.update y i true) i β) = f (Function.update (Function.update y i false) i β)
    simp
  · show f (Function.update (Function.update y i true) i0 β) = f (Function.update (Function.update y i false) i0 β)
    rw [Function.update_comm e, Function.update_comm e]; exact h _

theorem private_bound (q : ℕ) : ∀ (m : ℕ) (c : ℕ → Fn) (V : ℕ → Finset ℕ) (S : Finset Fn), SC S →
    ∑ j ∈ Finset.range q, (V j).card = m →
    (∀ j < q, ∀ j' < q, j ≠ j' → ∀ i ∈ V j', Ind i (c j)) →
    (∀ j < q, H1 (c j) (V j)) → (∀ j < q, H2 (c j) (V j)) →
    (∀ j < q, N (c j) ∈ S ∨ Triv (c j)) →
    ∑ j ∈ Finset.range q, (2 * (V j).card - 1) ≤ S.card := by
  intro m
  induction m with
  | zero =>
    intro c V S _ hm _ _ _ _
    have hz : ∀ j ∈ Finset.range q, (V j).card = 0 := Finset.sum_eq_zero_iff.mp hm
    rw [Finset.sum_eq_zero (fun j hj => by simp [hz j hj])]
    exact Nat.zero_le _
  | succ m ih =>
    intro c V S hS hm hpriv h1 h2 hmem
    have hex : ∃ j0 ∈ Finset.range q, (V j0).Nonempty := by
      by_contra hcon
      have : ∑ j ∈ Finset.range q, (V j).card = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        by_contra hne
        exact hcon ⟨j, hj, Finset.card_pos.mp (Nat.pos_of_ne_zero hne)⟩
      omega
    obtain ⟨j0, hj0r, i, hi⟩ := hex
    have hj0 : j0 < q := Finset.mem_range.mp hj0r
    have hdep0 : ¬ Ind i (c j0) := h1_dep (h1 j0 hj0) hi
    have hdep : ¬ Ind i (N (c j0)) := fun hh => hdep0 (ind_of_N hh)
    have hcS : N (c j0) ∈ S := by
      rcases hmem j0 hj0 with hin | ht
      · exact hin
      · exfalso
        obtain ⟨s, e⟩ := triv_dep ht hdep0
        obtain ⟨y', -, hy'⟩ := h2 j0 hj0 i hi (fun _ => false) s
        exact hy' (by rw [e])
    have hloss : ∃ β, (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f))).card + (if 2 ≤ (V j0).card then 2 else 1) ≤ S.card := by
      by_cases hbig : 2 ≤ (V j0).card
      · simp only [hbig, ite_true]
        apply loss2 hS hcS hdep
        intro β κ hκ
        obtain ⟨i', hi', hne⟩ : ∃ i' ∈ V j0, i' ≠ i := by
          by_contra hcon
          have hsub : V j0 ⊆ {i} := by
            intro t ht
            by_contra htn
            exact hcon ⟨t, ht, fun e => htn (by rw [e]; exact Finset.mem_singleton_self i)⟩
          have := Finset.card_le_card hsub
          simp at this
          omega
        have hh := h1_res (h1 j0 hj0) hi β
        have hdep' := h1_dep hh (Finset.mem_erase.mpr ⟨hne, hi'⟩)
        apply hdep'
        have hc : res i β (c j0) = fun _ => Bool.xor (c j0 z0) κ := by
          funext y
          have := congrFun hκ y
          simp only [res, N] at this
          show c j0 (Function.update y i β) = _
          rw [← this, bx2]
        rw [hc]; intro y; rfl
      · simp only [hbig, ite_false]
        exact loss1 hS hcS hdep
    obtain ⟨β, hβ⟩ := hloss
    have key := ih (fun j => res i β (c j)) (Function.update V j0 ((V j0).erase i)) (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)))
      (sc_cut hS i β) ?_ ?_ ?_ ?_ ?_
    · have s1 := Finset.add_sum_erase (Finset.range q) (fun j => 2 * (V j).card - 1) hj0r
      have s2 := Finset.add_sum_erase (Finset.range q)
        (fun j => 2 * ((Function.update V j0 ((V j0).erase i)) j).card - 1) hj0r
      have s3 : ∑ j ∈ (Finset.range q).erase j0,
          (2 * ((Function.update V j0 ((V j0).erase i)) j).card - 1) =
          ∑ j ∈ (Finset.range q).erase j0, (2 * (V j).card - 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have s4 : ((Function.update V j0 ((V j0).erase i)) j0).card = (V j0).card - 1 := by
        rw [Function.update_self]; exact Finset.card_erase_of_mem hi
      have s5 : 0 < (V j0).card := Finset.card_pos.mpr ⟨i, hi⟩
      rw [s3, s4] at s2
      split_ifs at hβ <;> omega
    · have s1 := Finset.add_sum_erase (Finset.range q) (fun j => (V j).card) hj0r
      have s2 := Finset.add_sum_erase (Finset.range q)
        (fun j => ((Function.update V j0 ((V j0).erase i)) j).card) hj0r
      have s3 : ∑ j ∈ (Finset.range q).erase j0,
          ((Function.update V j0 ((V j0).erase i)) j).card =
          ∑ j ∈ (Finset.range q).erase j0, (V j).card := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have s4 : ((Function.update V j0 ((V j0).erase i)) j0).card = (V j0).card - 1 := by
        rw [Function.update_self]; exact Finset.card_erase_of_mem hi
      have s5 : 0 < (V j0).card := Finset.card_pos.mpr ⟨i, hi⟩
      rw [s3, s4] at s2
      omega
    · intro j hj j' hj' hne i' hi'
      apply ind_res
      apply hpriv j hj j' hj' hne
      by_cases e : j' = j0
      · subst e; rw [Function.update_self] at hi'; exact Finset.mem_of_mem_erase hi'
      · rw [Function.update_of_ne e] at hi'; exact hi'
    · intro j hj
      by_cases e : j = j0
      · subst e; rw [Function.update_self]; exact h1_res (h1 j hj) hi β
      · rw [Function.update_of_ne e]
        have : res i β (c j) = c j := res_of_ind (hpriv j hj j0 hj0 e i hi) β
        show H1 (res i β (c j)) (V j)
        rw [this]; exact h1 j hj
    · intro j hj
      by_cases e : j = j0
      · subst e; rw [Function.update_self]; exact h2_res (h2 j hj) hi β
      · rw [Function.update_of_ne e]
        have : res i β (c j) = c j := res_of_ind (hpriv j hj j0 hj0 e i hi) β
        show H2 (res i β (c j)) (V j)
        rw [this]; exact h2 j hj
    · intro j hj
      rcases hmem j hj with hin | ht
      · by_cases ht : Triv (N (res i β (c j)))
        · exact Or.inr (triv_of_N ht)
        · left
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨N (c j), hin, N_res_N i β (c j)⟩, ht⟩
      · exact Or.inr (triv_res ht)

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩

theorem gate_value {d : ℕ} (C : Circuit) (x : Fin d → Bool) (p : Nat) (g : Gate)
    (hp : C.gates[p]? = some g) :
    (C.wires (List.ofFn x)).getD (d + p) false =
      g.op.eval (g.inputs.map fun a =>
        if a < d + p then (C.wires (List.ofFn x)).getD a false else false) := by
  obtain ⟨pre, post, hgs, plen⟩ := split_at C.gates p g hp
  let w := wiresFrom pre (List.ofFn x)
  have wl : w.length = d + p := by simp [w, length_wiresFrom, plen]
  simp only [Circuit.wires, hgs, List.foldl_append, List.foldl_cons]
  change (wiresFrom post (w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))])).getD
        (d + p) false = _
  rw [getD_wiresFrom _ _ _ (by simp [wl])]
  have headValue : (w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]).getD (d + p) false =
      g.op.eval (g.inputs.map (fun i => w.getD i false)) := by rw [← wl]; simp
  rw [headValue]
  congr 1
  apply List.map_congr_left
  intro a ha
  by_cases h : a < d + p
  · simp only [h, ↓reduceIte]
    change w.getD a false = (wiresFrom post
           (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD a false
    rw [getD_wiresFrom post (w ++ [_]) a (by simp [wl]; omega)]
    rw [List.getD_append _ _ _ _ (by simpa [wl] using h)]
  · simp only [h, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by omega)]

def W (C : Circuit) (d : ℕ) (p : ℕ) : Fn :=
  fun y => (C.wires (List.ofFn (fun i : Fin d => y i))).getD p false

theorem W_input (C : Circuit) (d p : ℕ) (hp : p < d) : W C d p = fun y => y p := by
  funext y
  show (wiresFrom C.gates (List.ofFn (fun i : Fin d => y i))).getD p false = y p
  rw [getD_wiresFrom _ _ _ (by simpa using hp)]
  simp [hp]

theorem W_big (C : Circuit) (d p : ℕ) (hp : d + C.gates.length ≤ p) : W C d p = fun _ => false := by
  funext y
  show (wiresFrom C.gates (List.ofFn (fun i : Fin d => y i))).getD p false = false
  rw [List.getD_eq_default]
  rw [length_wiresFrom]; simpa using hp

theorem bx6' : ∀ sa sb x y : Bool, (Bool.xor sa x || Bool.xor sb y) =
    Bool.xor true (Bool.xor (Bool.xor true sa) x && Bool.xor (Bool.xor true sb) y) := by decide

theorem bx7 : ∀ sa x : Bool, Bool.xor sa x = Bool.xor false (Bool.xor sa x && Bool.xor sa x) := by decide

theorem bx8 : ∀ s e : Bool, (!(Bool.xor s e)) = Bool.xor (!s) e := by decide

theorem bx9 : ∀ w s0 r : Bool, Bool.xor w (Bool.xor s0 r) = Bool.xor (Bool.xor w s0) r := by decide

def isNot (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false

theorem isNot_iff (g : Gate) : isNot g = true ↔ g.op = GateOp.not := by
  unfold isNot
  cases g.op <;> simp

theorem ao_len (l : List Gate) (p : Gate → Bool) :
    (l.zipIdx.filter (fun x => !p x.1)).length + (l.filter p).length = l.length := by
  have h1 : (l.zipIdx.filter (fun x => !p x.1)).length = l.countP (fun g => !p g) := by
    rw [← List.countP_eq_length_filter]
    have : l.zipIdx.countP (fun x => !p x.1) = (l.zipIdx.map Prod.fst).countP (fun g => !p g) := by
      rw [List.countP_map]; rfl
    rw [this, List.zipIdx_map_fst]
  have h3 := List.length_eq_countP_add_countP p (l := l)
  have h4 : l.countP (fun a => decide ¬ p a = true) = l.countP (fun g => !p g) := by
    apply List.countP_congr
    intro g _
    simp
  have h5 : (l.filter p).length = l.countP p := List.countP_eq_length_filter.symm
  omega

def aoList (C : Circuit) : List (Gate × ℕ) :=
  C.gates.zipIdx.filter (fun p => !isNot p.1)

theorem gset_card (C : Circuit) (d : ℕ) :
    (((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f))).card + PEqualNP.NotBracket.notCount C ≤ C.size := by
  have h0 : (((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f))).card ≤ (aoList C).length := by
    have a := Finset.card_filter_le (((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset)
      (fun f => ¬ Triv f)
    have b := List.toFinset_card_le ((aoList C).map (fun p => N (W C d (d + p.2))))
    rw [List.length_map] at b
    exact a.trans b
  have h1 : (aoList C).length + (C.gates.filter isNot).length = C.gates.length :=
    ao_len C.gates isNot
  have h2 : PEqualNP.NotBracket.notCount C = (C.gates.filter isNot).length := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    unfold isNot
    cases g.op <;> simp
  show _ ≤ C.gates.length
  omega

theorem gset_mem (C : Circuit) (d t : ℕ) (g : Gate) (hget : C.gates[t]? = some g)
    (hop : g.op ≠ GateOp.not) (ht : ¬ Triv (N (W C d (d + t)))) : N (W C d (d + t)) ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) := by
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(g, t), ?_, rfl⟩), ht⟩
  unfold aoList
  refine List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr hget, ?_⟩
  have hn : isNot g = false := by
    cases h : isNot g
    · rfl
    · exact absurd ((isNot_iff g).mp h) hop
  simp [hn]

theorem gset_norm (C : Circuit) (d : ℕ) (f : Fn) (hf : f ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f))) : ¬ Triv f ∧ f z0 = false := by
  refine ⟨(Finset.mem_filter.mp hf).2, ?_⟩
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hf).1)
  exact N_z0 _

theorem signed_wire (C : Circuit) (d : ℕ) (T : Finset Fn) (B : ℕ)
    (hmin : ∀ t, d + t < B → ∀ g, C.gates[t]? = some g → g.op ≠ GateOp.not →
      N (W C d (d + t)) ∉ T) :
    ∀ a, a < B → ∃ (s : Bool) (E : Fn), (Triv E ∨ (E ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) ∧ E ∉ T)) ∧
      W C d a = fun y => Bool.xor s (E y) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro haB
    by_cases ht : Triv (W C d a)
    · exact ⟨false, W C d a, Or.inl ht, by funext y; simp⟩
    · have h1 : d ≤ a := by
        by_contra hlt
        exact ht (Or.inr ⟨a, false, by rw [W_input C d a (by omega)]; funext y; simp⟩)
      have h2 : a < d + C.gates.length := by
        by_contra hge
        exact ht (Or.inl ⟨false, W_big C d a (by omega)⟩)
      have hlen : a - d < C.gates.length := by omega
      have hget : C.gates[a - d]? = some (C.gates[a - d]) := List.getElem?_eq_getElem hlen
      generalize C.gates[a - d] = g at hget
      have had : d + (a - d) = a := by omega
      by_cases hop : g.op = GateOp.not
      · have hval : W C d a = fun y => !((g.inputs.map fun b =>
            (if b < d + (a - d) then W C d b else fun _ => false) y).headD false) := by
          funext y
          have gv := gate_value C (fun i : Fin d => y i) (a - d) g hget
          rw [had] at gv
          show (C.wires (List.ofFn (fun i : Fin d => y i))).getD a false = _
          rw [gv, hop]
          show (!((g.inputs.map _).headD false)) = _
          congr 2
          apply List.map_congr_left
          intro b _
          by_cases h : b < a
          · have h' : b < d + (a - d) := by omega
            simp [h, h', W]
          · have h' : ¬ (b < d + (a - d)) := by omega
            simp [h, h']
        rcases hi : g.inputs with _ | ⟨b, rest⟩
        · exfalso; apply ht
          rw [hval, hi]; exact Or.inl ⟨true, by funext y; simp⟩
        · by_cases hb : b < d + (a - d)
          · obtain ⟨s, E, hE, e⟩ := ih b (by omega) (by omega)
            refine ⟨!s, E, hE, ?_⟩
            rw [hval, hi]; funext y
            simp only [List.map_cons, List.headD_cons, hb, ↓reduceIte]
            rw [e]; exact bx8 s (E y)
          · exfalso; apply ht
            rw [hval, hi]; exact Or.inl ⟨true, by funext y; simp [hb]⟩
      · refine ⟨W C d a z0, N (W C d a), ?_, f_eq_xor_N _⟩
        have hnt : ¬ Triv (N (W C d a)) := fun h => ht (triv_of_N h)
        right
        have hm := gset_mem C d (a - d) g hget hop (by rw [had]; exact hnt)
        rw [had] at hm
        refine ⟨hm, ?_⟩
        have := hmin (a - d) (by omega) g hget hop
        rw [had] at this; exact this

theorem gset_sc (C : Circuit) (d : ℕ) (fan : FanInTwo C) : SC (((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f))) := by
  refine ⟨gset_norm C d, ?_⟩
  intro T hT hne
  have hex : ∃ t, ∃ g, C.gates[t]? = some g ∧ g.op ≠ GateOp.not ∧ N (W C d (d + t)) ∈ T := by
    obtain ⟨f, hf⟩ := hne
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp (hT hf)).1)
    obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    refine ⟨p.2, p.1, List.mem_zipIdx_iff_getElem?.mp hp1, ?_, hf⟩
    intro hnot
    have := (isNot_iff p.1).mpr hnot
    simp [this] at hp2
  obtain ⟨g, hget, hop, hin⟩ := Nat.find_spec hex
  have hmin : ∀ t, d + t < d + Nat.find hex → ∀ g, C.gates[t]? = some g → g.op ≠ GateOp.not →
      N (W C d (d + t)) ∉ T := by
    intro t ht g' hg' hop' hmem
    exact Nat.find_min hex (by omega) ⟨g', hg', hop', hmem⟩
  have sw := signed_wire C d T (d + Nat.find hex) hmin
  generalize Nat.find hex = t0 at hget hin hmin sw
  have hgmem : g ∈ C.gates := List.mem_of_getElem? hget
  obtain ⟨hopS, hlen2⟩ := fan g hgmem
  have hop' : g.op = GateOp.and ∨ g.op = GateOp.or := by
    have : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by simpa using hopS
    rcases this with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hop
  have hval : W C d (d + t0) = fun y => g.op.eval (g.inputs.map fun a =>
      (if a < d + t0 then W C d a else fun _ => false) y) := by
    funext y
    have := gate_value C (fun i : Fin d => y i) t0 g hget
    show (C.wires (List.ofFn (fun i : Fin d => y i))).getD (d + t0) false = _
    rw [this]
    congr 1
    apply List.map_congr_left
    intro a _
    by_cases h : a < d + t0
    · simp [h, W]
    · simp [h]
  have hU : ∀ a : ℕ, ∃ (s : Bool) (E : Fn), (Triv E ∨ (E ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) ∧ E ∉ T)) ∧
      (if a < d + t0 then W C d a else fun _ => false) = fun y => Bool.xor s (E y) := by
    intro a
    by_cases h : a < d + t0
    · simp only [h, ↓reduceIte]; exact sw a h
    · simp only [h, ↓reduceIte]
      exact ⟨false, fun _ => false, Or.inl (Or.inl ⟨false, rfl⟩), by funext y; rfl⟩
  have hform : ∃ (u v : Fn) (s0 su sv : Bool), (Triv u ∨ (u ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) ∧ u ∉ T)) ∧
      (Triv v ∨ (v ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) ∧ v ∉ T)) ∧
      W C d (d + t0) = fun y => Bool.xor s0 (Bool.xor su (u y) && Bool.xor sv (v y)) := by
    rcases hi : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
    · rcases hop' with ho | ho
      · refine ⟨fun _ => false, fun _ => false, true, false, false,
          Or.inl (Or.inl ⟨false, rfl⟩), Or.inl (Or.inl ⟨false, rfl⟩), ?_⟩
        rw [hval]; funext y; simp [hi, ho, GateOp.eval]
      · refine ⟨fun _ => false, fun _ => false, false, false, false,
          Or.inl (Or.inl ⟨false, rfl⟩), Or.inl (Or.inl ⟨false, rfl⟩), ?_⟩
        rw [hval]; funext y; simp [hi, ho, GateOp.eval]
    · obtain ⟨sa, Ea, hEa, ea⟩ := hU a
      refine ⟨Ea, Ea, false, sa, sa, hEa, hEa, ?_⟩
      rw [hval]; funext y
      have e1 : (if a < d + t0 then W C d a else fun _ => false) y = Bool.xor sa (Ea y) := by rw [ea]
      rcases hop' with ho | ho
      · simp only [hi, ho, GateOp.eval, List.map_cons, List.map_nil, e1]
        rw [← bx7]; simp
      · simp only [hi, ho, GateOp.eval, List.map_cons, List.map_nil, e1]
        rw [← bx7]; simp
    · obtain ⟨sa, Ea, hEa, ea⟩ := hU a
      obtain ⟨sb, Eb, hEb, eb⟩ := hU b
      have e1 : ∀ y, (if a < d + t0 then W C d a else fun _ => false) y = Bool.xor sa (Ea y) := by
        intro y; rw [ea]
      have e2 : ∀ y, (if b < d + t0 then W C d b else fun _ => false) y = Bool.xor sb (Eb y) := by
        intro y; rw [eb]
      rcases hop' with ho | ho
      · refine ⟨Ea, Eb, false, sa, sb, hEa, hEb, ?_⟩
        rw [hval]; funext y
        simp only [hi, ho, GateOp.eval, List.map_cons, List.map_nil, e1, e2]
        simp
      · refine ⟨Ea, Eb, true, Bool.xor true sa, Bool.xor true sb, hEa, hEb, ?_⟩
        rw [hval]; funext y
        simp only [hi, ho, GateOp.eval, List.map_cons, List.map_nil, e1, e2]
        rw [← bx6']; simp
    · exfalso; rw [hi] at hlen2; simp at hlen2
  obtain ⟨u, v, s0, su, sv, hu, hv, hW⟩ := hform
  refine ⟨N (W C d (d + t0)), hin, u, v, hu, hv, Bool.xor (W C d (d + t0) z0) s0, su, sv, ?_⟩
  funext y
  show Bool.xor (W C d (d + t0) z0) (W C d (d + t0) y) = _
  rw [← bx9]
  congr 1
  rw [hW]

def prod (n q j : ℕ) : Fn := fun y => (List.range n).any (fun k => y k && y (n + q * k + j))

def cols (n q j : ℕ) : Finset ℕ := (Finset.range n).image (fun k => n + q * k + j)

theorem prod_true (n q j : ℕ) (z : ℕ → Bool) :
    prod n q j z = true ↔ ∃ k, k < n ∧ z k = true ∧ z (n + q * k + j) = true := by
  simp [prod, List.any_eq_true]

theorem idx_inj {n q k k' j j' : ℕ} (hj : j < q) (hj' : j' < q)
    (h : n + q * k + j = n + q * k' + j') : k = k' ∧ j = j' := by
  have h0 : q * k + j = q * k' + j' := by omega
  have h1 : (q * k + j) % q = j := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hj
  have h2 : (q * k' + j') % q = j' := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hj'
  have e : j = j' := by rw [← h1, ← h2, h0]
  subst e
  have h3 : q * k = q * k' := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) h3, rfl⟩

theorem cols_card {n q j : ℕ} (hj : j < q) : (cols n q j).card = n := by
  unfold cols
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro k _ k' _ h
  exact (idx_inj hj hj h).1

theorem prod_h1 (n q j : ℕ) : H1 (prod n q j) (cols n q j) := by
  intro i hi y
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  have hk' : k < n := Finset.mem_range.mp hk
  refine ⟨fun t => if t < n then decide (t = k) else y t, ?_, ?_⟩
  · intro t ht _
    obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp ht
    have : ¬ (n + q * k2 + j < n) := by omega
    simp [this]
  · have ht : prod n q j (Function.update (fun t => if t < n then decide (t = k) else y t)
        (n + q * k + j) true) = true := by
      rw [prod_true]
      refine ⟨k, hk', ?_, ?_⟩
      · rw [Function.update_of_ne (by omega)]; simp [hk']
      · rw [Function.update_self]
    have hf : prod n q j (Function.update (fun t => if t < n then decide (t = k) else y t)
        (n + q * k + j) false) = false := by
      rw [Bool.eq_false_iff]
      intro hcon
      rw [prod_true] at hcon
      obtain ⟨k2, hk2, h1, h2⟩ := hcon
      rw [Function.update_of_ne (by omega)] at h1
      simp [hk2] at h1
      subst h1
      rw [Function.update_self] at h2
      exact Bool.false_ne_true h2
    rw [ht, hf]; decide

theorem prod_h2 (n q j : ℕ) : H2 (prod n q j) (cols n q j) := by
  intro i hi y s
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  have hk' : k < n := Finset.mem_range.mp hk
  cases s
  · refine ⟨fun t => if t < n then false else if t = n + q * k + j then true else y t, ?_, ?_⟩
    · intro t ht hne
      obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp ht
      have : ¬ (n + q * k2 + j < n) := by omega
      simp only [this, hne, ↓reduceIte]
    · have hf : prod n q j (fun t => if t < n then false else if t = n + q * k + j then true else y t)
          = false := by
        rw [Bool.eq_false_iff]
        intro hcon
        rw [prod_true] at hcon
        obtain ⟨k2, hk2, h1, -⟩ := hcon
        simp [hk2] at h1
      rw [hf]
      have : ¬ (n + q * k + j < n) := by omega
      simp [this]
  · refine ⟨fun t => if t < n then decide (t = k) else if t = n + q * k + j then true else y t, ?_, ?_⟩
    · intro t ht hne
      obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp ht
      have : ¬ (n + q * k2 + j < n) := by omega
      simp only [this, hne, ↓reduceIte]
    · have ht : prod n q j (fun t => if t < n then decide (t = k) else if t = n + q * k + j then true else y t)
          = true := by
        rw [prod_true]
        refine ⟨k, hk', ?_, ?_⟩
        · simp [hk']
        · have : ¬ (n + q * k + j < n) := by omega
          simp [this]
      rw [ht]
      have : ¬ (n + q * k + j < n) := by omega
      simp [this]

theorem prod_priv (n q : ℕ) {j j' : ℕ} (hj : j < q) (hj' : j' < q) (hne : j ≠ j')
    {i : ℕ} (hi : i ∈ cols n q j') : Ind i (prod n q j) := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
  intro y
  apply Bool.eq_iff_iff.mpr
  rw [prod_true, prod_true]
  have key : ∀ (b : Bool) (k2 : ℕ), k2 < n →
      (Function.update y (n + q * k + j') b k2 = y k2 ∧
       Function.update y (n + q * k + j') b (n + q * k2 + j) = y (n + q * k2 + j)) := by
    intro b k2 hk2
    refine ⟨Function.update_of_ne (by omega) _ _, Function.update_of_ne ?_ _ _⟩
    intro e
    exact hne (idx_inj hj hj' e).2
  constructor
  · rintro ⟨k2, hk2, h1, h2⟩
    refine ⟨k2, hk2, ?_, ?_⟩
    · rw [(key false k2 hk2).1, ← (key true k2 hk2).1]; exact h1
    · rw [(key false k2 hk2).2, ← (key true k2 hk2).2]; exact h2
  · rintro ⟨k2, hk2, h1, h2⟩
    refine ⟨k2, hk2, ?_, ?_⟩
    · rw [(key true k2 hk2).1, ← (key false k2 hk2).1]; exact h1
    · rw [(key true k2 hk2).2, ← (key false k2 hk2).2]; exact h2

theorem row_bound (n q : ℕ) (C : Circuit) (o : Fin q → ℕ) (fan : FanInTwo C)
    (spec : ∀ x : Fin (n + n * q) → Bool, ∀ j : Fin q,
      (C.wires (List.ofFn x)).getD (o j) false =
        (List.range n).any (fun k => (List.ofFn x).getD k false &&
          (List.ofFn x).getD (n + q * k + j.val) false)) :
    q * (2 * n - 1) + PEqualNP.NotBracket.notCount C ≤ C.size := by
  have hmem : ∀ j < q, N (prod n q j) ∈ ((((aoList C).map (fun p => N (W C (n + n * q) ((n + n * q) + p.2)))).toFinset).filter (fun f => ¬ Triv f)) ∨ Triv (prod n q j) := by
    intro j hj
    have e : prod n q j = W C (n + n * q) (o ⟨j, hj⟩) := by
      funext y
      show _ = (C.wires (List.ofFn (fun i : Fin (n + n * q) => y i))).getD (o ⟨j, hj⟩) false
      rw [spec (fun i : Fin (n + n * q) => y i) ⟨j, hj⟩]
      apply Bool.eq_iff_iff.mpr
      rw [prod_true, List.any_eq_true]
      have idx : ∀ k, k < n → n + q * k + j < n + n * q := by
        intro k hk
        have h1 : q * (k + 1) ≤ q * n := Nat.mul_le_mul_left q (by omega)
        have h2 : q * (k + 1) = q * k + q := Nat.mul_succ q k
        have h3 : q * n = n * q := Nat.mul_comm q n
        omega
      constructor
      · rintro ⟨k, hk, h1, h2⟩
        refine ⟨k, List.mem_range.mpr hk, ?_⟩
        have hk1 : k < n + n * q := by omega
        have hk2 := idx k hk
        simp [hk1, hk2, h1, h2]
      · rintro ⟨k, hk, h⟩
        have hk0 : k < n := List.mem_range.mp hk
        have hk1 : k < n + n * q := by omega
        have hk2 := idx k hk0
        refine ⟨k, hk0, ?_⟩
        simpa [hk1, hk2] using h
    obtain ⟨s, E, hE, eW⟩ := signed_wire C (n + n * q) ∅ (o ⟨j, hj⟩ + 1)
      (fun _ _ _ _ _ => Finset.notMem_empty _) (o ⟨j, hj⟩) (Nat.lt_succ_self _)
    rw [e, eW]
    rcases hE with ht | ⟨hin, -⟩
    · exact Or.inr (triv_xor ht s)
    · left
      rw [N_xor, N_of_norm (gset_norm C _ E hin).2]; exact hin
  have main := private_bound q (∑ j ∈ Finset.range q, (cols n q j).card) (prod n q) (cols n q)
    (((((aoList C).map (fun p => N (W C (n + n * q) ((n + n * q) + p.2)))).toFinset).filter (fun f => ¬ Triv f))) (gset_sc C (n + n * q) fan) rfl
    (fun j hj j' hj' hne i hi => prod_priv n q hj hj' hne hi)
    (fun j _ => prod_h1 n q j) (fun j _ => prod_h2 n q j) hmem
  have hsum : ∑ j ∈ Finset.range q, (2 * (cols n q j).card - 1) = q * (2 * n - 1) := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [cols_card (Finset.mem_range.mp hj)])]
    simp
  rw [hsum] at main
  have hc := gset_card C (n + n * q)
  omega

theorem idx_lt {n q j k : ℕ} (hj : j < q) (hk : k < n) : n + q * k + j < n + n * q := by
  have h1 : q * (k + 1) ≤ q * n := Nat.mul_le_mul_left q (by omega)
  have h2 : q * (k + 1) = q * k + q := Nat.mul_succ q k
  have h3 : q * n = n * q := Nat.mul_comm q n
  omega

theorem spec_rhs (n q j : ℕ) (hj : j < q) (y : ℕ → Bool) :
    (List.range n).any (fun k => (List.ofFn (fun i : Fin (n + n * q) => y i)).getD k false &&
      (List.ofFn (fun i : Fin (n + n * q) => y i)).getD (n + q * k + j) false) = prod n q j y := by
  apply Bool.eq_iff_iff.mpr
  rw [prod_true, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, h⟩
    have hk0 : k < n := List.mem_range.mp hk
    have hk1 : k < n + n * q := by omega
    have hk2 := idx_lt hj hk0
    refine ⟨k, hk0, ?_⟩
    simpa [hk1, hk2] using h
  · rintro ⟨k, hk, h1, h2⟩
    refine ⟨k, List.mem_range.mpr hk, ?_⟩
    have hk1 : k < n + n * q := by omega
    have hk2 := idx_lt hj hk
    simp [hk1, hk2, h1, h2]

def plainGate (n q j r : ℕ) : Gate :=
  if r < n then ⟨GateOp.and, [r, n + q * r + j]⟩
  else ⟨GateOp.or, [n + n * q + ((2 * n - 1) * j + (if r = n then 0 else r - 1)),
                    n + n * q + ((2 * n - 1) * j + (r - n + 1))]⟩

def plain (n q : ℕ) : Circuit :=
  ⟨List.ofFn (fun p : Fin (q * (2 * n - 1)) => plainGate n q (p.val / (2 * n - 1)) (p.val % (2 * n - 1))), 0⟩

theorem plain_fan (n q : ℕ) : FanInTwo (plain n q) := by
  intro g hg
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hg
  unfold plainGate
  split_ifs <;> simp

theorem plain_val (n q : ℕ) (y : ℕ → Bool) (j : ℕ) (hj : j < q) : ∀ r, r < 2 * n - 1 →
    W (plain n q) (n + n * q) (n + n * q + ((2 * n - 1) * j + r)) y =
      if r < n then (y r && y (n + q * r + j))
      else (List.range (r - n + 2)).any (fun k => y k && y (n + q * k + j)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    have hp : (2 * n - 1) * j + r < q * (2 * n - 1) := by
      have h1 : (2 * n - 1) * (j + 1) ≤ (2 * n - 1) * q := Nat.mul_le_mul_left _ (by omega)
      have h2 : (2 * n - 1) * (j + 1) = (2 * n - 1) * j + (2 * n - 1) := Nat.mul_succ _ _
      have h3 : (2 * n - 1) * q = q * (2 * n - 1) := Nat.mul_comm _ _
      omega
    have hdiv : ((2 * n - 1) * j + r) / (2 * n - 1) = j := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]; rfl
    have hmod : ((2 * n - 1) * j + r) % (2 * n - 1) = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hg : (plain n q).gates[(2 * n - 1) * j + r]? = some (plainGate n q j r) := by
      simp [plain, hp, hdiv, hmod]
    have gv := gate_value (plain n q) (fun i : Fin (n + n * q) => y i) ((2 * n - 1) * j + r) _ hg
    show (Circuit.wires (plain n q) (List.ofFn (fun i : Fin (n + n * q) => y i))).getD
      (n + n * q + ((2 * n - 1) * j + r)) false = _
    rw [gv]
    by_cases hrn : r < n
    · have e1 : (Circuit.wires (plain n q) (List.ofFn (fun i : Fin (n + n * q) => y i))).getD r false = y r :=
        congrFun (W_input (plain n q) (n + n * q) r (by omega)) y
      have hk2 := idx_lt (n := n) hj hrn
      have e2 : (Circuit.wires (plain n q) (List.ofFn (fun i : Fin (n + n * q) => y i))).getD
          (n + q * r + j) false = y (n + q * r + j) :=
        congrFun (W_input (plain n q) (n + n * q) _ hk2) y
      have a1 : r < n + n * q + ((2 * n - 1) * j + r) := by omega
      have a2 : n + q * r + j < n + n * q + ((2 * n - 1) * j + r) := by omega
      simp only [plainGate, hrn, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil, a1, a2, e1, e2]
      simp
    · have hn2 : 2 ≤ n := by omega
      have b2 := ih (r - n + 1) (by omega) (by omega)
      have c2 : (Circuit.wires (plain n q) (List.ofFn (fun i : Fin (n + n * q) => y i))).getD
          (n + n * q + ((2 * n - 1) * j + (r - n + 1))) false =
          (y (r - n + 1) && y (n + q * (r - n + 1) + j)) := by
        have := b2
        simp only [show r - n + 1 < n by omega, ↓reduceIte] at this
        exact this
      have a2 : n + n * q + ((2 * n - 1) * j + (r - n + 1)) < n + n * q + ((2 * n - 1) * j + r) := by omega
      simp only [plainGate, hrn, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil]
      by_cases hre : r = n
      · have hre' : (if r = n then 0 else r - 1) = 0 := by simp [hre]
        have b1 := ih 0 (by omega) (by omega)
        have c1 : (Circuit.wires (plain n q) (List.ofFn (fun i : Fin (n + n * q) => y i))).getD
            (n + n * q + ((2 * n - 1) * j + 0)) false = (y 0 && y (n + q * 0 + j)) := by
          have := b1
          simp only [show 0 < n by omega, ↓reduceIte] at this
          exact this
        have a1 : n + n * q + ((2 * n - 1) * j + 0) < n + n * q + ((2 * n - 1) * j + r) := by omega
        rw [hre']
        simp only [a1, a2, c1, c2, ↓reduceIte]
        subst hre
        simp [List.range_succ]
      · have hre' : (if r = n then 0 else r - 1) = r - 1 := by simp [hre]
        have b1 := ih (r - 1) (by omega) (by omega)
        have c1 : (Circuit.wires (plain n q) (List.ofFn (fun i : Fin (n + n * q) => y i))).getD
            (n + n * q + ((2 * n - 1) * j + (r - 1))) false =
            (List.range (r - n + 1)).any (fun k => y k && y (n + q * k + j)) := by
          have := b1
          simp only [show ¬ (r - 1 < n) by omega, ↓reduceIte] at this
          rw [show r - 1 - n + 2 = r - n + 1 by omega] at this
          exact this
        have a1 : n + n * q + ((2 * n - 1) * j + (r - 1)) < n + n * q + ((2 * n - 1) * j + r) := by omega
        rw [hre']
        simp only [a1, a2, c1, c2, ↓reduceIte]
        rw [show r - n + 2 = (r - n + 1) + 1 by omega, List.range_succ (n := r - n + 1), List.any_append]
        simp

theorem plain_out (n q : ℕ) (hn : 0 < n) (y : ℕ → Bool) (j : ℕ) (hj : j < q) :
    W (plain n q) (n + n * q) (n + n * q + ((2 * n - 1) * j + (2 * n - 2))) y = prod n q j y := by
  rw [plain_val n q y j hj (2 * n - 2) (by omega)]
  by_cases h1 : n = 1
  · subst h1; simp [prod]
  · have : ¬ (2 * n - 2 < n) := by omega
    simp only [this, ↓reduceIte]
    have : 2 * n - 2 - n + 2 = n := by omega
    rw [this]; rfl

theorem plain_not (n q : ℕ) : PEqualNP.NotBracket.notCount (plain n q) = 0 := by
  unfold PEqualNP.NotBracket.notCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro g hg
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hg
  unfold plainGate
  split_ifs <;> simp


theorem old : (∀ (n q : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin q → ℕ), PEqualNP.MetaComplexity.FanInTwo C → (∀ x : Fin (n + n * q) → Bool, ∀ j : Fin q, (C.wires (List.ofFn x)).getD (o j) false = (List.range n).any (fun k => (List.ofFn x).getD k false && (List.ofFn x).getD (n + q * k + j.val) false)) → q * (2 * n - 1) + PEqualNP.NotBracket.notCount C ≤ C.size) ∧ (∀ n q : ℕ, 0 < n → ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin q → ℕ), PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.NotBracket.notCount C = 0 ∧ C.size = q * (2 * n - 1) ∧ ∀ x : Fin (n + n * q) → Bool, ∀ j : Fin q, (C.wires (List.ofFn x)).getD (o j) false = (List.range n).any (fun k => (List.ofFn x).getD k false && (List.ofFn x).getD (n + q * k + j.val) false)) := by
  refine ⟨fun n q C o fan spec => PEqualNP.Outside.L_meta_135920_aux.row_bound n q C o fan spec, ?_⟩
  intro n q hn
  refine ⟨PEqualNP.Outside.L_meta_135920_aux.plain n q,
    fun j => n + n * q + ((2 * n - 1) * j.val + (2 * n - 2)),
    PEqualNP.Outside.L_meta_135920_aux.plain_fan n q, PEqualNP.Outside.L_meta_135920_aux.plain_not n q, ?_, ?_⟩
  · show (List.ofFn _).length = _
    rw [List.length_ofFn]
  · intro x j
    obtain ⟨y, rfl⟩ : ∃ y : ℕ → Bool, x = fun i : Fin (n + n * q) => y i :=
      ⟨fun t : ℕ => if h : t < n + n * q then x ⟨t, h⟩ else false, by funext i; simp⟩
    rw [PEqualNP.Outside.L_meta_135920_aux.spec_rhs n q j.val j.isLt]
    exact PEqualNP.Outside.L_meta_135920_aux.plain_out n q hn y j.val j.isLt

end PEqualNP.Outside.L_meta_135920_aux

theorem PEqualNP.Outside.L_meta_135920 :
∀ n q : Nat,
  let computes := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin q → Nat) =>
    ∀ (x : Fin (n+n*q) → Bool) (j : Fin q),
      (C.wires (List.ofFn x)).getD (o j) false =
        (List.range n).any (fun i =>
          (List.ofFn x).getD i false && (List.ofFn x).getD (n+i*q+j.val) false)
  (∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin q → Nat),
    PEqualNP.MetaComplexity.FanInTwo C → computes C o →
    q*(2*n-1) + PEqualNP.NotBracket.notCount C ≤ C.size) ∧
  (0 < n → ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin q → Nat),
    PEqualNP.MetaComplexity.FanInTwo C ∧ computes C o ∧
    PEqualNP.NotBracket.notCount C = 0 ∧ C.size = q*(2*n-1)) := by
  intro n q computes
  have e : ∀ (i : ℕ) (j : Fin q), n + q * i + j.val = n + i * q + j.val := fun i j => by rw [Nat.mul_comm]
  refine ⟨fun C o fan spec => ?_, fun hn => ?_⟩
  · refine (PEqualNP.Outside.L_meta_135920_aux.old).1 n q C o fan ?_
    intro x j
    have h := spec x j
    simp only [e]
    exact h
  · obtain ⟨C, o, fan, nc, sz, sp⟩ := (PEqualNP.Outside.L_meta_135920_aux.old).2 n q hn
    refine ⟨C, o, fan, ?_, nc, sz⟩
    intro x j
    have h := sp x j
    simp only [e] at h
    exact h
