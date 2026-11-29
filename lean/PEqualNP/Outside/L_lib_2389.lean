import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2389_aux

namespace Co2389Board

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Board (V : Type) := Finset (V × V)

def Valid (E : Board V) (p : Equiv.Perm V) : Prop := ∀ i, (i, p i) ∈ E

noncomputable def matchings (E : Board V) : Finset (Equiv.Perm V) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (Valid E)

noncomputable def gains (E : Board V) : Board V :=
  let pred : V × V → Prop := fun z => z ∉ E ∧ (matchings E).card < (matchings (insert z E)).card
  @Finset.filter _ pred (fun z => Classical.propDecidable (pred z)) Finset.univ

theorem mem_gains_count (E : Board V) (z : V × V) :
    z ∈ gains E ↔ z ∉ E ∧ (matchings E).card < (matchings (insert z E)).card := by
  simp only [gains, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem mem_matches (E : Board V) (p : Equiv.Perm V) :
    p ∈ matchings E ↔ Valid E p := by simp [matchings]

theorem valid_insert (E : Board V) (z : V × V) (p : Equiv.Perm V)
    (hp : Valid E p) : Valid (insert z E) p :=
  fun i => Finset.mem_insert_of_mem (hp i)

theorem mem_gains (E : Board V) (z : V × V) :
    z ∈ gains E ↔ z ∉ E ∧ ∃ p, Valid (insert z E) p ∧ ¬ Valid E p := by
  classical
  have sub : matchings E ⊆ matchings (insert z E) := fun _ h =>
    (mem_matches _ _).mpr (valid_insert E z _ ((mem_matches _ _).mp h))
  rw [mem_gains_count]
  constructor
  · rintro ⟨hz, hc⟩
    obtain ⟨p,hp,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨hz,p,(mem_matches _ _).mp hp, fun hv => hn ((mem_matches _ _).mpr hv)⟩
  · rintro ⟨hz,p,hp,hn⟩
    refine ⟨hz, ?_⟩
    apply lt_of_le_of_ne (Finset.card_le_card sub)
    intro h
    have eq := Finset.eq_of_subset_of_card_le sub h.symm.le
    exact hn ((mem_matches _ _).mp (eq.symm ▸ (mem_matches _ _).mpr hp))

def col (s : Equiv.Perm V) : V × V ≃ V × V := (Equiv.refl V).prodCongr s.symm

def permCol (s : Equiv.Perm V) : Equiv.Perm V ≃ Equiv.Perm V where
  toFun p := p.trans s.symm
  invFun p := p.trans s
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp

def norm (s : Equiv.Perm V) (E : Board V) : Board V := E.map (col s).toEmbedding

@[simp] theorem mem_norm (s : Equiv.Perm V) (E : Board V) (z : V × V) :
    col s z ∈ norm s E ↔ z ∈ E := by simp [norm]

@[simp] theorem norm_insert (s : Equiv.Perm V) (E : Board V) (z : V × V) :
    norm s (insert z E) = insert (col s z) (norm s E) := by simp [norm, Finset.map_insert]

theorem valid_norm (s : Equiv.Perm V) (E : Board V) (p : Equiv.Perm V) :
    Valid E p ↔ Valid (norm s E) (permCol s p) := by
  unfold Valid
  constructor
  · intro h i
    exact (mem_norm s E (i, p i)).mpr (h i)
  · intro h i
    exact (mem_norm s E (i, p i)).mp (h i)

theorem matches_norm_card (s : Equiv.Perm V) (E : Board V) :
    (matchings E).card = (matchings (norm s E)).card := by
  apply Finset.card_bijective (permCol s) (permCol s).bijective
  intro p
  simpa only [mem_matches] using valid_norm s E p

theorem gains_norm_card (s : Equiv.Perm V) (E : Board V) :
    (gains E).card = (gains (norm s E)).card := by
  apply Finset.card_bijective (col s) (col s).bijective
  intro z
  have he : (matchings E).card = (matchings (norm s E)).card := matches_norm_card s E
  have hi : (matchings (insert z E)).card = (matchings (insert (col s z) (norm s E))).card := by
    rw [← norm_insert]
    exact matches_norm_card s _
  simp only [mem_gains_count, mem_norm]
  rw [← he, ← hi]

def diag : Board V := Finset.univ.map ⟨fun i => (i,i), fun _ _ h => congrArg Prod.fst h⟩

@[simp] theorem mem_diag (z : V × V) : z ∈ (diag : Board V) ↔ z.1 = z.2 := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
    exact (congrArg Prod.fst hi).symm.trans (congrArg Prod.snd hi)
  · intro h
    exact Finset.mem_map.mpr ⟨z.1, Finset.mem_univ _, Prod.ext rfl h⟩

@[simp] theorem card_diag : (diag : Board V).card = Fintype.card V := by simp [diag]

theorem diagonal_of_one (E : Board V) (h : (matchings E).card = 1) :
    ∃ s : Equiv.Perm V, diag ⊆ norm s E ∧
      ∀ p : Equiv.Perm V, Valid (norm s E) p → p = Equiv.refl V := by
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h
  have base : s ∈ matchings E := by rw [hs]; exact Finset.mem_singleton_self s
  have ok : Valid (norm s E) (Equiv.refl V) := by
    intro i
    have hi := (mem_norm s E (i,s i)).mpr ((mem_matches _ _).mp base i)
    simpa [col] using hi
  have one : (matchings (norm s E)).card = 1 := (matches_norm_card s E).symm.trans h
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp one
  have eq : Equiv.refl V = q := by
    have pr := (mem_matches _ _).mpr ok
    rw [hq, Finset.mem_singleton] at pr
    exact pr
  refine ⟨s, ?_, ?_⟩
  · intro z hz
    have hz' : z.1 = z.2 := (mem_diag z).mp hz
    have zeq : z = (z.1,z.1) := Prod.ext rfl hz'.symm
    rw [zeq]
    exact ok z.1
  · intro p hp
    have hm := (mem_matches _ _).mpr hp
    rw [hq, Finset.mem_singleton] at hm
    exact hm.trans eq.symm

end Co2389Board

namespace Co2389Reach

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex already reached can close its own path back to the start.
Its permutation fixes all vertices outside the current visited set. -/
private def Prefix (r : V → V → Prop) (start last : V) : Prop :=
  ∃ S : Finset V, last ∈ S ∧ ∀ w ∈ S, ∃ p : Equiv.Perm V,
    p w = start ∧ (∀ i, i ≠ w → r i (p i)) ∧ (∀ i, i ∉ S → p i = i)

private theorem prefix_of_reach (r : V → V → Prop) (diag : ∀ i, r i i) {b a : V}
    (walk : Relation.ReflTransGen r b a) : Prefix r b a := by
  classical
  induction walk with
  | refl =>
    refine ⟨{b}, by simp, ?_⟩
    intro w hw
    obtain rfl := Finset.mem_singleton.mp hw
    exact ⟨Equiv.refl V, rfl, fun i _ => diag i, fun _ _ => rfl⟩
  | @tail x y prior edge ih =>
    obtain ⟨S, hx, data⟩ := ih
    by_cases hy : y ∈ S
    · exact ⟨S, hy, data⟩
    · refine ⟨insert y S, Finset.mem_insert_self _ _, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with eq | old
      · subst w
        obtain ⟨p, px, good, fix⟩ := data x hx
        refine ⟨(Equiv.swap x y).trans p, ?_, ?_, ?_⟩
        · simpa only [Equiv.trans_apply, Equiv.swap_apply_right] using px
        · intro i hiy
          by_cases hix : i = x
          · subst i
            simpa only [Equiv.trans_apply, Equiv.swap_apply_left, fix y hy] using edge
          · simpa only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hix hiy] using good i hix
        · intro i hi
          have hiy : i ≠ y := fun e => hi (Finset.mem_insert.mpr (Or.inl e))
          have hs : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
          have hix : i ≠ x := by
            rintro rfl
            exact hs hx
          simpa only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hix hiy] using fix i hs
      · obtain ⟨p, pw, good, fix⟩ := data w old
        exact ⟨p, pw, good, fun i hi => fix i (fun hiS => hi (Finset.mem_insert_of_mem hiS))⟩

/-- A directed path from b to a closes to a permutation, using a → b at a. -/
theorem perm_of_reach (r : V → V → Prop) (diag : ∀ i, r i i) {b a : V}
    (walk : Relation.ReflTransGen r b a) :
    ∃ p : Equiv.Perm V, p a = b ∧ ∀ i, i ≠ a → r i (p i) := by
  obtain ⟨S, ha, data⟩ := prefix_of_reach r diag walk
  obtain ⟨p, h, good, _⟩ := data a ha
  exact ⟨p, h, good⟩

/-- If a permutation uses only old arcs except at a, its arc a → b closes an old path. -/
theorem reach_of_perm (r : V → V → Prop) {b a : V} (p : Equiv.Perm V)
    (hp : p a = b) (good : ∀ i, i ≠ a → r i (p i)) : Relation.ReflTransGen r b a := by
  classical
  by_contra noPath
  let S : Finset V := Finset.univ.filter (fun i => Relation.ReflTransGen r b i)
  have hb : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  have ha : a ∉ S := fun h => noPath (Finset.mem_filter.mp h).2
  have sub : S.image p ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have reach : Relation.ReflTransGen r b x := (Finset.mem_filter.mp hx).2
    have ne : x ≠ a := fun e => ha (e ▸ hx)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, reach.tail (good x ne)⟩
  have eq : S.image p = S := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ p.injective])
  have hImage : b ∈ S.image p := eq.symm ▸ hb
  obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp hImage
  have hxa : x = a := p.injective (hxb.trans hp.symm)
  exact ha (hxa ▸ hx)

theorem reach_iff_perm (r : V → V → Prop) (diag : ∀ i, r i i) {b a : V} :
    Relation.ReflTransGen r b a ↔ ∃ p : Equiv.Perm V, p a = b ∧ ∀ i, i ≠ a → r i (p i) := by
  constructor
  · exact perm_of_reach r diag
  · rintro ⟨p, h, good⟩
    exact reach_of_perm r p h good

/-- If the identity is the only permitted permutation, directed reachability is antisymmetric. -/
theorem reach_antisymm (r : V → V → Prop) (diag : ∀ i, r i i)
    (unique : ∀ p : Equiv.Perm V, (∀ i, r i (p i)) → p = Equiv.refl V)
    {a b : V} (forth : Relation.ReflTransGen r a b) (back : Relation.ReflTransGen r b a) :
    a = b := by
  have edge_eq {u v : V} (edge : r u v) (rev : Relation.ReflTransGen r v u) : u = v := by
    obtain ⟨p, huv, good⟩ := perm_of_reach r diag rev
    have hp : p = Equiv.refl V := unique p (by
      intro i
      by_cases h : i = u
      · subst i
        simpa only [huv] using edge
      · exact good i h)
    simpa only [hp, Equiv.refl_apply] using huv
  revert back
  induction forth with
  | refl => intro _; rfl
  | @tail x y path edge ih =>
    intro rev
    have eq : x = y := edge_eq edge (rev.trans path)
    exact (ih ((Relation.ReflTransGen.single edge).trans rev)).trans eq

end Co2389Reach

open Relation

namespace Co2389Count

variable {V : Type} [DecidableEq V]

def arc (F : Finset (V × V)) (a b : V) : Prop := (a, b) ∈ F

private theorem edges_of_path (F : Finset (V × V)) {a b : V}
    (h : TransGen (arc F) a b) :
    ∃ e ∈ F, ∃ f ∈ F, e.1 = a ∧ f.2 = b ∧
      (e = f ∨ TransGen (arc F) e.1 f.1) := by
  induction h with
  | @single b step =>
    exact ⟨(a, b), step, (a, b), step, rfl, rfl, Or.inl rfl⟩
  | @tail b c earlier step ih =>
    obtain ⟨e, he, _, _, ha, _, _⟩ := ih
    exact ⟨e, he, (b, c), step, ha, rfl, Or.inr (ha.symm ▸ earlier)⟩

private theorem pair_swap {α : Type} [DecidableEq α] {a b c d : α}
    (h : ({a, b} : Finset α) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hc : c = a ∨ c = b := by
    have h' : c ∈ ({a, b} : Finset α) := h.symm ▸ Finset.mem_insert_self c {d}
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h'
  have hd : d = a ∨ d = b := by
    have h' : d ∈ ({a, b} : Finset α) := h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h'
  have hb : b = c ∨ b = d := by
    have h' : b ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h'
  rcases hc with hca | hcb
  · rcases hd with hda | hdb
    · rcases hb with hbc | hbd
      · exact Or.inl ⟨hca.symm, hbc.trans (hca.trans hda.symm)⟩
      · exact Or.inl ⟨hca.symm, hbd⟩
    · exact Or.inl ⟨hca.symm, hdb.symm⟩
  · rcases hd with hda | hdb
    · exact Or.inr ⟨hda.symm, hcb.symm⟩
    · have ha : a = c ∨ a = d := by
        have h' : a ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self a {b}
        simpa only [Finset.mem_insert, Finset.mem_singleton] using h'
      rcases ha with hac | had
      · exact Or.inr ⟨hac.trans (hcb.trans hdb.symm), hcb.symm⟩
      · exact Or.inr ⟨had, hcb.symm⟩

/-- Acyclic directed paths are determined by their first/last edges for counting:
    reversing their order would produce a cycle. -/
theorem card_le_arcs (F G : Finset (V × V))
    (acyclic : ∀ a, ¬ TransGen (arc F) a a)
    (reach : ∀ z ∈ G, TransGen (arc F) z.2 z.1) :
    G.card ≤ (F.card + 1).choose 2 := by
  classical
  let S := {z // z ∈ G}
  have hpath (z : S) := edges_of_path F (reach z.1 z.2)
  choose first havF last havL start finish order using hpath
  let pack : S → Finset (V × V) := fun z => {first z, last z}
  have ordered : Function.Injective pack := by
    intro z w eq
    apply Subtype.ext
    change ({first z, last z} : Finset (V × V)) = {first w, last w} at eq
    rcases pair_swap eq with ⟨hf, hl⟩ | ⟨hf, hl⟩
    · exact Prod.ext ((finish z).symm.trans ((congrArg Prod.snd hl).trans (finish w)))
        ((start z).symm.trans ((congrArg Prod.fst hf).trans (start w)))
    · have same : first z = last z := by
        rcases order z with hy | hz
        · exact hy
        rcases order w with hy | hw
        · exact hf.trans (hy.symm.trans hl.symm)
        · rw [← hf, ← hl] at hw
          exact (acyclic _ (hz.trans hw)).elim
      have hf' : first z = first w := same.trans hl
      have hl' : last z = last w := same.symm.trans hf
      exact Prod.ext ((finish z).symm.trans ((congrArg Prod.snd hl').trans (finish w)))
        ((start z).symm.trans ((congrArg Prod.fst hf').trans (start w)))
  let U := F.powersetCard 1 ∪ F.powersetCard 2
  have hpack (z : S) : pack z ∈ U := by
    have sub : pack z ⊆ F := by
      intro e he
      change e ∈ ({first z, last z} : Finset (V × V)) at he
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using he : e = first z ∨ e = last z) with he | he
      · exact he.symm ▸ havF z
      · exact he.symm ▸ havL z
    by_cases eq : first z = last z
    · apply Finset.mem_union_left
      apply Finset.mem_powersetCard.mpr
      exact ⟨sub, by simp [pack, eq]⟩
    · apply Finset.mem_union_right
      apply Finset.mem_powersetCard.mpr
      exact ⟨sub, by simp [pack, eq]⟩
  let enc : S → {u // u ∈ U} := fun z => ⟨pack z, hpack z⟩
  have hinj : Function.Injective enc := fun _ _ h => ordered (congrArg Subtype.val h)
  have card := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_coe, Fintype.card_coe] at card
  refine card.trans ?_
  have subcard := Finset.card_union_le (F.powersetCard 1) (F.powersetCard 2)
  simpa [U, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm] using subcard

/-- There is at most one orientation of a comparable unordered pair. -/
theorem card_le_vertices [Fintype V] (F G : Finset (V × V))
    (acyclic : ∀ a, ¬ TransGen (arc F) a a)
    (reach : ∀ z ∈ G, TransGen (arc F) z.2 z.1) :
    G.card ≤ (Fintype.card V).choose 2 := by
  classical
  let U := (Finset.univ : Finset V).powersetCard 2
  have distinct (z : {z // z ∈ G}) : z.1.1 ≠ z.1.2 := by
    intro h
    exact acyclic _ (h ▸ reach z.1 z.2)
  let enc : {z // z ∈ G} → {u // u ∈ U} := fun z =>
    ⟨{z.1.1, z.1.2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [distinct z]⟩⟩
  have hinj : Function.Injective enc := by
    intro z w eq
    apply Subtype.ext
    have he : ({z.1.1, z.1.2} : Finset V) = {w.1.1, w.1.2} := congrArg Subtype.val eq
    rcases pair_swap he with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Prod.ext ha hb
    · have hw := reach w.1 w.2
      rw [← ha, ← hb] at hw
      exact (acyclic _ ((reach z.1 z.2).trans hw)).elim
  have card := Fintype.card_le_of_injective enc hinj
  simpa [U, Fintype.card_coe] using card

end Co2389Count

open Relation Co2389Board

namespace Co2389Upper

variable {V : Type} [Fintype V] [DecidableEq V]

def edge (E : Board V) (a b : V) : Prop := (a,b) ∈ E

theorem gain_path (E : Board V) (hd : diag ⊆ E) (a b : V) :
    (a,b) ∈ gains E ↔ (a,b) ∉ E ∧ ReflTransGen (edge E) b a := by
  classical
  have loop (i : V) : edge E i i := hd ((mem_diag (i,i)).mpr rfl)
  rw [mem_gains]
  constructor
  · rintro ⟨none, p, added, wrong⟩
    obtain ⟨i, missing⟩ := not_forall.mp wrong
    have pair : (i, p i) = (a,b) := (Finset.mem_insert.mp (added i)).resolve_right missing
    have ia : i = a := congrArg Prod.fst pair
    subst i
    refine ⟨none, Co2389Reach.reach_of_perm (edge E) p (congrArg Prod.snd pair) ?_⟩
    intro j ne
    rcases Finset.mem_insert.mp (added j) with eq | old
    · exact (ne (congrArg Prod.fst eq)).elim
    · exact old
  · rintro ⟨none, path⟩
    obtain ⟨p, closing, old⟩ := Co2389Reach.perm_of_reach (edge E) loop path
    refine ⟨none, p, ?_, ?_⟩
    · intro j
      by_cases eq : j = a
      · subst j
        simpa only [closing] using (Finset.mem_insert_self (a,b) E)
      · exact Finset.mem_insert_of_mem (old j eq)
    · intro valid
      exact none (closing ▸ valid a)

private theorem to_offdiag (E : Board V) {a b : V} (h : ReflTransGen (edge E) a b)
    (ab : a ≠ b) : TransGen (Co2389Count.arc (E \ diag)) a b := by
  have pass (u v : V) (arc : edge E u v) : ReflTransGen (Co2389Count.arc (E \ diag)) u v := by
    by_cases equal : u = v
    · subst v; exact .refl
    · exact .single (Finset.mem_sdiff.mpr ⟨arc, fun h' => equal ((mem_diag (u,v)).mp h')⟩)
  have out : ReflTransGen (Co2389Count.arc (E \ diag)) a b := reflTransGen_closed pass a b h
  exact (reflTransGen_iff_eq_or_transGen.mp out).resolve_left (Ne.symm ab)

private theorem no_offdiag_cycle (E : Board V) (hd : diag ⊆ E)
    (unique : ∀ p, Valid E p → p = Equiv.refl V) :
    ∀ a, ¬ TransGen (Co2389Count.arc (E \ diag)) a a := by
  intro a h
  obtain ⟨b, first, rest⟩ := TransGen.head'_iff.mp h
  have hb := Finset.mem_sdiff.mp first
  have rev : ReflTransGen (edge E) b a :=
    ReflTransGen.mono (fun _ _ h' => (Finset.mem_sdiff.mp h').1) b a rest
  have equal := Co2389Reach.reach_antisymm (edge E)
    (fun i => hd ((mem_diag (i,i)).mpr rfl)) unique (.single hb.1) rev
  exact hb.2 ((mem_diag (a,b)).mpr equal)

theorem general {n t : Nat} (E : Board (Fin n)) (he : E.card = n+t)
    (hu : (matchings E).card = 1) : (gains E).card ≤ (min n (t+1)).choose 2 := by
  classical
  obtain ⟨s, hd, unique⟩ := diagonal_of_one E hu
  let B := norm s E
  let F := B \ diag
  have hF : F.card = t := by
    have hn : B.card = n+t := by
      change (E.map (Co2389Board.col s).toEmbedding).card = n+t
      rw [Finset.card_map]
      exact he
    have hb := Finset.card_sdiff_of_subset hd
    change F.card = B.card - (diag : Board (Fin n)).card at hb
    rw [hn, card_diag] at hb
    simpa using hb
  have hpath (z : Fin n × Fin n) (hz : z ∈ gains B) : TransGen (Co2389Count.arc F) z.2 z.1 := by
    have h := (gain_path B hd z.1 z.2).mp hz
    apply to_offdiag B h.2
    intro equal
    exact h.1 (hd ((mem_diag _).mpr equal.symm))
  have irreflexive : ∀ a, ¬ TransGen (Co2389Count.arc F) a a := no_offdiag_cycle B hd unique
  have h₁ := Co2389Count.card_le_vertices F (gains B) irreflexive hpath
  have h₂ := Co2389Count.card_le_arcs F (gains B) irreflexive hpath
  rw [hF] at h₂
  rw [gains_norm_card s E]
  rcases le_total n (t+1) with h | h
  · simpa [min_eq_left h] using h₁
  · simpa [min_eq_right h] using h₂

end Co2389Upper

open Co2389Board Co2389Upper Relation

namespace Co2389Lower

def forward (n : Nat) : Board (Fin n) := Finset.univ.filter (fun z => z.1 < z.2)

theorem mem_forward {n} (z : Fin n × Fin n) : z ∈ forward n ↔ z.1 < z.2 := by
  simp [forward]

private theorem same_pair {n} {a b : Fin n × Fin n} (ha : a.1 < a.2) (hb : b.1 < b.2)
    (h : ({a.1,a.2} : Finset (Fin n)) = {b.1,b.2}) : a = b := by
  have hmin {x y z : Fin n} (hh : x < y) (hz : z ∈ ({x,y} : Finset (Fin n))) : x ≤ z := by
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz : z = x ∨ z = y) with hzx | hzy
    · exact hzx ▸ le_rfl
    · exact hzy ▸ hh.le
  have hmax {x y z : Fin n} (hh : x < y) (hz : z ∈ ({x,y} : Finset (Fin n))) : z ≤ y := by
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz : z = x ∨ z = y) with hzx | hzy
    · exact hzx ▸ hh.le
    · exact hzy ▸ le_rfl
  exact Prod.ext
    (le_antisymm (hmin ha (h.symm ▸ Finset.mem_insert_self b.1 {b.2}))
      (hmin hb (h ▸ Finset.mem_insert_self a.1 {a.2})))
    (le_antisymm (hmax hb (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a.2)))
      (hmax ha (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b.2))))

theorem card_forward (n : Nat) : (forward n).card = n.choose 2 := by
  classical
  let U := (Finset.univ : Finset (Fin n)).powersetCard 2
  have h : (forward n).card = U.card := by
    apply Finset.card_bij (fun z _ => ({z.1,z.2} : Finset (Fin n)))
    · intro z hz
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        simp [ne_of_lt ((mem_forward z).mp hz)]⟩
    · intro a ha b hb h
      exact same_pair ((mem_forward a).mp ha) ((mem_forward b).mp hb) h
    · intro z hz
      obtain ⟨a,b,neq,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hz).2
      rcases lt_or_gt_of_ne neq with lt | gt
      · exact ⟨(a,b),(mem_forward _).mpr lt,rfl⟩
      · refine ⟨(b,a),(mem_forward _).mpr gt,?_⟩
        ext x
        simp [or_comm]
  simpa [U, Finset.card_powersetCard] using h

def stepArc (n k : Nat) (hk : k ≤ n) (i : Fin (k-1)) : Fin n × Fin n :=
  (⟨i.val, by omega⟩,⟨i.val+1, by omega⟩)

def chain (n k : Nat) (hk : k ≤ n) : Board (Fin n) :=
  Finset.univ.map ⟨stepArc n k hk, fun i j h => by
    have hv := congrArg (fun z : Fin n × Fin n => z.1.val) h
    exact Fin.ext hv⟩

@[simp] theorem card_chain (n k : Nat) (hk : k ≤ n) : (chain n k hk).card = k-1 := by
  simp [chain]

theorem chain_sub (n k : Nat) (hk : k ≤ n) : chain n k hk ⊆ forward n := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
  exact (mem_forward _).mpr (Nat.lt_succ_self _)

private theorem chain_path {n k : Nat} (hk : k ≤ n) (E : Board (Fin n))
    (inc : chain n k hk ⊆ E) (i : Fin k) (j : Nat) (hj : j < k) (lt : i.val ≤ j) :
    ReflTransGen (edge E) (Fin.castLE hk i) ⟨j, lt_of_lt_of_le hj hk⟩ := by
  induction j with
  | zero =>
    have eq : Fin.castLE hk i = (⟨0, lt_of_lt_of_le hj hk⟩ : Fin n) := Fin.ext (by
      change i.val = 0
      omega)
    rw [← eq] <;> exact .refl
  | succ j ih =>
    by_cases eq : i.val = j+1
    · have e : Fin.castLE hk i = (⟨j+1, lt_of_lt_of_le hj hk⟩ : Fin n) := Fin.ext eq
      rw [← e] <;> exact .refl
    · have earlier : i.val ≤ j := by omega
      have hj' : j < k := by omega
      refine (ih hj' earlier).tail ?_
      apply inc
      refine Finset.mem_map.mpr ⟨⟨j,by omega⟩, Finset.mem_univ _, ?_⟩
      rfl

private theorem only_id {n : Nat} (F : Board (Fin n)) (up : F ⊆ forward n)
    (p : Equiv.Perm (Fin n)) (h : Valid (diag ∪ F) p) : p = Equiv.refl _ := by
  have monotone (i : Fin n) : i.val ≤ (p i).val := by
    rcases Finset.mem_union.mp (h i) with h₁ | h₂
    · exact le_of_eq (congrArg Fin.val ((mem_diag _).mp h₁))
    · exact le_of_lt ((mem_forward _).mp (up h₂))
  ext i
  change (p i).val = i.val
  refine le_antisymm ?_ (monotone i)
  by_contra hn
  have less : i.val < (p i).val := Nat.lt_of_not_ge hn
  have absurd : (∑ j : Fin n, j.val) < ∑ j : Fin n, (p j).val :=
    Finset.sum_lt_sum (fun j _ => monotone j) ⟨i, Finset.mem_univ _, less⟩
  exact (Nat.lt_irrefl _) ((Equiv.sum_comp p Fin.val) ▸ absurd)

theorem construction {n t : Nat} (allowed : t ≤ n.choose 2) :
    ∃ E : Board (Fin n), E.card = n+t ∧ (matchings E).card = 1 ∧
      (gains E).card = (min n (t+1)).choose 2 := by
  classical
  let k := min n (t+1)
  have hk : k ≤ n := min_le_left _ _
  have ht : k-1 ≤ t := by
    have h := min_le_right n (t+1)
    omega
  obtain ⟨F, cf, ff, fc⟩ := Finset.exists_subsuperset_card_eq
    (chain_sub n k hk) (by simpa using ht) (by simpa only [card_forward] using allowed)
  let E : Board (Fin n) := diag ∪ F
  have hd : diag ⊆ E := Finset.subset_union_left
  have hf : F ⊆ E := Finset.subset_union_right
  have ce : E.card = n+t := by
    have disj : Disjoint (diag : Board (Fin n)) F := Finset.disjoint_left.mpr (by
      intro z hz hF
      exact (ne_of_lt ((mem_forward z).mp (ff hF))) ((mem_diag z).mp hz))
    simpa [E, fc] using Finset.card_union_of_disjoint disj
  have eu : (matchings E).card = 1 := by
    suffices matchings E = {Equiv.refl (Fin n)} by rw [this]; simp
    ext p
    simp only [mem_matches, Finset.mem_singleton]
    constructor
    · exact only_id F ff p
    · rintro rfl i
      exact hd ((mem_diag (i,i)).mpr rfl)
  refine ⟨E,ce,eu,le_antisymm (Co2389Upper.general E ce eu) ?_⟩
  let pack (z : Fin k × Fin k) : Fin n × Fin n := (Fin.castLE hk z.2, Fin.castLE hk z.1)
  have count : (forward k).card ≤ (gains E).card := by
    apply Finset.card_le_card_of_injOn pack
    · intro z hz
      have hlt := (mem_forward z).mp hz
      change pack z ∈ gains E
      apply (gain_path E hd _ _).mpr
      constructor
      · intro he
        have ne : (pack z).2 < (pack z).1 := hlt
        rcases Finset.mem_union.mp he with l | r
        · exact (ne_of_gt ne) ((mem_diag _).mp l)
        · exact (not_lt_of_ge ne.le) ((mem_forward _).mp (ff r))
      · exact chain_path hk E (fun _ h => hf (cf h)) z.1 z.2.val z.2.isLt hlt.le
    · intro a _ b _ h
      exact Prod.ext (Fin.ext (congrArg (fun z : Fin n × Fin n => z.2.val) h))
        (Fin.ext (congrArg (fun z : Fin n × Fin n => z.1.val) h))
  simpa only [card_forward] using count

end Co2389Lower

namespace Co2389Exact

open Co2389Board

noncomputable def deskCount {n : ℕ} (E : Finset (Fin n × Fin n)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => ∀ i, (i, σ i) ∈ E)).card

noncomputable def deskGains {n : ℕ} (E : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let count := fun B : Finset (Fin n × Fin n) =>
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => ∀ i, (i, σ i) ∈ B)).card
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun e => e ∉ E ∧ count E < count (insert e E)))

theorem count_agrees {n : ℕ} (E : Board (Fin n)) : deskCount E = (matchings E).card := by
  unfold deskCount
  congr 1

private theorem insert_agrees {n : ℕ} (E : Board (Fin n)) (e : Fin n × Fin n) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; insert e E) = insert e E := by
  ext x
  simp only [Finset.mem_insert]

theorem gains_agree {n : ℕ} (E : Board (Fin n)) : deskGains E = gains E := by
  ext e
  rw [mem_gains_count]
  simp only [deskGains, Finset.mem_filter, Finset.mem_univ, true_and]
  change (e ∉ E ∧ deskCount E < deskCount
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; insert e E)) ↔ _
  rw [insert_agrees, count_agrees, count_agrees]

end Co2389Exact

end PEqualNP.Outside.L_lib_2389_aux

open PEqualNP.Outside.L_lib_2389_aux in
theorem PEqualNP.Outside.L_lib_2389 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ n t : ℕ, t ≤ n.choose 2 →
    let V := Fin n
    let count := fun E : Finset (V × V) =>
      ((Finset.univ : Finset (Equiv.Perm V)).filter (fun σ => ∀ i, (i, σ i) ∈ E)).card
    let gains := fun E : Finset (V × V) =>
      ((Finset.univ : Finset (V × V)).filter (fun e => e ∉ E ∧ count E < count (insert e E))).card
    let cap := (min n (t+1)).choose 2
    (∀ E : Finset (V × V), E.card = n+t → count E = 1 → gains E ≤ cap) ∧
      ∃ E : Finset (V × V), E.card = n+t ∧ count E = 1 ∧ gains E = cap := by
  dsimp only
  intro n t allowed
  change (∀ E : Finset (Fin n × Fin n), E.card = n+t → Co2389Exact.deskCount E = 1 →
      (Co2389Exact.deskGains E).card ≤ (min n (t+1)).choose 2) ∧
    ∃ E : Finset (Fin n × Fin n), E.card = n+t ∧ Co2389Exact.deskCount E = 1 ∧
      (Co2389Exact.deskGains E).card = (min n (t+1)).choose 2
  simp only [Co2389Exact.count_agrees, Co2389Exact.gains_agree]
  exact ⟨Co2389Upper.general, Co2389Lower.construction allowed⟩
