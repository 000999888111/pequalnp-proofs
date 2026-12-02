import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.V_meta_124102__k15_aux
namespace Unit124102.PriorSeed54
section Live
variable {α : Type} [DecidableEq α]
def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)
theorem build_mono {ops : α → α → Finset α} {goal : α} {k : ℕ} {s t : Finset α}
    (hsub : s ⊆ t) (h : build ops goal k s) : build ops goal k t := by
  induction k generalizing s t with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact Or.inl (ih hsub skip)
    · exact Or.inr ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih (Finset.insert_subset_insert z hsub) tail⟩
def liveChain (ops : α → α → Finset α) (goal : α) : List (α × α × α) → Finset α → Prop
  | [], s => s = {goal}
  | (a, b, z) :: gs, s =>
    a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ z ∈ ops a b ∧ z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ liveChain ops goal gs (insert z rest)
theorem compress_chain {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) :
    ∃ gs : List (α × α × α), gs.length ≤ k ∧ ∃ s ⊆ available, liveChain ops goal gs s := by
  induction k generalizing available with
  | zero =>
    exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨gs, hlen, s, hs, hrun⟩ := ih skip
      exact ⟨gs, Nat.le_succ_of_le hlen, s, hs, hrun⟩
    · obtain ⟨gs, hlen, t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨gs, Nat.le_succ_of_le hlen, t, sub, hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨(a, b, z) :: gs, Nat.succ_le_succ hlen, s, hs,
          by simp [s], by simp [s], hab, hz, fun h => hzout (hs h), rest, rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
theorem chain_to_build {ops : α → α → Finset α} {goal : α} {gs : List (α × α × α)} {s : Finset α}
    (h : liveChain ops goal gs s) : build ops goal gs.length s := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; simp [build, h]
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, hab, hz, _, rest, hs, tail⟩
    refine Or.inr ⟨a, ha, b, hb, hab, z, hz, build_mono ?_ (ih tail)⟩
    intro u hu
    rw [hs]
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))
theorem chain_card {ops : α → α → Finset α} {goal : α} {gs : List (α × α × α)} {s : Finset α}
    (h : liveChain ops goal gs s) : s.card ≤ gs.length + 1 := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨_, _, _, _, hout, rest, rfl, tail⟩
    have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
    have htail := ih tail
    rw [Finset.card_insert_of_notMem hzrest] at htail
    have h₁ := Finset.card_insert_le a (insert b rest)
    have h₂ := Finset.card_insert_le b rest
    simp only [List.length_cons]
    omega
theorem chain_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {gs : List (α × α × α)} {s : Finset α} (h : liveChain ops goal gs s) : ∃ w ∈ s, D w := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, _, hz, _, rest, rfl, tail⟩
    obtain ⟨w, hw, hD⟩ := ih tail
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hops a b w hz hD with h | h
      · exact ⟨a, ha, h⟩
      · exact ⟨b, hb, h⟩
    · exact ⟨w, by simp [hw], hD⟩
theorem swap_two {ops : α → α → Finset α} {goal : α}
    {g₁ g₂ : α × α × α} {gs : List (α × α × α)} {s₀ : Finset α}
    (h : liveChain ops goal (g₁ :: g₂ :: gs) s₀)
    (h1 : g₂.1 ≠ g₁.2.2) (h2 : g₂.2.1 ≠ g₁.2.2) :
    liveChain ops goal (g₂ :: g₁ :: gs) s₀ ∨ build ops goal (gs.length + 1) s₀ := by
  rcases g₁ with ⟨a₁, b₁, z₁⟩
  rcases g₂ with ⟨a₂, b₂, z₂⟩
  rcases h with ⟨ha₁, hb₁, hab₁, hz₁, hout₁, rest₁, hs₀,
                 ha₂, hb₂, hab₂, hz₂, hout₂, rest₂, hs₁, tail⟩
  dsimp only at h1 h2
  have hz₁_r₂ : z₁ ∈ rest₂ := by
    have hm : z₁ ∈ insert a₂ (insert b₂ rest₂) := hs₁ ▸ Finset.mem_insert_self z₁ rest₁
    rcases Finset.mem_insert.mp hm with h | hm
    · exact absurd h.symm h1
    · rcases Finset.mem_insert.mp hm with h | hm
      · exact absurd h.symm h2
      · exact hm
  let core := rest₂.erase z₁
  have hcore_eq : insert z₁ core = rest₂ := Finset.insert_erase hz₁_r₂
  have hz₁_core : z₁ ∉ core := Finset.notMem_erase z₁ rest₂
  have hz₁_r₁ : z₁ ∉ rest₁ := fun hm => hout₁ (hs₀ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have hr₁ : rest₁ = insert a₂ (insert b₂ core) := by
    ext u
    by_cases hu : u = z₁
    · subst hu
      simp [hz₁_r₁, h1.symm, h2.symm, hz₁_core]
    · have hmem : u ∈ insert z₁ rest₁ ↔ u ∈ insert a₂ (insert b₂ (insert z₁ core)) := by
        rw [hcore_eq, hs₁]
      simp [hu] at hmem
      simpa using hmem
  by_cases hz₂_s₀ : z₂ ∈ s₀
  · right
    refine Or.inr ⟨a₁, ha₁, b₁, hb₁, hab₁, z₁, hz₁, build_mono ?_ (chain_to_build tail)⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.mem_insert_of_mem hz₂_s₀
    · rw [← hcore_eq] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_insert_self u s₀
      · rw [hs₀, hr₁]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))))
  · left
    have hs₀' : s₀ = insert a₂ (insert b₂ (insert a₁ (insert b₁ core))) := by
      rw [hs₀, hr₁]
      ext u; simp [or_left_comm]
    have ha₂_s₀ : a₂ ∈ s₀ := by rw [hs₀']; simp
    have hb₂_s₀ : b₂ ∈ s₀ := by rw [hs₀']; simp
    have hz₁_ne_z₂ : z₁ ≠ z₂ := fun heq => hout₂ (heq ▸ Finset.mem_insert_self z₁ rest₁)
    have hs₁' : insert z₂ (insert a₁ (insert b₁ core)) = insert a₁ (insert b₁ (insert z₂ core)) := by
      ext u; simp [or_left_comm]
    have hz₁_out' : z₁ ∉ insert z₂ (insert a₁ (insert b₁ core)) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | hm
      · exact hz₁_ne_z₂ h
      · exact hout₁ (hs₀' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    refine ⟨ha₂_s₀, hb₂_s₀, hab₂, hz₂, hz₂_s₀, insert a₁ (insert b₁ core), hs₀',
            by rw [hs₁']; simp, by rw [hs₁']; simp, hab₁, hz₁, hz₁_out', insert z₂ core, hs₁', ?_⟩
    have hs₂' : insert z₁ (insert z₂ core) = insert z₂ rest₂ := by
      rw [← hcore_eq, Finset.insert_comm]
    simpa only [hs₂'] using tail
def chainOrd (key : α → ℕ) : ℕ → List (α × α × α) → Prop
  | _, [] => True
  | last, (a, b, z) :: gs =>
    (key a = last ∨ key b = last ∨ last ≤ key z) ∧ chainOrd key (key z) gs
def invCount (key : α → ℕ) : List (α × α × α) → ℕ
  | [] => 0
  | g :: gs => (gs.filter (fun h => decide (key h.2.2 < key g.2.2))).length + invCount key gs
theorem invCount_swap_lt (key : α → ℕ) (pre suf : List (α × α × α)) (g₁ g₂ : α × α × α)
    (hlt : key g₂.2.2 < key g₁.2.2) :
    invCount key (pre ++ g₂ :: g₁ :: suf) < invCount key (pre ++ g₁ :: g₂ :: suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, invCount, List.filter_cons]
    have h1 : decide (key g₂.2.2 < key g₁.2.2) = true := decide_eq_true hlt
    have h2 : decide (key g₁.2.2 < key g₂.2.2) = false := decide_eq_false (by omega)
    simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
    omega
  | cons x xs ih =>
    simp only [List.cons_append, invCount]
    have hperm : (xs ++ g₂ :: g₁ :: suf).Perm (xs ++ g₁ :: g₂ :: suf) :=
      List.Perm.append_left xs (List.Perm.swap g₁ g₂ suf)
    have hlen : ((xs ++ g₂ :: g₁ :: suf).filter (fun h => decide (key h.2.2 < key x.2.2))).length =
                ((xs ++ g₁ :: g₂ :: suf).filter (fun h => decide (key h.2.2 < key x.2.2))).length :=
      (hperm.filter _).length_eq
    omega
theorem swap_in_chain {ops : α → α → Finset α} {goal : α}
    (pre : List (α × α × α)) (g₁ g₂ : α × α × α) (suf : List (α × α × α)) {s : Finset α}
    (h : liveChain ops goal (pre ++ g₁ :: g₂ :: suf) s)
    (h1 : g₂.1 ≠ g₁.2.2) (h2 : g₂.2.1 ≠ g₁.2.2) :
    liveChain ops goal (pre ++ g₂ :: g₁ :: suf) s ∨ build ops goal (pre.length + suf.length + 1) s := by
  induction pre generalizing s with
  | nil =>
    simpa using swap_two h h1 h2
  | cons g pre ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, hab, hz, hout, rest, hs, tail⟩
    rcases ih tail with hswap | hshort
    · exact Or.inl ⟨ha, hb, hab, hz, hout, rest, hs, hswap⟩
    · right
      have hlen : ((a, b, z) :: pre).length + suf.length + 1 = (pre.length + suf.length + 1) + 1 := by
        simp; omega
      rw [hlen]
      refine Or.inr ⟨a, ha, b, hb, hab, z, hz, build_mono ?_ hshort⟩
      intro u hu
      rw [hs]
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))
omit [DecidableEq α] in
theorem find_violation (key : α → ℕ) (last : ℕ) (gs : List (α × α × α))
    (hstart : ∀ g gs', gs = g :: gs' → key g.1 = last ∨ key g.2.1 = last ∨ last ≤ key g.2.2) :
    chainOrd key last gs ∨
    ∃ pre g₁ g₂ suf, gs = pre ++ g₁ :: g₂ :: suf ∧
      key g₂.1 ≠ key g₁.2.2 ∧ key g₂.2.1 ≠ key g₁.2.2 ∧ key g₂.2.2 < key g₁.2.2 := by
  induction gs generalizing last with
  | nil => exact Or.inl trivial
  | cons g₁ rest ih =>
    have hg₁ := hstart g₁ rest rfl
    cases rest with
    | nil => exact Or.inl ⟨hg₁, trivial⟩
    | cons g₂ suf =>
      by_cases hok : key g₂.1 = key g₁.2.2 ∨ key g₂.2.1 = key g₁.2.2 ∨ key g₁.2.2 ≤ key g₂.2.2
      · rcases ih (key g₁.2.2) (fun g gs' heq => by cases heq; exact hok) with hord | ⟨pre, a, b, s', heq, h1, h2, hlt⟩
        · exact Or.inl ⟨hg₁, hord⟩
        · exact Or.inr ⟨g₁ :: pre, a, b, s', by simp [heq], h1, h2, hlt⟩
      · push_neg at hok
        exact Or.inr ⟨[], g₁, g₂, suf, rfl, hok.1, hok.2.1, hok.2.2⟩
theorem normalize_aux {ops : α → α → Finset α} {goal : α} (key : α → ℕ) (av : Finset α) :
    ∀ (m inv : ℕ) (gs : List (α × α × α)) (s : Finset α),
      gs.length ≤ m → invCount key gs ≤ inv → s ⊆ av → liveChain ops goal gs s →
      ∃ gs' : List (α × α × α), gs'.length ≤ m ∧ chainOrd key 0 gs' ∧
        ∃ s' ⊆ av, liveChain ops goal gs' s' := by
  intro m
  induction m with
  | zero =>
    intro inv gs s hlen _ hsub hrun
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    exact ⟨[], Nat.le_refl 0, trivial, s, hsub, hrun⟩
  | succ m ihm =>
    intro inv
    induction inv with
    | zero =>
      intro gs s hlen hinv hsub hrun
      rcases find_violation key 0 gs (fun _ _ _ => Or.inr (Or.inr (Nat.zero_le _))) with
        hord | ⟨pre, g₁, g₂, suf, rfl, h1, h2, hlt⟩
      · exact ⟨gs, hlen, hord, s, hsub, hrun⟩
      · exfalso
        have hpos : 0 < invCount key (pre ++ g₁ :: g₂ :: suf) :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) (invCount_swap_lt key pre suf g₁ g₂ hlt)
        omega
    | succ inv ihi =>
      intro gs s hlen hinv hsub hrun
      rcases find_violation key 0 gs (fun _ _ _ => Or.inr (Or.inr (Nat.zero_le _))) with
        hord | ⟨pre, g₁, g₂, suf, rfl, h1, h2, hlt⟩
      · exact ⟨gs, hlen, hord, s, hsub, hrun⟩
      · have hne1 : g₂.1 ≠ g₁.2.2 := fun heq => h1 (congrArg key heq)
        have hne2 : g₂.2.1 ≠ g₁.2.2 := fun heq => h2 (congrArg key heq)
        rcases swap_in_chain pre g₁ g₂ suf hrun hne1 hne2 with hswap | hshort
        · have hlt' := invCount_swap_lt key pre suf g₁ g₂ hlt
          have hlen' : (pre ++ g₂ :: g₁ :: suf).length ≤ m + 1 := by
            simp only [List.length_append, List.length_cons] at hlen ⊢; omega
          exact ihi (pre ++ g₂ :: g₁ :: suf) s hlen' (by omega) hsub hswap
        · have hbm : build ops goal m av := by
            have hle : pre.length + suf.length + 1 ≤ m := by
              simp only [List.length_append, List.length_cons] at hlen; omega
            have hb1 : build ops goal (pre.length + suf.length + 1) av := build_mono hsub hshort
            clear hshort hsub hrun hlen ihm ihi hinv h1 h2 hlt hne1 hne2
            induction hle with
            | refl => exact hb1
            | step _ ih => exact Or.inl ih
          obtain ⟨gs', hlen', s', hsub', hrun'⟩ := compress_chain hbm
          obtain ⟨gs'', hlen'', hord'', s'', hsub'', hrun''⟩ :=
            ihm (invCount key gs') gs' s' hlen' (Nat.le_refl _) hsub' hrun'
          exact ⟨gs'', Nat.le_succ_of_le hlen'', hord'', s'', hsub'', hrun''⟩
theorem normalize_build {ops : α → α → Finset α} {goal : α} (key : α → ℕ)
    {k : ℕ} {av : Finset α} (h : build ops goal k av) :
    ∃ gs : List (α × α × α), gs.length ≤ k ∧ chainOrd key 0 gs ∧
      ∃ s ⊆ av, liveChain ops goal gs s := by
  obtain ⟨gs, hlen, s, hsub, hrun⟩ := compress_chain h
  exact normalize_aux key av k (invCount key gs) gs s hlen (Nat.le_refl _) hsub hrun
end Live
end Unit124102.PriorSeed54
namespace Unit124102.Prior6337
open Unit124102.PriorSeed54 (build build_mono liveChain compress_chain chain_to_build chain_card chain_separates swap_two chainOrd invCount invCount_swap_lt swap_in_chain find_violation normalize_aux normalize_build)
abbrev W := BitVec 62
def ops (x y : W) : List W := [x &&& y, x ||| y].filter (fun z => z != 0 && z != BitVec.allOnes 62)
def sep (x : W) : BitVec 31 := ((x >>> 31) &&& ~~~x).setWidth 31
def cuts (ws : List W) : BitVec 31 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 31) ++ (0 : BitVec 31)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))
def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))
def rawInputs : List W :=
  [0x20183a8c01200099, 0x465c07080409840, 0x1b82050302122204, 0x0, 0x105801e120800100, 0x5a20010c92c0099, 0x2a000e0a04409c60, 0x5f00412136206]
def inputs : List W := rawInputs.erase 0
theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)
theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))
abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset
def differs (i : Fin 31) (w : W) : Prop :=
  w.getLsbD (31 + i.val) = true ∧ w.getLsbD i.val = false
theorem ops_differs (i : Fin 31) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (31 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (31 + i.val) <;> cases b.getLsbD i.val <;> simp
theorem goal_differs : ∀ i : Fin 31, differs i goal := by
  unfold differs
  decide
theorem cuts_spec (ws : List W) (i : Fin 31) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 62 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]
theorem cuts_full {gs : List (W × W × W)} {ws : List W} (h : liveChain basicOps goal gs ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := chain_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 31)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit
theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]
def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]
theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind
theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 62 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))
private def bit (k : Fin 62) (z : W) : Bool := z[k.val]
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 62) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]
private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]
private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩
private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 62, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 62 ∨ u ∈ available
theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 62 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 62 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 62 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · by_cases h0 : x &&& y = 0
      · exact .inl h0
      · by_cases h1 : x &&& y = BitVec.allOnes 62
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by
            simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons,
              List.not_mem_nil, or_false, Bool.and_eq_true, bne_iff_ne]
            exact ⟨by simp, h0, h1⟩⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · by_cases h0 : x ||| y = 0
      · exact .inl h0
      · by_cases h1 : x ||| y = BitVec.allOnes 62
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by
            simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons,
              List.not_mem_nil, or_false, Bool.and_eq_true, bne_iff_ne]
            exact ⟨by simp, h0, h1⟩⟩))
private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 62) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 62 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all
def dispatch (extra last : ℕ) (next : ℕ → ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    if w == a || w == b || r.elem w || (a.toNat != last && b.toNat != last && w.toNat < last) then false
    else
      let v := sep w ||| base
      let wn := w.toNat
      ((v == -1) && next extra wn (w :: r)) ||
      ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) wn (w :: a :: r)) ||
                         ((v ||| sep b == -1) && next (extra - 1) wn (w :: b :: r)))) ||
      ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) wn (w :: a :: b :: r))
def optimized : ℕ → ℕ → ℕ → List W → Bool
  | 0, _, _, ws => ws == [goal]
  | 1, _, _, [a] => a == goal
  | 1, _, _, [a, b] => (a &&& b == goal) || (a ||| b == goal)
  | 1, _, _, _ => false
  | 2, _, _, [a] => a == goal
  | 2, _, _, [a, b] => a == goal || b == goal || (a &&& b == goal) || (a ||| b == goal)
  | 2, _, _, [a, b, c] =>
    (a &&& b &&& c == goal) || (a ||| b ||| c == goal) ||
    ((a &&& b) ||| c == goal) || ((a ||| b) &&& c == goal) ||
    ((a &&& c) ||| b == goal) || ((a ||| c) &&& b == goal) ||
    ((b &&& c) ||| a == goal) || ((b ||| c) &&& a == goal)
  | 2, _, _, _ => false
  | k + 3, extra, last, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra last (optimized (k + 2)) a b r)
theorem dispatch_complete {k extra last : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hna : z ≠ a) (hnb : z ≠ b) (hnr : z ∉ r)
    (hord : a.toNat = last ∨ b.toNat = last ∨ last ≤ z.toNat)
    (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) z.toNat (z :: kept) = true) :
    dispatch extra last next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  have hordb : (a.toNat != last && b.toNat != last && decide (z.toNat < last)) = false := by
    rcases hord with h | h | h
    · simp [h]
    · simp [h]
    · have : ¬ (z.toNat < last) := by omega
      simp [this]
  have hcond : (z == a || z == b || r.elem z || (a.toNat != last && b.toNat != last && decide (z.toNat < last))) = false := by
    simp [hna, hnb, hnr, hordb]
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩
theorem chain_one_pair {a b : W} {gs : List (W × W × W)}
    (h : liveChain basicOps goal gs {a, b}) (hab : a ≠ b) (hlen : gs.length ≤ 1) :
    goal ∈ basicOps a b := by
  cases gs with
  | nil =>
    change ({a, b} : Finset W) = {goal} at h
    have hc := congrArg Finset.card h
    rw [Finset.card_pair hab, Finset.card_singleton] at hc
    omega
  | cons g gs' =>
    cases gs' with
    | cons => simp at hlen
    | nil =>
      rcases g with ⟨x, y, z⟩
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      change insert z rest = {goal} at tail
      have hzg : z = goal := Finset.mem_singleton.mp (tail ▸ Finset.mem_insert_self z rest)
      have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hzg ▸ hz
      · rw [ops_swap]; exact hzg ▸ hz
theorem optimized_one {ws : List W} {extra last : ℕ} {gs : List (W × W × W)}
    (hn : ws.Nodup) (hlen : gs.length ≤ 1) (h : liveChain basicOps goal gs ws.toFinset) :
    optimized 1 extra last ws = true := by
  have hc := chain_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  match ws, hn, hc, h with
  | [], _, _, h =>
    cases gs with
    | nil => change ∅ = {goal} at h; simp at h
    | cons g _ => rcases g with ⟨a, _, _⟩; exact absurd h.1 (by simp)
  | [a], hn, _, h =>
    cases gs with
    | nil =>
      have : a = goal := by
        have hm : a ∈ ({goal} : Finset W) := h ▸ Finset.mem_singleton_self a
        exact Finset.mem_singleton.mp hm
      simp [optimized, this]
    | cons g _ =>
      rcases g with ⟨x, y, _⟩
      rcases h with ⟨hx, hy, hxy, _⟩
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
  | [a, b], hn, _, h =>
    have hab : a ≠ b := (List.nodup_cons.mp hn).1 ∘ List.mem_singleton.mpr
    have hset : ([a, b] : List W).toFinset = {a, b} := by simp
    rw [hset] at h
    have hzg := chain_one_pair h hab hlen
    simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hzg
    simp only [optimized, Bool.or_eq_true, beq_iff_eq]
    exact hzg.1.imp Eq.symm Eq.symm
  | _ :: _ :: _ :: _, _, hc, _ => simp at hc; omega
theorem abs_ops {a b z : W} (hz : z ∈ basicOps a b) (w : W) (hw : w ∈ basicOps z a ∨ w ∈ basicOps z b) :
    w = a ∨ w = b ∨ w = (a &&& b) ∨ w = (a ||| b) := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz hw
  rcases hz.1 with rfl | rfl <;> rcases hw with (⟨rfl | rfl, _⟩) | (⟨rfl | rfl, _⟩)
  · right; right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; right; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; right; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
theorem optimized_two {ws : List W} {extra last : ℕ} {gs : List (W × W × W)}
    (hn : ws.Nodup) (hlen : gs.length ≤ 2) (h : liveChain basicOps goal gs ws.toFinset) :
    optimized 2 extra last ws = true := by
  have hc := chain_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  match ws, hn, hc, h with
  | [], _, _, h =>
    cases gs with
    | nil => change ∅ = {goal} at h; simp at h
    | cons g _ => rcases g with ⟨a, _, _⟩; exact absurd h.1 (by simp)
  | [a], hn, _, h =>
    cases gs with
    | nil =>
      have : a = goal := Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self a)
      simp [optimized, this]
    | cons g _ =>
      rcases g with ⟨x, y, _⟩
      rcases h with ⟨hx, hy, hxy, _⟩
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
  | [a, b], hn, _, h =>
    have hab : a ≠ b := (List.nodup_cons.mp hn).1 ∘ List.mem_singleton.mpr
    have hset : ([a, b] : List W).toFinset = {a, b} := by simp
    rw [hset] at h
    cases gs with
    | nil =>
      change ({a, b} : Finset W) = {goal} at h
      have hcard := congrArg Finset.card h
      rw [Finset.card_pair hab, Finset.card_singleton] at hcard
      omega
    | cons g gs' =>
      rcases g with ⟨x, y, z⟩
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      have hz_ab : z ∈ basicOps a b := by
        rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hz
        · rw [ops_swap]; exact hz
      cases gs' with
      | nil =>
        change insert z rest = {goal} at tail
        have hzg : z = goal := Finset.mem_singleton.mp (tail ▸ Finset.mem_insert_self z rest)
        have hmem : goal ∈ basicOps a b := hzg ▸ hz_ab
        simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [optimized, Bool.or_eq_true, beq_iff_eq]
        rcases hmem.1 with h1 | h2
        · left; right; exact h1.symm
        · right; exact h2.symm
      | cons g2 gs'' =>
        cases gs'' with
        | cons => simp at hlen
        | nil =>
          have hsub : rest ⊆ {a, b} := by
            intro u hu; rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
          have hcard2 := chain_card tail
          have hzrest : z ∉ rest := fun hm => hout (hsub hm)
          rw [Finset.card_insert_of_notMem hzrest] at hcard2
          simp only [List.length_singleton] at hcard2
          have hrest1 : rest.card = 1 := by
            by_cases he : rest = ∅
            · subst he
              rcases g2 with ⟨u, v, _⟩
              rcases tail with ⟨hu, hv, huv, _⟩
              simp at hu hv
              exact absurd (hu.trans hv.symm) huv
            · have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he); omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrest1
          rw [hw] at tail hsub
          have hw_ab : w = a ∨ w = b := by
            have := hsub (Finset.mem_singleton_self w); simpa using this
          have hzw : z ≠ w := fun heq => hout (heq ▸ hsub (Finset.mem_singleton_self w))
          have hzg := chain_one_pair (by simpa [insert_empty_eq] using tail) hzw (by simp)
          have hres := abs_ops hz_ab goal (hw_ab.elim (fun h => .inl (h ▸ hzg)) (fun h => .inr (h ▸ hzg)))
          simp only [optimized, Bool.or_eq_true, beq_iff_eq]
          rcases hres with h1 | h2 | h3 | h4
          · left; left; left; exact h1.symm
          · left; left; right; exact h2.symm
          · left; right; exact h3.symm
          · right; exact h4.symm
  | [a, b, c], hn, _, h =>
    have hnd1 := List.nodup_cons.mp hn
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hab : a ≠ b := fun heq => hnd1.1 (by simp [heq])
    have hac : a ≠ c := fun heq => hnd1.1 (by simp [heq])
    have hbc : b ≠ c := fun heq => hnd2.1 (by simp [heq])
    have hlen2 : gs.length = 2 := by
      have hc' := chain_card h
      rw [List.toFinset_card_of_nodup hn] at hc'
      simp at hc'; omega
    match gs, hlen2, h with
    | [(x, y, z), g2], _, h =>
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      have hcard2 := chain_card tail
      have hzrest : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      rw [Finset.card_insert_of_notMem hzrest] at hcard2
      simp only [List.length_singleton] at hcard2
      have hset3 : ([a, b, c] : List W).toFinset = {a, b, c} := by simp
      rw [hset3] at hs hx hy hout
      have hcard3 : ({a, b, c} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      have hrest1 : rest.card = 1 := by
        have h1 := Finset.card_insert_le x (insert y rest)
        have h2 := Finset.card_insert_le y rest
        rw [← hs, hcard3] at h1
        omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrest1
      rw [hw] at hs tail
      have hzw : z ≠ w := fun heq => hout (hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (heq ▸ Finset.mem_singleton_self w)))
      have hzg := chain_one_pair (by simpa [insert_empty_eq] using tail) hzw (by simp)
      have htri : (z ∈ basicOps a b ∧ w = c) ∨ (z ∈ basicOps a c ∧ w = b) ∨ (z ∈ basicOps b c ∧ w = a) := by
        have hwx : w ≠ x := by
          intro heq; subst heq
          have : (insert w (insert y ({w} : Finset W))).card ≤ 2 := by
            rw [Finset.insert_comm, show insert w ({w} : Finset W) = {w} by simp]
            exact Finset.card_insert_le y {w}
          rw [← hs, hcard3] at this; omega
        have hwy : w ≠ y := by
          intro heq; subst heq
          have : (insert x (insert w ({w} : Finset W))).card ≤ 2 := by
            rw [show insert w ({w} : Finset W) = {w} by simp]
            exact Finset.card_insert_le x {w}
          rw [← hs, hcard3] at this; omega
        have hwm : w ∈ ({a, b, c} : Finset W) := hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hwm
        rcases hwm with rfl | rfl | rfl
        · rcases hx with rfl | rfl | rfl
          · exact absurd rfl hwx
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hwy
            · exact absurd rfl hxy
            · exact .inr (.inr ⟨hz, rfl⟩)
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hwy
            · exact .inr (.inr ⟨ops_swap _ _ ▸ hz, rfl⟩)
            · exact absurd rfl hxy
        · rcases hx with rfl | rfl | rfl
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact absurd rfl hwy
            · exact .inr (.inl ⟨hz, rfl⟩)
          · exact absurd rfl hwx
          · rcases hy with rfl | rfl | rfl
            · exact .inr (.inl ⟨ops_swap _ _ ▸ hz, rfl⟩)
            · exact absurd rfl hwy
            · exact absurd rfl hxy
        · rcases hx with rfl | rfl | rfl
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact .inl ⟨hz, rfl⟩
            · exact absurd rfl hwy
          · rcases hy with rfl | rfl | rfl
            · exact .inl ⟨ops_swap _ _ ▸ hz, rfl⟩
            · exact absurd rfl hxy
            · exact absurd rfl hwy
          · exact absurd rfl hwx
      simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at htri hzg
      simp only [optimized, Bool.or_eq_true, beq_iff_eq]
      rcases htri with ⟨⟨hz1 | hz1, _⟩, rfl⟩ | ⟨⟨hz1 | hz1, _⟩, rfl⟩ | ⟨⟨hz1 | hz1, _⟩, rfl⟩ <;>
        (subst hz1; rcases hzg.1 with hzg | hzg)
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl hzg.symm))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inr hzg.symm)))))
      · exact .inl (.inl (.inl (.inl (.inr hzg.symm))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hzg.symm))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inl (.inl (.inr hzg.symm)))
      · exact .inl (.inl (.inr hzg.symm))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inr hzg.symm)
      · exact .inr hzg.symm
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (by rw [hzg]; ac_rfl)))))))
  | _ :: _ :: _ :: _ :: _, _, hc, _ => simp at hc; omega
theorem optimized_complete (n : ℕ) (ws : List W) (extra last : ℕ) (gs : List (W × W × W))
    (hn : ws.Nodup) (hlen : gs.length ≤ n)
    (room : extra + ws.length = n + 1)
    (hord : chainOrd BitVec.toNat last gs)
    (h : liveChain basicOps goal gs ws.toFinset) :
    optimized n extra last ws = true := by
  induction n generalizing ws extra last gs with
  | zero =>
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    simp [optimized, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact optimized_one hn hlen h
    | succ m =>
      cases m with
      | zero => exact optimized_two hn hlen h
      | succ p =>
        cases gs with
        | nil => simp [optimized, singleton_list hn h]
        | cons g gs' =>
          rcases g with ⟨a, b, z⟩
          rcases h with ⟨ha, hb, hab, hz, hout, needed, hs, tail⟩
          rcases hord with ⟨hg_ord, hgs_ord⟩
          obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
          have go {a b : W} (perm : ws.Perm (a :: b :: r))
              (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b)
              (hord' : a.toNat = last ∨ b.toNat = last ∨ last ≤ z.toNat) :
              dispatch extra last (optimized (p + 2)) a b r = true := by
            obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
            have hzws : z ∉ a :: b :: r := fun hu => hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hu))
            have hna : z ≠ a := fun h => hzws (h ▸ List.mem_cons_self)
            have hnb : z ≠ b := fun h => hzws (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
            have hnr : z ∉ r := fun h => hzws (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
            have hznew : z ∉ kept := by
              intro hu
              apply hout
              rw [hset]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
            have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
            have hl : liveChain basicOps goal gs' (z :: kept).toFinset := by
              simpa [hfin] using tail
            have hlen' : gs'.length ≤ p + 2 := by simp at hlen; omega
            have hc := chain_card hl
            rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
            have len := perm.length_eq
            simp only [List.length_cons] at len
            apply dispatch_complete (k := p + 2) (extra := extra) (last := last) (optimized (p + 2))
              hop hna hnb hnr hord' hk (by omega) (by omega) (cuts_full hl)
            apply ih _ _ _ gs' hnd hlen' _ hgs_ord hl
            simp; omega
          simp only [optimized, Bool.or_eq_true, List.any_eq_true]
          right
          rcases hm with direct | swap
          · exact ⟨(a, b, r), direct, go hp hs hz hg_ord⟩
          · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm])
              (ops_swap a b ▸ hz) (by rcases hg_ord with h | h | h; exact .inr (.inl h); exact .inl h; exact .inr (.inr h))⟩
def A : Fin 4 → Fin 4 → Bool := fun u v : Fin 4 => (1981 : ℕ).testBit (4 * u.val + v.val)
def posL : List (Fin 4 × Fin 4) := [(1, 1), (2, 0), (2, 2), (0, 3), (0, 2), (1, 1), (1, 0), (1, 0), (0, 0), (2, 0), (0, 2), (2, 2), (0, 2), (0, 3), (0, 3), (1, 3), (1, 3), (1, 3), (2, 1), (1, 3), (0, 0), (0, 0), (1, 1), (1, 0), (2, 1), (2, 1), (2, 2), (1, 1), (2, 2), (2, 0), (0, 2)]
def negL : List (Fin 4 × Fin 4) := [(0, 1), (3, 3), (2, 3), (0, 1), (0, 1), (3, 2), (1, 2), (0, 1), (3, 0), (2, 3), (3, 2), (1, 2), (1, 2), (2, 3), (3, 3), (1, 2), (3, 3), (2, 3), (3, 1), (3, 1), (2, 3), (0, 1), (1, 2), (3, 0), (0, 1), (2, 3), (3, 2), (3, 1), (3, 3), (3, 0), (3, 1)]
def samp (k : Fin 62) : Fin 4 × Fin 4 :=
  if k.val < 31 then negL.getD k.val (0, 0) else posL.getD (k.val - 31) (0, 0)
def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    evalWires (gs ++ [g]) x = evalWires gs x ++ [g.op.eval (g.inputs.map fun i => (evalWires gs x).getD i false)] := by
  simp [evalWires, List.foldl_append]
theorem W_length (gs : List Gate) (x : List Bool) : (evalWires gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [evalWires]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega
theorem getD_snoc {α : Type} (l : List α) (a d : α) (t : ℕ) :
    (l ++ [a]).getD t d =
      if t < l.length then l.getD t d else if t = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : t < l.length
  · rw [if_pos h1, List.getElem?_append_left h1]
  · rw [if_neg h1, List.getElem?_append_right (by omega)]
    by_cases h2 : t = l.length
    · subst h2; simp
    · rw [if_neg h2]
      have : t - l.length ≠ 0 := by omega
      simp [List.getElem?_cons, this]
def Le (x y : List Bool) : Prop := ∀ i, x.getD i false = true → y.getD i false = true
theorem eval_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (w w' : List Bool)
    (h : ∀ i ∈ g.inputs, w.getD i false = true → w'.getD i false = true)
    (he : g.op.eval (g.inputs.map fun i => w.getD i false) = true) :
    g.op.eval (g.inputs.map fun i => w'.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] at he ⊢ <;> simp [GateOp.eval] at he ⊢
  · intro i hi; exact h i hi (he i hi)
  · obtain ⟨i, hi, hv⟩ := he; exact ⟨i, hi, h i hi hv⟩
theorem W_mono (gs : List Gate) (hm : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (hl : x.length = y.length) (hxy : Le x y) : Le (evalWires gs x) (evalWires gs y) := by
  induction gs using List.reverseRecOn with
  | nil => simpa [evalWires] using hxy
  | append_singleton gs g ih =>
    have ih := ih (fun g' hg' => hm g' (by simp [hg']))
    intro t ht
    have hlen : (evalWires gs x).length = (evalWires gs y).length := by simp [W_length, hl]
    rw [W_snoc, getD_snoc] at ht ⊢
    rw [← hlen]
    by_cases h1 : t < (evalWires gs x).length
    · rw [if_pos h1] at ht ⊢; exact ih t ht
    · rw [if_neg h1] at ht ⊢
      by_cases h2 : t = (evalWires gs x).length
      · rw [if_pos h2] at ht ⊢
        exact eval_mono g (hm g (by simp)) _ _ (fun i _ => ih i) ht
      · rw [if_neg h2] at ht; simp at ht
theorem goal_rows : ∀ k : Fin 62, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel
theorem positive_rows : ∀ k : Fin 62, bit k goal = true →
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel
theorem input_lengths : ∀ k : Fin 62,
    (rawInputs.map (bit k)).length = (PEqualNP.Represents.oneEach (samp k).1 (samp k).2).length := by
  decide +kernel
theorem input_le : ∀ k : Fin 62, ∀ i : Fin 8, (rawInputs.map (bit k)).getD i.val false = true →
    (PEqualNP.Represents.oneEach (samp k).1 (samp k).2).getD i.val false = true := by
  decide +kernel
theorem rows_eval (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C)
    (k : Fin 62) : (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  have correct := hr (samp k).1 (samp k).2
  by_cases pos : bit k goal = true
  · rw [positive_rows k pos, goal_rows]
    exact correct
  · have subset : Le (rawInputs.map (bit k)) (PEqualNP.Represents.oneEach (samp k).1 (samp k).2) := by
      intro i hi
      by_cases h : i < 8
      · exact input_le k ⟨i,h⟩ hi
      · have len : (rawInputs.map (bit k)).length = 8 := by simp [rawInputs]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
        contradiction
    have mono := W_mono C.gates (fun g h => (hg g h).1) _ _ (input_lengths k) subset C.output
    cases out : (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false with
    | false => exact (Bool.eq_false_iff.mpr pos).symm
    | true =>
      have h := mono out
      change (C.eval (PEqualNP.Represents.oneEach (samp k).1 (samp k).2)) = true at h
      exact False.elim (pos ((goal_rows k).trans (correct.symm.trans h)))
theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  by_cases hz : u = 0
  · exact .inl hz
  · exact .inr (.inr (List.mem_toFinset.mpr ((List.mem_erase_of_ne hz).mpr hu)))
theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (rows_eval C hg hr)
theorem inputs_nodup : inputs.Nodup := by decide +kernel
def usable (S : Finset W) (x : W) : Prop := x = 0 ∨ x = BitVec.allOnes 62 ∨ x ∈ S
theorem rawOp_iff (a b z : W) : z ∈ basicOps a b ↔
    (z = a &&& b ∨ z = a ||| b) ∧ z ≠ 0 ∧ z ≠ BitVec.allOnes 62 := by
  simp [basicOps, ops]
theorem imageOp (t : Finset W) (a b z : W) (ha : usable t a) (hb : usable t b)
    (hz : z = a &&& b ∨ z = a ||| b) :
    usable t z ∨ (a ∈ t ∧ b ∈ t ∧ a ≠ b ∧ z ∈ basicOps a b) := by
  by_cases done_ : usable t z
  · exact Or.inl done_
  right
  have am : a ∈ t := by
    rcases ha with e | e | v
    · subst a; rcases hz with rfl | rfl <;> simp_all [usable]
    · subst a
      rcases hz with rfl | rfl
      · rw [BitVec.allOnes_and] at done_
        exact False.elim (done_ hb)
      · rw [BitVec.allOnes_or] at done_
        exact False.elim (done_ (.inr (.inl rfl)))
    · exact v
  have bm : b ∈ t := by
    rcases hb with e | e | v
    · subst b; rcases hz with rfl | rfl <;> simp_all [usable]
    · subst b
      rcases hz with rfl | rfl
      · rw [BitVec.and_allOnes] at done_
        exact False.elim (done_ ha)
      · rw [BitVec.or_allOnes] at done_
        exact False.elim (done_ (.inr (.inl rfl)))
    · exact v
  refine ⟨am,bm,?_, (rawOp_iff a b z).mpr ⟨hz, fun h => done_ (.inl h),
    fun h => done_ (.inr (.inl h))⟩⟩
  rintro rfl
  rcases hz with rfl | rfl <;> simp_all [usable]
theorem transportBuild (f : W → W)
    (fand : ∀ a b, f (a &&& b) = f a &&& f b) (for_ : ∀ a b, f (a ||| b) = f a ||| f b)
    (fg : f goal = goal) (k : Nat) (s t : Finset W)
    (map_ : ∀ x ∈ s, usable t (f x)) (h : build basicOps goal k s) :
    build basicOps goal k t := by
  induction k generalizing s t with
  | zero =>
    have v := map_ goal h
    rw [fg] at v
    rcases v with impossible | impossible | v
    · exact False.elim ((by decide : goal ≠ 0) impossible)
    · exact False.elim ((by decide : goal ≠ BitVec.allOnes 62) impossible)
    · exact v
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,_,z,hz,tail⟩
    · exact Or.inl (ih s t map_ skip)
    have im : f z = f a &&& f b ∨ f z = f a ||| f b := by
      rcases ((rawOp_iff a b z).mp hz).1 with rfl | rfl
      · exact Or.inl (fand a b)
      · exact Or.inr (for_ a b)
    rcases imageOp t _ _ _ (map_ a ha) (map_ b hb) im with known | ⟨hma,hmb,hne,hgate⟩
    · apply Or.inl
      apply ih _ t _ tail
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact known
      · exact map_ x h
    · refine Or.inr ⟨f a,hma,f b,hmb,hne,f z,hgate,ih _ _ ?_ tail⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact .inr (.inr (Finset.mem_insert_self _ _))
      · exact (map_ x h).imp_right (Or.imp_right Finset.mem_insert_of_mem)
def sampleMap (p : Fin 62 → Fin 62) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 62 => w[(p i).val]))).cast (by simp)
theorem sampleMap_bit (p : Fin 62 → Fin 62) (w : W) (i : Fin 62) :
    (sampleMap p w)[i.val] = w[(p i).val] := by
  rw [← BitVec.getLsbD_eq_getElem i.isLt]
  simp only [sampleMap, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]
theorem sampleMap_and (p : Fin 62 → Fin 62) (a b : W) :
    sampleMap p (a &&& b) = sampleMap p a &&& sampleMap p b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change (sampleMap p (a &&& b))[((⟨i,hi⟩ : Fin 62)).val] = _
  rw [sampleMap_bit, BitVec.getElem_and, BitVec.getElem_and,
    sampleMap_bit p a ⟨i,hi⟩, sampleMap_bit p b ⟨i,hi⟩]
theorem sampleMap_or (p : Fin 62 → Fin 62) (a b : W) :
    sampleMap p (a ||| b) = sampleMap p a ||| sampleMap p b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change (sampleMap p (a ||| b))[((⟨i,hi⟩ : Fin 62)).val] = _
  rw [sampleMap_bit, BitVec.getElem_or, BitVec.getElem_or,
    sampleMap_bit p a ⟨i,hi⟩, sampleMap_bit p b ⟨i,hi⟩]
def sampleIndex : List (List (Fin 62)) :=
  [[0, 1, 2, 0, 0, 5, 6, 0, 8, 2, 5, 6, 6, 2, 1, 6, 1, 2, 18, 18, 2, 0, 6, 8, 0, 2, 5, 18, 1, 8, 18, 31, 32, 33, 34, 35, 31, 37, 37, 39, 32, 35, 33, 35, 34, 34, 46, 46, 46, 49, 46, 39, 39, 31, 37, 49, 49, 33, 31, 33, 32, 35],
   [0, 5, 6, 0, 0, 1, 2, 0, 8, 6, 1, 2, 2, 6, 5, 2, 5, 6, 18, 18, 6, 0, 2, 8, 0, 6, 1, 18, 5, 8, 18, 49, 37, 46, 35, 34, 49, 32, 32, 39, 37, 34, 46, 34, 35, 35, 33, 33, 33, 31, 33, 39, 39, 49, 32, 31, 31, 46, 49, 46, 37, 34],
   [6, 1, 2, 6, 6, 18, 0, 6, 8, 2, 18, 0, 0, 2, 1, 0, 1, 2, 5, 5, 2, 6, 0, 8, 6, 2, 18, 5, 1, 8, 5, 35, 32, 49, 46, 31, 35, 39, 39, 37, 32, 31, 49, 31, 46, 46, 34, 34, 34, 33, 34, 37, 37, 35, 39, 33, 33, 49, 35, 49, 32, 31],
   [2, 5, 6, 2, 2, 18, 0, 2, 8, 6, 18, 0, 0, 6, 5, 0, 5, 6, 1, 1, 6, 2, 0, 8, 2, 6, 18, 1, 5, 8, 1, 34, 37, 31, 33, 49, 34, 39, 39, 32, 37, 49, 31, 49, 33, 33, 35, 35, 35, 46, 35, 32, 32, 34, 39, 46, 46, 31, 34, 31, 37, 49],
   [6, 18, 0, 6, 6, 1, 2, 6, 8, 0, 1, 2, 2, 0, 18, 2, 18, 0, 5, 5, 0, 6, 2, 8, 6, 0, 1, 5, 18, 8, 5, 33, 39, 34, 31, 46, 33, 32, 32, 37, 39, 46, 34, 46, 31, 31, 49, 49, 49, 35, 49, 37, 37, 33, 32, 35, 35, 34, 33, 34, 39, 46],
   [2, 18, 0, 2, 2, 5, 6, 2, 8, 0, 5, 6, 6, 0, 18, 6, 18, 0, 1, 1, 0, 2, 6, 8, 2, 0, 5, 1, 18, 8, 1, 46, 39, 35, 49, 33, 46, 37, 37, 32, 39, 33, 35, 33, 49, 49, 31, 31, 31, 34, 31, 32, 32, 46, 37, 34, 34, 35, 46, 35, 39, 33]]
def coordMap (p : Fin 6) (j : Fin 62) : Fin 62 := (sampleIndex.getD p.val []).getD j.val 0
def representatives : List W := [0x18008000000000, 0x1200099, 0x20000a0800000000, 0x3b9a3f8f0332229d, 0x30583bed21a00199, 0x25ba3a9cc92c0099, 0x201dfa8c1333629f, 0x3a580feb24c09d60, 0x2a05fe0e1653fe66]
def transfers : List (W × Fin 6 × W) :=
  [(0x18008000000000, 0, 0x18008000000000),
   (0x1200099, 0, 0x1200099),
   (0x20000a0800000000, 0, 0x20000a0800000000),
   (0x300400000000, 1, 0x20000a0800000000),
   (0x40006000000000, 2, 0x18008000000000),
   (0x420001080000000, 2, 0x20000a0800000000),
   (0x409840, 2, 0x1200099),
   (0x5c00000000000, 4, 0x20000a0800000000),
   (0x247dfafc816098d9, 1, 0x3b9a3f8f0332229d),
   (0x1000010100000000, 3, 0x18008000000000),
   (0x182000000000000, 3, 0x20000a0800000000),
   (0xa00040200000000, 5, 0x20000a0800000000),
   (0x2122204, 3, 0x1200099),
   (0x3b9a3f8f0332229d, 0, 0x3b9a3f8f0332229d),
   (0x1fe7c5738252ba44, 2, 0x3b9a3f8f0332229d),
   (0x30583bed21a00199, 0, 0x30583bed21a00199),
   (0x147dc1f1a0c09940, 2, 0x30583bed21a00199),
   (0x1bda05e322922304, 3, 0x30583bed21a00199),
   (0x25ba3a9cc92c0099, 0, 0x25ba3a9cc92c0099),
   (0x5e7c070c96c98d9, 4, 0x201dfa8c1333629f),
   (0x1fa20513cb3e229d, 5, 0x201dfa8c1333629f),
   (0x15fa01f1e9ac0199, 2, 0x3a580feb24c09d60),
   (0x2a183e8e05609cf9, 1, 0x201dfa8c1333629f),
   (0x2e65ce7a84409c60, 2, 0x25ba3a9cc92c0099),
   (0x3b820f0b0652be64, 3, 0x201dfa8c1333629f),
   (0x3a580feb24c09d60, 0, 0x3a580feb24c09d60),
   (0x2fa20e1acd6c9cf9, 3, 0x2a05fe0e1653fe66),
   (0x201dfa8c1333629f, 0, 0x201dfa8c1333629f),
   (0x465f0749253fa46, 2, 0x201dfa8c1333629f),
   (0x1b87f50712136206, 3, 0x25ba3a9cc92c0099),
   (0x105df1e532936306, 1, 0x3a580feb24c09d60),
   (0x5a7f014db3f629f, 2, 0x2a05fe0e1653fe66),
   (0x2a05fe0e1653fe66, 0, 0x2a05fe0e1653fe66)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem transport_goals : ∀ p : Fin 6, sampleMap (coordMap p) goal = goal := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem transport_seeds : ∀ p : Fin 6,
    inputs.all (fun w => inputs.elem (sampleMap (coordMap p) w)) = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem transport_results : transfers.all (fun c =>
    sampleMap (coordMap c.2.1) c.1 == c.2.2 && representatives.elem c.2.2) = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem cover_first_gate : inputs.all (fun a => inputs.all (fun b =>
    (ops a b).all fun z => inputs.elem z || transfers.any (fun c => c.1 == z))) = true := by
  decide +kernel
def starts : List (List W) := inputs :: representatives.map (fun w => w :: inputs)
theorem orbit_roots (h : build basicOps goal 9 inputs.toFinset) :
    ∃ xs ∈ starts, build basicOps goal 8 xs.toFinset := by
  have original : inputs ∈ starts := by simp [starts]
  rcases h with unused | ⟨a,ha,b,hb,_,z,hz,tail⟩
  · exact ⟨inputs, original, unused⟩
  have atA := List.all_eq_true.mp cover_first_gate a (List.mem_toFinset.mp ha)
  have atB := List.all_eq_true.mp atA b (List.mem_toFinset.mp hb)
  have atZ := List.all_eq_true.mp atB z (List.mem_toFinset.mp hz)
  simp only [Bool.or_eq_true, List.elem_eq_contains, List.contains_iff_mem,
    List.any_eq_true, beq_iff_eq] at atZ
  rcases atZ with old | ⟨c, hc, eq⟩
  · exact ⟨inputs, original, by
      simpa only [Finset.insert_eq_of_mem (List.mem_toFinset.mpr old)] using tail⟩
  obtain ⟨u, p, v⟩ := c
  change u = z at eq
  subst u
  have ok := List.all_eq_true.mp transport_results _ hc
  change (sampleMap (coordMap p) z == v && representatives.elem v) = true at ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.elem_eq_contains, List.contains_iff_mem] at ok
  refine ⟨v :: inputs, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,ok.2,rfl⟩), ?_⟩
  apply transportBuild (sampleMap (coordMap p)) (sampleMap_and _) (sampleMap_or _)
    (transport_goals p) 8 _ _ _ tail
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | mem
  · exact Or.inr (Or.inr (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inl ok.1))))
  · have stable := List.all_eq_true.mp (transport_seeds p) x (List.mem_toFinset.mp mem)
    simp only [List.elem_eq_contains, List.contains_iff_mem] at stable
    exact Or.inr (Or.inr (List.mem_toFinset.mpr (List.mem_cons_of_mem _ stable)))
theorem pad_build {k : Nat} {s : Finset W} (h : build basicOps goal k s)
    {n : Nat} (hn : k ≤ n) : build basicOps goal n s := by
  induction hn with
  | refl => exact h
  | step _ ih => exact Or.inl ih
def allPairCuts : Nat := 0x7fffffff
def allWireBits : Nat := 0x3fffffffffffffff
def targetBits : Nat := 0x3fffffff80000000
def sepN (w : Nat) : Nat := ((w >>> 31) &&& (allWireBits - w)) % 0x80000000
def cutsN (ws : List Nat) : Nat := ws.foldr (fun w rest => sepN w ||| rest) 0
theorem sep_toNat (w : W) : (sep w).toNat = sepN w.toNat := by
  simp only [sep, sepN, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_not,
    BitVec.toNat_ushiftRight]
  rfl
theorem cuts_toNat (ws : List W) : (cuts ws).toNat = cutsN (ws.map BitVec.toNat) := by
  induction ws with
  | nil => rfl
  | cons a r ih =>
    change (sep a ||| cuts r).toNat = sepN a.toNat ||| cutsN (r.map BitVec.toNat)
    rw [BitVec.toNat_or, sep_toNat, ih]
theorem beq_toNat {n : Nat} (x y : BitVec n) : (x.toNat == y.toNat) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.toNat_inj]
theorem match_goal : goal.toNat = targetBits := by decide +kernel
theorem match_full : (-1 : BitVec 31).toNat = allPairCuts := by decide +kernel
theorem match_word : (BitVec.allOnes 62).toNat = allWireBits := by decide +kernel
theorem singles_map {α β : Type} (f : α → β) (ws : List α) :
    singles (ws.map f) = (singles ws).map (fun (a,r) => (f a, r.map f)) := by
  induction ws with
  | nil => rfl
  | cons a r ih => simp [singles, ih, List.map_map, Function.comp_def]
theorem pairs_map {α β : Type} (f : α → β) (ws : List α) :
    pairs (ws.map f) = (pairs ws).map (fun (a,b,r) => (f a, f b, r.map f)) := by
  induction ws with
  | nil => rfl
  | cons a r ih => simp [pairs, ih, singles_map, List.map_map, Function.comp_def]
def opsN (a b : Nat) : List Nat := [a &&& b, a ||| b].filter (fun w => w != 0 && w != allWireBits)
theorem ops_map (a b : W) : opsN a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  unfold opsN ops
  rw [← BitVec.toNat_and, ← BitVec.toNat_or, ← match_word]
  generalize (a &&& b) = p
  generalize (a ||| b) = q
  have keep (x : W) : (x.toNat != 0 && x.toNat != (BitVec.allOnes 62).toNat) =
      (x != 0 && x != BitVec.allOnes 62) := by
    change (!(x.toNat == (0 : W).toNat) && !(x.toNat == (BitVec.allOnes 62).toNat)) = _
    rw [beq_toNat, beq_toNat]; rfl
  simp only [List.filter_cons, keep, List.filter_nil]
  split <;> split <;> rfl
theorem memN (r : List W) (w : W) : (r.map BitVec.toNat).elem w.toNat = r.elem w := by
  apply Bool.eq_iff_iff.mpr
  simp [List.elem_eq_contains, BitVec.toNat_inj]
def dispatchN (extra last : Nat) (next : Nat → Nat → List Nat → Bool) (a b : Nat) (r : List Nat) : Bool :=
  let restCuts := cutsN r
  (opsN a b).any fun w =>
    if w == a || w == b || r.elem w || (a != last && b != last && w < last) then false
    else
      let v := sepN w ||| restCuts
      ((v == allPairCuts) && next extra w (w :: r)) ||
        ((extra != 0) && (((v ||| sepN a == allPairCuts) && next (extra - 1) w (w :: a :: r)) ||
                          ((v ||| sepN b == allPairCuts) && next (extra - 1) w (w :: b :: r)))) ||
        ((extra ≥ 2) && (v ||| sepN a ||| sepN b == allPairCuts) && next (extra - 2) w (w :: a :: b :: r))
theorem dispatchN_eq (extra last : Nat) (f : Nat → Nat → List Nat → Bool) (g : Nat → Nat → List W → Bool)
    (h : ∀ e l ws, f e l (ws.map BitVec.toNat) = g e l ws) (a b : W) (r : List W) :
    dispatchN extra last f a.toNat b.toNat (r.map BitVec.toNat) = dispatch extra last g a b r := by
  unfold dispatchN dispatch
  rw [ops_map, List.any_map]
  apply List.any_congr rfl
  intro w
  simp only [Function.comp_apply, beq_toNat, memN, ← cuts_toNat, ← sep_toNat, ← BitVec.toNat_or,
    ← match_full, ← List.map_cons, h]
def optN : Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, ws => ws == [targetBits]
  | 1, _, _, [a] => a == targetBits
  | 1, _, _, [a,b] => (a &&& b == targetBits) || (a ||| b == targetBits)
  | 1, _, _, _ => false
  | 2, _, _, [a] => a == targetBits
  | 2, _, _, [a,b] => a == targetBits || b == targetBits || (a &&& b == targetBits) || (a ||| b == targetBits)
  | 2, _, _, [a,b,c] =>
    (a &&& b &&& c == targetBits) || (a ||| b ||| c == targetBits) ||
    ((a &&& b) ||| c == targetBits) || ((a ||| b) &&& c == targetBits) ||
    ((a &&& c) ||| b == targetBits) || ((a ||| c) &&& b == targetBits) ||
    ((b &&& c) ||| a == targetBits) || ((b ||| c) &&& a == targetBits)
  | 2, _, _, _ => false
  | k+3, extra, last, ws => ws == [targetBits] ||
    (pairs ws).any (fun (a,b,r) => dispatchN extra last (optN (k+2)) a b r)
theorem goal_listN (ws : List W) : (ws.map BitVec.toNat == [targetBits]) = (ws == [goal]) := by
  rcases ws with _ | ⟨a, _ | ⟨b,r⟩⟩ <;> simp [← match_goal, beq_toNat]
theorem optN_eq (k extra last : Nat) (ws : List W) :
    optN k extra last (ws.map BitVec.toNat) = optimized k extra last ws := by
  induction k generalizing extra last ws with
  | zero => exact goal_listN ws
  | succ k ih =>
    cases k with
    | zero =>
      rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c,r⟩⟩⟩ <;>
        simp only [List.map_cons, List.map_nil, optN, optimized, ← match_goal, ← BitVec.toNat_or,
          ← BitVec.toNat_and, beq_toNat]
    | succ k =>
      cases k with
      | zero =>
        rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,r⟩⟩⟩⟩ <;>
          simp only [List.map_cons, List.map_nil, optN, optimized, ← match_goal, ← BitVec.toNat_or,
            ← BitVec.toNat_and, beq_toNat]
      | succ k =>
        simp only [optN, optimized, goal_listN, pairs_map, List.any_map]
        congr 1
        apply List.any_congr rfl
        rintro ⟨a,b,r⟩
        exact dispatchN_eq _ _ _ _ ih a b r
abbrev SearchNode := Nat × Nat × List Nat
def keepNode (ok : Bool) (node : SearchNode) : List SearchNode := if ok then [node] else []
theorem any_keepNode (f : SearchNode → Bool) (ok : Bool) (s : SearchNode) :
    (keepNode ok s).any f = (ok && f s) := by cases ok <;> simp [keepNode]
def nextNodes (extra last : Nat) (a b : Nat) (r : List Nat) : List SearchNode :=
  (opsN a b).flatMap fun w =>
    if w == a || w == b || r.elem w || (a != last && b != last && w < last) then []
    else
      let v := sepN w ||| cutsN r
      keepNode (v == allPairCuts) (extra,w,w :: r) ++
      (if extra != 0 then
        keepNode (v ||| sepN a == allPairCuts) (extra-1,w,w :: a :: r) ++
        keepNode (v ||| sepN b == allPairCuts) (extra-1,w,w :: b :: r) else []) ++
      keepNode ((extra ≥ 2) && (v ||| sepN a ||| sepN b == allPairCuts)) (extra-2,w,w :: a :: b :: r)
def frontierN (s : SearchNode) : List SearchNode :=
  (pairs s.2.2).flatMap fun (a,b,r) => nextNodes s.1 s.2.1 a b r
def evaluateN (k : Nat) (s : SearchNode) : Bool := optN k s.1 s.2.1 s.2.2
theorem nextNodes_any (extra last a b : Nat) (r : List Nat) (f : Nat → Nat → List Nat → Bool) :
    (nextNodes extra last a b r).any (fun s => f s.1 s.2.1 s.2.2) = dispatchN extra last f a b r := by
  simp only [nextNodes, dispatchN, List.any_flatMap]
  apply List.any_congr rfl
  intro w
  split
  · rfl
  · by_cases h : extra != 0 <;> simp [h, any_keepNode, Bool.and_assoc, Bool.or_assoc]
theorem evaluateN_step (k : Nat) (s : SearchNode) :
    evaluateN (k+3) s = ((s.2.2 == [targetBits]) || (frontierN s).any (evaluateN (k+2))) := by
  rcases s with ⟨e,l,ws⟩
  simp only [evaluateN, frontierN, optN, List.any_flatMap]
  congr 1
  apply List.any_congr rfl
  rintro ⟨a,b,r⟩
  exact (nextNodes_any e l a b r _).symm
def asNode (s : Nat × Nat × List W) : SearchNode := (s.1, s.2.1, s.2.2.map BitVec.toNat)
theorem batch_clear (xs : List (Nat × Nat × List W))
    (h : (xs.map asNode).any (evaluateN 8) = false) :
    xs.all (fun s => !(optimized 8 s.1 s.2.1 s.2.2)) = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change (evaluateN 8 (asNode x) || (rest.map asNode).any (evaluateN 8)) = false at h
    simp only [Bool.or_eq_false_iff] at h
    simpa only [List.all_cons, evaluateN, asNode, optN_eq, ih h.2, Bool.and_true,
      Bool.not_eq_true'] using h.1
def scanPairs (visit : Nat → Nat → List Nat → Bool) : List Nat → Bool
  | [] => false
  | [a] => false
  | [a, b] => visit a b [] ||
      false
  | [a, b, c] => visit a b [c] ||
      visit a c [b] ||
      visit b c [a] ||
      false
  | [a, b, c, d] => visit a b [c, d] ||
      visit a c [b, d] ||
      visit a d [b, c] ||
      visit b c [a, d] ||
      visit b d [a, c] ||
      visit c d [a, b] ||
      false
  | [a, b, c, d, e] => visit a b [c, d, e] ||
      visit a c [b, d, e] ||
      visit a d [b, c, e] ||
      visit a e [b, c, d] ||
      visit b c [a, d, e] ||
      visit b d [a, c, e] ||
      visit b e [a, c, d] ||
      visit c d [a, b, e] ||
      visit c e [a, b, d] ||
      visit d e [a, b, c] ||
      false
  | [a, b, c, d, e, f] => visit a b [c, d, e, f] ||
      visit a c [b, d, e, f] ||
      visit a d [b, c, e, f] ||
      visit a e [b, c, d, f] ||
      visit a f [b, c, d, e] ||
      visit b c [a, d, e, f] ||
      visit b d [a, c, e, f] ||
      visit b e [a, c, d, f] ||
      visit b f [a, c, d, e] ||
      visit c d [a, b, e, f] ||
      visit c e [a, b, d, f] ||
      visit c f [a, b, d, e] ||
      visit d e [a, b, c, f] ||
      visit d f [a, b, c, e] ||
      visit e f [a, b, c, d] ||
      false
  | [a, b, c, d, e, f, g] => visit a b [c, d, e, f, g] ||
      visit a c [b, d, e, f, g] ||
      visit a d [b, c, e, f, g] ||
      visit a e [b, c, d, f, g] ||
      visit a f [b, c, d, e, g] ||
      visit a g [b, c, d, e, f] ||
      visit b c [a, d, e, f, g] ||
      visit b d [a, c, e, f, g] ||
      visit b e [a, c, d, f, g] ||
      visit b f [a, c, d, e, g] ||
      visit b g [a, c, d, e, f] ||
      visit c d [a, b, e, f, g] ||
      visit c e [a, b, d, f, g] ||
      visit c f [a, b, d, e, g] ||
      visit c g [a, b, d, e, f] ||
      visit d e [a, b, c, f, g] ||
      visit d f [a, b, c, e, g] ||
      visit d g [a, b, c, e, f] ||
      visit e f [a, b, c, d, g] ||
      visit e g [a, b, c, d, f] ||
      visit f g [a, b, c, d, e] ||
      false
  | [a, b, c, d, e, f, g, h] => visit a b [c, d, e, f, g, h] ||
      visit a c [b, d, e, f, g, h] ||
      visit a d [b, c, e, f, g, h] ||
      visit a e [b, c, d, f, g, h] ||
      visit a f [b, c, d, e, g, h] ||
      visit a g [b, c, d, e, f, h] ||
      visit a h [b, c, d, e, f, g] ||
      visit b c [a, d, e, f, g, h] ||
      visit b d [a, c, e, f, g, h] ||
      visit b e [a, c, d, f, g, h] ||
      visit b f [a, c, d, e, g, h] ||
      visit b g [a, c, d, e, f, h] ||
      visit b h [a, c, d, e, f, g] ||
      visit c d [a, b, e, f, g, h] ||
      visit c e [a, b, d, f, g, h] ||
      visit c f [a, b, d, e, g, h] ||
      visit c g [a, b, d, e, f, h] ||
      visit c h [a, b, d, e, f, g] ||
      visit d e [a, b, c, f, g, h] ||
      visit d f [a, b, c, e, g, h] ||
      visit d g [a, b, c, e, f, h] ||
      visit d h [a, b, c, e, f, g] ||
      visit e f [a, b, c, d, g, h] ||
      visit e g [a, b, c, d, f, h] ||
      visit e h [a, b, c, d, f, g] ||
      visit f g [a, b, c, d, e, h] ||
      visit f h [a, b, c, d, e, g] ||
      visit g h [a, b, c, d, e, f] ||
      false
  | ws => (pairs ws).any fun (a,b,r) => visit a b r
theorem scanPairs_eq (visit : Nat → Nat → List Nat → Bool) (ws : List Nat) :
    scanPairs visit ws = (pairs ws).any (fun (a,b,r) => visit a b r) := by
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, _ | ⟨i, tail⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | rfl | simp [scanPairs, pairs, singles, List.any_cons, Bool.or_assoc]
def keptCalls (e l : Nat) (next : Nat → Nat → List Nat → Bool)
    (a b : Nat) (r : List Nat) (w : Nat) : Bool :=
  if w == a || w == b || r.elem w || (a != l && b != l && w < l) then false
  else
    let v := sepN w ||| cutsN r
    let dropBoth := v == allPairCuts && next e w (w :: r)
    let keepOne := ((v ||| sepN a == allPairCuts) && next (e-1) w (w :: a :: r)) ||
                   ((v ||| sepN b == allPairCuts) && next (e-1) w (w :: b :: r))
    match e with
    | 0 => dropBoth
    | 1 => dropBoth || keepOne
    | _+2 => (dropBoth || keepOne) ||
        ((v ||| sepN a ||| sepN b == allPairCuts) && next (e-2) w (w :: a :: b :: r))
def quickDispatch (e l : Nat) (next : Nat → Nat → List Nat → Bool)
    (a b : Nat) (r : List Nat) : Bool :=
  let both := a &&& b
  let either := a ||| b
  ((both != 0 && both != allWireBits) && keptCalls e l next a b r both) ||
    ((either != 0 && either != allWireBits) && keptCalls e l next a b r either)
theorem quickDispatch_eq (e l : Nat) (next : Nat → Nat → List Nat → Bool)
    (a b : Nat) (r : List Nat) : quickDispatch e l next a b r = dispatchN e l next a b r := by
  unfold quickDispatch dispatchN opsN
  generalize a &&& b = meet
  generalize a ||| b = join
  have kept (w : Nat) : keptCalls e l next a b r w =
      (if w == a || w == b || r.elem w || (a != l && b != l && w < l) then false
       else
        let v := sepN w ||| cutsN r
        ((v == allPairCuts) && next e w (w :: r)) ||
          ((e != 0) && (((v ||| sepN a == allPairCuts) && next (e-1) w (w :: a :: r)) ||
                        ((v ||| sepN b == allPairCuts) && next (e-1) w (w :: b :: r)))) ||
          ((e ≥ 2) && (v ||| sepN a ||| sepN b == allPairCuts) && next (e-2) w (w :: a :: b :: r))) := by
    rcases e with _ | _ | e <;> simp [keptCalls, Bool.or_assoc, Bool.and_assoc]
  dsimp only
  simp only [kept, List.filter_cons, List.filter_nil]
  generalize (meet != 0 && meet != allWireBits) = okM
  generalize (join != 0 && join != allWireBits) = okJ
  cases okM <;> cases okJ <;> simp
def tightEval : Nat → Nat → Nat → List Nat → Bool
  | 0, e, l, ws => optN 0 e l ws
  | 1, e, l, ws => optN 1 e l ws
  | 2, e, l, ws => optN 2 e l ws
  | k+3, e, l, ws => ws == [targetBits] || scanPairs (quickDispatch e l (tightEval (k+2))) ws
theorem tightEval_eq (k e l : Nat) (ws : List Nat) : tightEval k e l ws = optN k e l ws := by
  induction k generalizing e l ws with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        have same : tightEval (k+2) = optN (k+2) := funext fun e => funext fun l => funext fun ws => ih e l ws
        have d : quickDispatch e l (optN (k+2)) = dispatchN e l (optN (k+2)) :=
          funext fun a => funext fun b => funext fun r => quickDispatch_eq _ _ _ a b r
        change (ws == [targetBits] || scanPairs (quickDispatch e l (tightEval (k+2))) ws) = _
        rw [same, d, scanPairs_eq]
        rfl
def tightNode (k : Nat) (s : SearchNode) : Bool := tightEval k s.1 s.2.1 s.2.2
theorem tightNode_eq (k : Nat) : tightNode k = evaluateN k := by
  funext s
  exact tightEval_eq k _ _ _
def mask0 : Nat := 0x0
def mask2 : Nat := 0x1200099
def mask7 : Nat := 0x5f00412136206
def mask8 : Nat := 0x18008000000000
def mask16 : Nat := 0x465c07080409840
def mask19 : Nat := 0x5a20010c92c0099
def mask26 : Nat := 0x105801e120800100
def mask31 : Nat := 0x1b82050302122204
def mask32 : Nat := 0x1b87f50712136206
def mask39 : Nat := 0x20000a0800000000
def mask42 : Nat := 0x20183a8c01200099
def mask43 : Nat := 0x201dfa8c1333629f
def mask48 : Nat := 0x25ba3a9cc92c0099
def mask52 : Nat := 0x2a000e0a04409c60
def mask53 : Nat := 0x2a05fe0e1653fe66
def mask61 : Nat := 0x30583bed21a00199
def mask65 : Nat := 0x3a580feb24c09d60
def mask71 : Nat := 0x3b9a3f8f0332229d
def branch0 : SearchNode := (3, mask32, [mask32, mask48, mask16, mask26, mask52])
def branch1 : SearchNode := (2, mask32, [mask32, mask48, mask42, mask16, mask26, mask52])
def branch2 : SearchNode := (2, mask0, [mask42, mask16, mask31, mask26, mask19, mask52, mask7])
def branch3 : SearchNode := (1, mask0, [mask8, mask42, mask16, mask31, mask26, mask19, mask52, mask7])
def branch4 : SearchNode := (1, mask0, [mask39, mask42, mask16, mask31, mask26, mask19, mask52, mask7])
def branch5 : SearchNode := (1, mask0, [mask71, mask42, mask16, mask31, mask26, mask19, mask52, mask7])
def branch6 : SearchNode := (1, mask0, [mask61, mask42, mask16, mask31, mask26, mask19, mask52, mask7])
def branch7 : SearchNode := (3, mask0, [mask48, mask16, mask31, mask26, mask52, mask7])
def branch8 : SearchNode := (2, mask0, [mask48, mask42, mask16, mask31, mask26, mask52, mask7])
def branch9 : SearchNode := (2, mask0, [mask48, mask16, mask31, mask26, mask19, mask52, mask7])
def branch10 : SearchNode := (1, mask0, [mask48, mask42, mask16, mask31, mask26, mask19, mask52, mask7])
def branch11 : SearchNode := (1, mask0, [mask43, mask42, mask16, mask31, mask26, mask19, mask52, mask7])
def branch12 : SearchNode := (2, mask0, [mask65, mask42, mask16, mask31, mask26, mask19, mask7])
def branch13 : SearchNode := (1, mask0, [mask65, mask42, mask16, mask31, mask26, mask19, mask52, mask7])
def branch0Part0 : List SearchNode := ((frontierN branch0).drop 0).take 8
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch0Part0_dead : branch0Part0.any (evaluateN 6) = false := by
  rw [← tightNode_eq 6]
  decide +kernel
def branch0Part1 : List SearchNode := ((frontierN branch0).drop 8).take 9
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch0Part1_dead : branch0Part1.any (evaluateN 6) = false := by
  rw [← tightNode_eq 6]
  decide +kernel
def branch0Part2 : List SearchNode := ((frontierN branch0).drop 17).take 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch0Part2_dead : branch0Part2.any (evaluateN 6) = false := by
  rw [← tightNode_eq 6]
  decide +kernel
def branch0Next : List SearchNode :=
  branch0Part0 ++ branch0Part1 ++ branch0Part2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch0Next_dead : branch0Next.any (evaluateN 6) = false := by
  simp only [branch0Next, List.any_append, List.any_cons, List.any_nil, branch0Part0_dead, branch0Part1_dead, branch0Part2_dead, Bool.or_false, Bool.false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch0_front : frontierN branch0 = branch0Next := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch0_dead : evaluateN 7 branch0 = false := by
  rw [evaluateN_step 4, branch0_front, branch0Next_dead, Bool.or_false]
  rfl
def branch1Part0 : List SearchNode := ((frontierN branch1).drop 0).take 20
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch1Part0_dead : branch1Part0.any (evaluateN 6) = false := by
  rw [← tightNode_eq 6]
  decide +kernel
def branch1Part1 : List SearchNode := ((frontierN branch1).drop 20).take 11
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch1Part1_dead : branch1Part1.any (evaluateN 6) = false := by
  rw [← tightNode_eq 6]
  decide +kernel
def branch1Next : List SearchNode :=
  branch1Part0 ++ branch1Part1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch1Next_dead : branch1Next.any (evaluateN 6) = false := by
  simp only [branch1Next, List.any_append, List.any_cons, List.any_nil, branch1Part0_dead, branch1Part1_dead, Bool.or_false, Bool.false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch1_front : frontierN branch1 = branch1Next := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch1_dead : evaluateN 7 branch1 = false := by
  rw [evaluateN_step 4, branch1_front, branch1Next_dead, Bool.or_false]
  rfl
def branch2Part0 : List SearchNode := ((frontierN branch2).drop 0).take 11
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch2Part0_dead : branch2Part0.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch2Part1 : List SearchNode := ((frontierN branch2).drop 11).take 12
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch2Part1_dead : branch2Part1.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch2Part2 : List SearchNode := ((frontierN branch2).drop 23).take 9
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch2Part2_dead : branch2Part2.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch2Part3 : List SearchNode := ((frontierN branch2).drop 32).take 5
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch2Part3_dead : branch2Part3.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch2Part4 : List SearchNode := ((frontierN branch2).drop 37).take 8
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch2Part4_dead : branch2Part4.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch2Next : List SearchNode :=
  branch2Part0 ++ branch2Part1 ++ branch2Part2 ++ branch2Part3 ++ branch2Part4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch2Next_dead : branch2Next.any (evaluateN 7) = false := by
  simp only [branch2Next, List.any_append, List.any_cons, List.any_nil, branch2Part0_dead, branch2Part1_dead, branch2Part2_dead, branch2Part3_dead, branch2Part4_dead, Bool.or_false, Bool.false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch2_front : frontierN branch2 = branch2Next := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch2_dead : evaluateN 8 branch2 = false := by
  rw [evaluateN_step 5, branch2_front, branch2Next_dead, Bool.or_false]
  rfl
def branch3Part0 : List SearchNode := ((frontierN branch3).drop 0).take 6
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch3Part0_dead : branch3Part0.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch3Part1 : List SearchNode := ((frontierN branch3).drop 6).take 8
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch3Part1_dead : branch3Part1.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch3Part2 : List SearchNode := ((frontierN branch3).drop 14).take 13
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch3Part2_dead : branch3Part2.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch3Part3 : List SearchNode := ((frontierN branch3).drop 27).take 5
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch3Part3_dead : branch3Part3.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch3Next : List SearchNode :=
  branch3Part0 ++ branch3Part1 ++ branch3Part2 ++ branch3Part3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch3Next_dead : branch3Next.any (evaluateN 7) = false := by
  simp only [branch3Next, List.any_append, List.any_cons, List.any_nil, branch3Part0_dead, branch3Part1_dead, branch3Part2_dead, branch3Part3_dead, Bool.or_false, Bool.false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch3_front : frontierN branch3 = branch3Next := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch3_dead : evaluateN 8 branch3 = false := by
  rw [evaluateN_step 5, branch3_front, branch3Next_dead, Bool.or_false]
  rfl
def branch4Part0 : List SearchNode := ((frontierN branch4).drop 0).take 20
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch4Part0_dead : branch4Part0.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch4Part1 : List SearchNode := ((frontierN branch4).drop 20).take 8
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch4Part1_dead : branch4Part1.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch4Part2 : List SearchNode := ((frontierN branch4).drop 28).take 5
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch4Part2_dead : branch4Part2.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch4Next : List SearchNode :=
  branch4Part0 ++ branch4Part1 ++ branch4Part2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch4Next_dead : branch4Next.any (evaluateN 7) = false := by
  simp only [branch4Next, List.any_append, List.any_cons, List.any_nil, branch4Part0_dead, branch4Part1_dead, branch4Part2_dead, Bool.or_false, Bool.false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch4_front : frontierN branch4 = branch4Next := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch4_dead : evaluateN 8 branch4 = false := by
  rw [evaluateN_step 5, branch4_front, branch4Next_dead, Bool.or_false]
  rfl
def branch5Part0 : List SearchNode := ((frontierN branch5).drop 0).take 13
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch5Part0_dead : branch5Part0.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch5Part1 : List SearchNode := ((frontierN branch5).drop 13).take 12
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch5Part1_dead : branch5Part1.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch5Part2 : List SearchNode := ((frontierN branch5).drop 25).take 6
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch5Part2_dead : branch5Part2.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch5Next : List SearchNode :=
  branch5Part0 ++ branch5Part1 ++ branch5Part2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch5Next_dead : branch5Next.any (evaluateN 7) = false := by
  simp only [branch5Next, List.any_append, List.any_cons, List.any_nil, branch5Part0_dead, branch5Part1_dead, branch5Part2_dead, Bool.or_false, Bool.false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch5_front : frontierN branch5 = branch5Next := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch5_dead : evaluateN 8 branch5 = false := by
  rw [evaluateN_step 5, branch5_front, branch5Next_dead, Bool.or_false]
  rfl
def branch6Part0 : List SearchNode := ((frontierN branch6).drop 0).take 13
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch6Part0_dead : branch6Part0.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch6Part1 : List SearchNode := ((frontierN branch6).drop 13).take 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch6Part1_dead : branch6Part1.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch6Part2 : List SearchNode := ((frontierN branch6).drop 16).take 7
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch6Part2_dead : branch6Part2.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch6Part3 : List SearchNode := ((frontierN branch6).drop 23).take 5
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch6Part3_dead : branch6Part3.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch6Part4 : List SearchNode := ((frontierN branch6).drop 28).take 9
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch6Part4_dead : branch6Part4.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch6Next : List SearchNode :=
  branch6Part0 ++ branch6Part1 ++ branch6Part2 ++ branch6Part3 ++ branch6Part4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch6Next_dead : branch6Next.any (evaluateN 7) = false := by
  simp only [branch6Next, List.any_append, List.any_cons, List.any_nil, branch6Part0_dead, branch6Part1_dead, branch6Part2_dead, branch6Part3_dead, branch6Part4_dead, Bool.or_false, Bool.false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch6_front : frontierN branch6 = branch6Next := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch6_dead : evaluateN 8 branch6 = false := by
  rw [evaluateN_step 5, branch6_front, branch6Next_dead, Bool.or_false]
  rfl
def branch7Part0 : List SearchNode := ((frontierN branch7).drop 0).take 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part0_dead : branch7Part0.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part1 : List SearchNode := ((frontierN branch7).drop 2).take 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part1_dead : branch7Part1.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part2 : List SearchNode := ((frontierN branch7).drop 4).take 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part2_dead : branch7Part2.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part3 : List SearchNode := ((frontierN branch7).drop 6).take 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part3_dead : branch7Part3.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part4 : List SearchNode := ((frontierN branch7).drop 8).take 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part4_dead : branch7Part4.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part5 : List SearchNode := ((frontierN branch7).drop 10).take 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part5_dead : branch7Part5.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part6 : List SearchNode := ((frontierN branch7).drop 11).take 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part6_dead : branch7Part6.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part7 : List SearchNode := ((frontierN branch7).drop 12).take 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part7_dead : branch7Part7.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part8 : List SearchNode := ((frontierN branch7).drop 14).take 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part8_dead : branch7Part8.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part9 : List SearchNode := ((frontierN branch7).drop 15).take 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part9_dead : branch7Part9.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part10 : List SearchNode := ((frontierN branch7).drop 18).take 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part10_dead : branch7Part10.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part11 : List SearchNode := ((frontierN branch7).drop 20).take 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part11_dead : branch7Part11.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part12 : List SearchNode := ((frontierN branch7).drop 21).take 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part12_dead : branch7Part12.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part13 : List SearchNode := ((frontierN branch7).drop 22).take 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part13_dead : branch7Part13.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part14 : List SearchNode := ((frontierN branch7).drop 26).take 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part14_dead : branch7Part14.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part15 : List SearchNode := ((frontierN branch7).drop 27).take 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part15_dead : branch7Part15.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part16 : List SearchNode := ((frontierN branch7).drop 28).take 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part16_dead : branch7Part16.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part17 : List SearchNode := ((frontierN branch7).drop 31).take 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part17_dead : branch7Part17.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Part18 : List SearchNode := ((frontierN branch7).drop 32).take 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Part18_dead : branch7Part18.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch7Next : List SearchNode :=
  branch7Part0 ++ branch7Part1 ++ branch7Part2 ++ branch7Part3 ++ branch7Part4 ++ branch7Part5 ++ branch7Part6 ++ branch7Part7 ++ branch7Part8 ++ branch7Part9 ++ branch7Part10 ++ branch7Part11 ++ branch7Part12 ++ branch7Part13 ++ [branch0] ++ branch7Part14 ++ branch7Part15 ++ branch7Part16 ++ branch7Part17 ++ branch7Part18
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7Next_dead : branch7Next.any (evaluateN 7) = false := by
  simp only [branch7Next, List.any_append, List.any_cons, List.any_nil, branch7Part0_dead, branch7Part1_dead, branch7Part2_dead, branch7Part3_dead, branch7Part4_dead, branch7Part5_dead, branch7Part6_dead, branch7Part7_dead, branch7Part8_dead, branch7Part9_dead, branch7Part10_dead, branch7Part11_dead, branch7Part12_dead, branch7Part13_dead, branch0_dead, branch7Part14_dead, branch7Part15_dead, branch7Part16_dead, branch7Part17_dead, branch7Part18_dead, Bool.or_false, Bool.false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7_front : frontierN branch7 = branch7Next := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch7_dead : evaluateN 8 branch7 = false := by
  rw [evaluateN_step 5, branch7_front, branch7Next_dead, Bool.or_false]
  rfl
def branch8Part0 : List SearchNode := ((frontierN branch8).drop 0).take 11
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch8Part0_dead : branch8Part0.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch8Part1 : List SearchNode := ((frontierN branch8).drop 11).take 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch8Part1_dead : branch8Part1.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch8Part2 : List SearchNode := ((frontierN branch8).drop 15).take 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch8Part2_dead : branch8Part2.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch8Part3 : List SearchNode := ((frontierN branch8).drop 17).take 6
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch8Part3_dead : branch8Part3.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch8Part4 : List SearchNode := ((frontierN branch8).drop 23).take 5
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch8Part4_dead : branch8Part4.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch8Part5 : List SearchNode := ((frontierN branch8).drop 28).take 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch8Part5_dead : branch8Part5.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch8Part6 : List SearchNode := ((frontierN branch8).drop 32).take 8
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch8Part6_dead : branch8Part6.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch8Part7 : List SearchNode := ((frontierN branch8).drop 40).take 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch8Part7_dead : branch8Part7.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch8Part8 : List SearchNode := ((frontierN branch8).drop 43).take 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch8Part8_dead : branch8Part8.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch8Part9 : List SearchNode := ((frontierN branch8).drop 45).take 6
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch8Part9_dead : branch8Part9.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch8Next : List SearchNode :=
  branch8Part0 ++ branch8Part1 ++ branch8Part2 ++ branch8Part3 ++ branch8Part4 ++ branch8Part5 ++ branch8Part6 ++ branch8Part7 ++ [branch1] ++ branch8Part8 ++ branch8Part9
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch8Next_dead : branch8Next.any (evaluateN 7) = false := by
  simp only [branch8Next, List.any_append, List.any_cons, List.any_nil, branch8Part0_dead, branch8Part1_dead, branch8Part2_dead, branch8Part3_dead, branch8Part4_dead, branch8Part5_dead, branch8Part6_dead, branch8Part7_dead, branch1_dead, branch8Part8_dead, branch8Part9_dead, Bool.or_false, Bool.false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch8_front : frontierN branch8 = branch8Next := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch8_dead : evaluateN 8 branch8 = false := by
  rw [evaluateN_step 5, branch8_front, branch8Next_dead, Bool.or_false]
  rfl
def branch9Part0 : List SearchNode := ((frontierN branch9).drop 0).take 13
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch9Part0_dead : branch9Part0.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch9Part1 : List SearchNode := ((frontierN branch9).drop 13).take 5
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch9Part1_dead : branch9Part1.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch9Part2 : List SearchNode := ((frontierN branch9).drop 18).take 7
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch9Part2_dead : branch9Part2.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch9Part3 : List SearchNode := ((frontierN branch9).drop 25).take 8
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch9Part3_dead : branch9Part3.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch9Part4 : List SearchNode := ((frontierN branch9).drop 33).take 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch9Part4_dead : branch9Part4.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch9Part5 : List SearchNode := ((frontierN branch9).drop 34).take 7
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch9Part5_dead : branch9Part5.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch9Part6 : List SearchNode := ((frontierN branch9).drop 41).take 7
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch9Part6_dead : branch9Part6.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch9Next : List SearchNode :=
  branch9Part0 ++ branch9Part1 ++ branch9Part2 ++ branch9Part3 ++ branch9Part4 ++ branch9Part5 ++ branch9Part6
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch9Next_dead : branch9Next.any (evaluateN 7) = false := by
  simp only [branch9Next, List.any_append, List.any_cons, List.any_nil, branch9Part0_dead, branch9Part1_dead, branch9Part2_dead, branch9Part3_dead, branch9Part4_dead, branch9Part5_dead, branch9Part6_dead, Bool.or_false, Bool.false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch9_front : frontierN branch9 = branch9Next := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch9_dead : evaluateN 8 branch9 = false := by
  rw [evaluateN_step 5, branch9_front, branch9Next_dead, Bool.or_false]
  rfl
def branch10Part0 : List SearchNode := ((frontierN branch10).drop 0).take 12
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch10Part0_dead : branch10Part0.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch10Part1 : List SearchNode := ((frontierN branch10).drop 12).take 14
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch10Part1_dead : branch10Part1.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch10Part2 : List SearchNode := ((frontierN branch10).drop 26).take 10
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch10Part2_dead : branch10Part2.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch10Next : List SearchNode :=
  branch10Part0 ++ branch10Part1 ++ branch10Part2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch10Next_dead : branch10Next.any (evaluateN 7) = false := by
  simp only [branch10Next, List.any_append, List.any_cons, List.any_nil, branch10Part0_dead, branch10Part1_dead, branch10Part2_dead, Bool.or_false, Bool.false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch10_front : frontierN branch10 = branch10Next := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch10_dead : evaluateN 8 branch10 = false := by
  rw [evaluateN_step 5, branch10_front, branch10Next_dead, Bool.or_false]
  rfl
def branch11Part0 : List SearchNode := ((frontierN branch11).drop 0).take 16
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch11Part0_dead : branch11Part0.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch11Part1 : List SearchNode := ((frontierN branch11).drop 16).take 13
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch11Part1_dead : branch11Part1.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch11Part2 : List SearchNode := ((frontierN branch11).drop 29).take 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch11Part2_dead : branch11Part2.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch11Next : List SearchNode :=
  branch11Part0 ++ branch11Part1 ++ branch11Part2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch11Next_dead : branch11Next.any (evaluateN 7) = false := by
  simp only [branch11Next, List.any_append, List.any_cons, List.any_nil, branch11Part0_dead, branch11Part1_dead, branch11Part2_dead, Bool.or_false, Bool.false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch11_front : frontierN branch11 = branch11Next := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch11_dead : evaluateN 8 branch11 = false := by
  rw [evaluateN_step 5, branch11_front, branch11Next_dead, Bool.or_false]
  rfl
def branch12Part0 : List SearchNode := ((frontierN branch12).drop 0).take 15
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch12Part0_dead : branch12Part0.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch12Part1 : List SearchNode := ((frontierN branch12).drop 15).take 7
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch12Part1_dead : branch12Part1.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch12Part2 : List SearchNode := ((frontierN branch12).drop 22).take 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch12Part2_dead : branch12Part2.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch12Part3 : List SearchNode := ((frontierN branch12).drop 26).take 9
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch12Part3_dead : branch12Part3.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch12Part4 : List SearchNode := ((frontierN branch12).drop 35).take 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch12Part4_dead : branch12Part4.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch12Part5 : List SearchNode := ((frontierN branch12).drop 39).take 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch12Part5_dead : branch12Part5.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch12Part6 : List SearchNode := ((frontierN branch12).drop 43).take 5
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch12Part6_dead : branch12Part6.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch12Next : List SearchNode :=
  branch12Part0 ++ branch12Part1 ++ branch12Part2 ++ branch12Part3 ++ branch12Part4 ++ branch12Part5 ++ branch12Part6
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch12Next_dead : branch12Next.any (evaluateN 7) = false := by
  simp only [branch12Next, List.any_append, List.any_cons, List.any_nil, branch12Part0_dead, branch12Part1_dead, branch12Part2_dead, branch12Part3_dead, branch12Part4_dead, branch12Part5_dead, branch12Part6_dead, Bool.or_false, Bool.false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch12_front : frontierN branch12 = branch12Next := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch12_dead : evaluateN 8 branch12 = false := by
  rw [evaluateN_step 5, branch12_front, branch12Next_dead, Bool.or_false]
  rfl
def branch13Part0 : List SearchNode := ((frontierN branch13).drop 0).take 15
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch13Part0_dead : branch13Part0.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch13Part1 : List SearchNode := ((frontierN branch13).drop 15).take 10
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch13Part1_dead : branch13Part1.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch13Part2 : List SearchNode := ((frontierN branch13).drop 25).take 8
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch13Part2_dead : branch13Part2.any (evaluateN 7) = false := by
  rw [← tightNode_eq 7]
  decide +kernel
def branch13Next : List SearchNode :=
  branch13Part0 ++ branch13Part1 ++ branch13Part2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch13Next_dead : branch13Next.any (evaluateN 7) = false := by
  simp only [branch13Next, List.any_append, List.any_cons, List.any_nil, branch13Part0_dead, branch13Part1_dead, branch13Part2_dead, Bool.or_false, Bool.false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch13_front : frontierN branch13 = branch13Next := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem branch13_dead : evaluateN 8 branch13 = false := by
  rw [evaluateN_step 5, branch13_front, branch13Next_dead, Bool.or_false]
  rfl
def tab0 : List (ℕ × ℕ × List W) :=
  [(2, 0x0, [0x20183a8c01200099, 0x465c07080409840, 0x1b82050302122204, 0x105801e120800100, 0x5a20010c92c0099, 0x2a000e0a04409c60, 0x5f00412136206]),
   (1, 0x0, [0x18008000000000, 0x20183a8c01200099, 0x465c07080409840, 0x1b82050302122204, 0x105801e120800100, 0x5a20010c92c0099, 0x2a000e0a04409c60, 0x5f00412136206]),
   (1, 0x0, [0x1200099, 0x20183a8c01200099, 0x465c07080409840, 0x1b82050302122204, 0x105801e120800100, 0x5a20010c92c0099, 0x2a000e0a04409c60, 0x5f00412136206]),
   (1, 0x0, [0x20000a0800000000, 0x20183a8c01200099, 0x465c07080409840, 0x1b82050302122204, 0x105801e120800100, 0x5a20010c92c0099, 0x2a000e0a04409c60, 0x5f00412136206]),
   (1, 0x0, [0x3b9a3f8f0332229d, 0x20183a8c01200099, 0x465c07080409840, 0x1b82050302122204, 0x105801e120800100, 0x5a20010c92c0099, 0x2a000e0a04409c60, 0x5f00412136206]),
   (1, 0x0, [0x30583bed21a00199, 0x20183a8c01200099, 0x465c07080409840, 0x1b82050302122204, 0x105801e120800100, 0x5a20010c92c0099, 0x2a000e0a04409c60, 0x5f00412136206]),
   (3, 0x0, [0x25ba3a9cc92c0099, 0x465c07080409840, 0x1b82050302122204, 0x105801e120800100, 0x2a000e0a04409c60, 0x5f00412136206])]
def tab1 : List (ℕ × ℕ × List W) :=
  [(2, 0x0, [0x25ba3a9cc92c0099, 0x20183a8c01200099, 0x465c07080409840, 0x1b82050302122204, 0x105801e120800100, 0x2a000e0a04409c60, 0x5f00412136206]),
   (2, 0x0, [0x25ba3a9cc92c0099, 0x465c07080409840, 0x1b82050302122204, 0x105801e120800100, 0x5a20010c92c0099, 0x2a000e0a04409c60, 0x5f00412136206]),
   (1, 0x0, [0x25ba3a9cc92c0099, 0x20183a8c01200099, 0x465c07080409840, 0x1b82050302122204, 0x105801e120800100, 0x5a20010c92c0099, 0x2a000e0a04409c60, 0x5f00412136206]),
   (1, 0x0, [0x201dfa8c1333629f, 0x20183a8c01200099, 0x465c07080409840, 0x1b82050302122204, 0x105801e120800100, 0x5a20010c92c0099, 0x2a000e0a04409c60, 0x5f00412136206]),
   (2, 0x0, [0x3a580feb24c09d60, 0x20183a8c01200099, 0x465c07080409840, 0x1b82050302122204, 0x105801e120800100, 0x5a20010c92c0099, 0x5f00412136206]),
   (1, 0x0, [0x3a580feb24c09d60, 0x20183a8c01200099, 0x465c07080409840, 0x1b82050302122204, 0x105801e120800100, 0x5a20010c92c0099, 0x2a000e0a04409c60, 0x5f00412136206]),
   (1, 0x0, [0x2a05fe0e1653fe66, 0x20183a8c01200099, 0x465c07080409840, 0x1b82050302122204, 0x105801e120800100, 0x5a20010c92c0099, 0x2a000e0a04409c60, 0x5f00412136206])]
def table : List (ℕ × ℕ × List W) := tab0 ++ tab1
def startPart0 : List SearchNode :=
  [(1, mask0, [mask2, mask42, mask16, mask31, mask26, mask19, mask52, mask7])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem startPart0_dead : startPart0.any (evaluateN 8) = false := by
  decide +kernel
def startPart1 : List SearchNode :=
  [(1, mask0, [mask53, mask42, mask16, mask31, mask26, mask19, mask52, mask7])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem startPart1_dead : startPart1.any (evaluateN 8) = false := by
  decide +kernel
def startNext : List SearchNode :=
  [branch2] ++ [branch3] ++ startPart0 ++ [branch4] ++ [branch5] ++ [branch6] ++ [branch7] ++ [branch8] ++ [branch9] ++ [branch10] ++ [branch11] ++ [branch12] ++ [branch13] ++ startPart1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem startNext_dead : startNext.any (evaluateN 8) = false := by
  simp only [startNext, List.any_append, List.any_cons, List.any_nil, branch2_dead, branch3_dead, startPart0_dead, branch4_dead, branch5_dead, branch6_dead, branch7_dead, branch8_dead, branch9_dead, branch10_dead, branch11_dead, branch12_dead, branch13_dead, startPart1_dead, Bool.or_false, Bool.false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem roots_accounted : table.map asNode = startNext := by
  decide +kernel
theorem leaf_all : table.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  apply batch_clear
  rw [roots_accounted]
  exact startNext_dead
def optT (e last : ℕ) (ws : List W) : Bool := if (e, last, ws) ∈ table then false else optimized 8 e last ws
theorem optT_eq : optT = optimized 8 := by
  funext e last ws
  unfold optT
  split_ifs with h
  · have hc := List.all_eq_true.mp leaf_all _ h
    dsimp only at hc
    revert hc
    cases optimized 8 e last ws <;> simp
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem clear_roots : starts.all (fun pool => pool.sublists.all (fun ws =>
    decide (9 < ws.length) || (cuts ws != -1) || !(optT (9 - ws.length) 0 ws))) = true := by
  decide +kernel
theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 9)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨pool,hpool,hb⟩ := orbit_roots (pad_build (get_build C hm hr) hs)
  obtain ⟨gs,hlen,hord,S,hsub,hl⟩ := normalize_build BitVec.toNat hb
  let l := pool.filter (fun w => decide (w ∈ S))
  have hmem : l ∈ pool.sublists := List.mem_sublists.mpr List.filter_sublist
  have valid := List.all_eq_true.mp (List.all_eq_true.mp clear_roots pool hpool) l hmem
  have unique : starts.all (fun l => decide l.Nodup) = true := by decide +kernel
  have hn : pool.Nodup := of_decide_eq_true (List.all_eq_true.mp unique pool hpool)
  have hnd : l.Nodup := hn.filter _
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hsub h),h⟩⟩
  have card := chain_card hl
  rw [← hlS, List.toFinset_card_of_nodup hnd] at card
  have cov : cuts l = -1 := cuts_full (hlS ▸ hl)
  have yes := optimized_complete 8 l (9 - l.length) 0 gs hnd hlen (by omega) hord (hlS ▸ hl)
  rw [← optT_eq] at yes
  have len : decide (9 < l.length) = false := by simp; omega
  have cut : (cuts l != -1) = false := by simp [cov]
  rw [len,cut,yes] at valid
  exact Bool.noConfusion valid
end Unit124102.Prior6337
theorem Unit124102.Packed6337 : ¬ PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 4 => (1981 : Nat).testBit (4*u.val+v.val)) 9 := by
  rintro ⟨C,hm,hs,hr⟩
  exact Unit124102.Prior6337.no_small C hm hs hr
namespace Unit124102.FiniteModel
def packed {n m : Nat} (bits : Nat) (u : Fin n) (v : Fin m) : Bool :=
  bits.testBit (m * u.val + v.val)
def bin (andGate : Bool) (a b : Nat) : Nat := if andGate then a &&& b else a ||| b
inductive Gen (target : Nat) : Nat → List Nat → Prop
  | done {pool} (h : target ∈ pool) : Gen target 0 pool
  | step {n pool a b} (andGate : Bool) (ha : a ∈ pool) (hb : b ∈ pool)
      (nonzero : bin andGate a b ≠ 0) (nontop : bin andGate a b ≠ 68719476735)
      (next : Gen target n (bin andGate a b :: pool)) : Gen target (n+1) pool
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
abbrev Mask := BitVec 36
def pins : List Mask := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def gateMask (g : Gate) (w : List Mask) : Mask :=
  match g.op with
  | .and => (g.inputs.map (fun i => w.getD i 0)).foldr (· &&& ·) (-1)
  | _ => (g.inputs.map (fun i => w.getD i 0)).foldr (· ||| ·) 0
def maskStep (w : List Mask) (g : Gate) : List Mask := w ++ [gateMask g w]
private def bit (p : Fin 36) (x : Mask) : Bool := x.getLsbD p.val
private theorem bit_read (p : Fin 36) (w : List Mask) (i : Nat) :
    bit p (w.getD i 0)=(w.map (bit p)).getD i false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[i]? <;> simp [bit]
private theorem fold_and (p : Fin 36) (xs : List Mask) :
    bit p (xs.foldr (· &&& ·) (-1)) = xs.all (bit p) := by
  induction xs with
  | nil => exact (by decide : ∀ i : Fin 36, bit i (-1) = true) p
  | cons a as ih =>
    simpa only [List.foldr_cons,bit,BitVec.getLsbD_and,List.all_cons] using
      congrArg (fun b => bit p a && b) ih
private theorem fold_or (p : Fin 36) (xs : List Mask) :
    bit p (xs.foldr (· ||| ·) 0) = xs.any (bit p) := by
  induction xs with
  | nil => simp [bit]
  | cons a as ih =>
    simpa only [List.foldr_cons,bit,BitVec.getLsbD_or,List.any_cons] using
      congrArg (fun b => bit p a || b) ih
private def boolStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]
private theorem step_bits (p : Fin 36) (w : List Mask) (g : Gate)
    (ok : g.op=.and ∨ g.op=.or) : (maskStep w g).map (bit p)=boolStep (w.map (bit p)) g := by
  simp only [maskStep,boolStep,List.map_append,List.map_cons,List.map_nil]
  apply congrArg (fun a => w.map (bit p) ++ [a])
  rcases ok with he|he
  · unfold gateMask
    rw [he,fold_and]
    simp only [GateOp.eval,List.all_map,Function.comp_def,id_eq,bit_read]
  · unfold gateMask
    rw [he,fold_or]
    simp only [GateOp.eval,List.any_map,Function.comp_def,id_eq,bit_read]
private theorem fold_bits (gs : List Gate) (p : Fin 36) (w : List Mask)
    (ok : ∀ g ∈ gs, g.op=.and ∨ g.op=.or) :
    (gs.foldl maskStep w).map (bit p)=gs.foldl boolStep (w.map (bit p)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih (maskStep w g) (fun a h => ok a (List.mem_cons_of_mem _ h)),
        step_bits p w g (ok g List.mem_cons_self)]
theorem circuit_output (C : Circuit) (hm : Monotone2 C) (hr : Represents (@packed 6 6 653341883) C) :
    (C.gates.foldl maskStep pins).getD C.output 0 = (653341883:Mask) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let p : Fin 36 := ⟨i,hi⟩
  let row (j : Fin 36) := Fin.ofNat 6 (j.val/6)
  let col (j : Fin 36) := Fin.ofNat 6 (j.val % 6)
  have start : ∀ j : Fin 36, pins.map (bit j)=oneEach (row j) (col j) := by decide +kernel
  have final : ∀ j : Fin 36, packed 653341883 (row j) (col j)=bit j (653341883 : Mask) := by decide +kernel
  change bit p _ = bit p _
  rw [bit_read,fold_bits _ p pins (fun g h => (hm g h).1),start]
  change C.eval (oneEach (row p) (col p)) = _
  rw [hr,final]
@[local simp] private theorem bvAndTop (x : Mask) : x &&& (68719476735#36) = x := BitVec.and_allOnes
@[local simp] private theorem bvTopAnd (x : Mask) : (68719476735#36) &&& x = x := BitVec.allOnes_and
@[local simp] private theorem bvOrTop (x : Mask) : x ||| (68719476735#36) = 68719476735#36 := BitVec.or_allOnes
@[local simp] private theorem bvTopOr (x : Mask) : (68719476735#36) ||| x = 68719476735#36 := BitVec.allOnes_or
private def InPool (pool : List Nat) (x : Mask) : Prop :=
  x = 0 ∨ x = -1 ∨ x.toNat ∈ pool
private theorem avail_append {p : List Nat} {a : Mask} (h : InPool p a) (x : Nat) :
    InPool (x :: p) a :=
  h.imp_right (Or.imp_right (List.mem_cons_of_mem x))
private theorem new_binary (c : Bool) (a b : Mask) {p : List Nat}
    (ha : InPool p a) (hb : InPool p b) :
    let v := if c then a &&& b else a ||| b
    InPool p v ∨ (a.toNat ∈ p ∧ b.toNat ∈ p ∧ v.toNat = bin c a.toNat b.toNat) := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> cases c <;>
    simp_all [InPool, bin]
private theorem getpool {p : List Nat} {w : List Mask}
    (hw : ∀ a ∈ w, InPool p a) (i : Nat) : InPool p (w.getD i 0) := by
  by_cases hi : i < w.length
  · simp [List.getD_eq_getElem?_getD, hi, hw _ (List.getElem_mem hi)]
  · simp [List.getD_eq_getElem?_getD, hi, InPool]
private theorem gate_choice (g : Gate) (w : List Mask) (pool : List Nat)
    (hw : ∀ a ∈ w, InPool pool a)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set _) ∧ g.inputs.length ≤ 2) :
    InPool pool (gateMask g w) ∨
      ∃ (c : Bool) (a b : Nat), a ∈ pool ∧ b ∈ pool ∧
        (gateMask g w).toNat = bin c a b := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, len⟩ := hg
  rcases hop with (rfl | rfl) <;> cases ins with
  | nil => simp [gateMask, InPool]
  | cons i tail =>
    cases tail with
    | nil =>
      left
      simpa [gateMask] using getpool hw i
    | cons j tail =>
      cases tail with
      | cons k rem => simp at len
      | nil =>
        first
        | have h := new_binary true _ _ (getpool hw i) (getpool hw j)
          rcases h with h | ⟨ha, hb, h⟩
          · left; simpa [gateMask] using h
          · right; exact ⟨true, _, _, ha, hb, by simpa [gateMask] using h⟩
        | have h := new_binary false _ _ (getpool hw i) (getpool hw j)
          rcases h with h | ⟨ha, hb, h⟩
          · left; simpa [gateMask] using h
          · right; exact ⟨false, _, _, ha, hb, by simpa [gateMask] using h⟩
private theorem collect_gen (gs : List Gate) (w : List Mask) (pool : List Nat) (out : Nat)
    (hm : Monotone2 ⟨gs, 0⟩) (hw : ∀ a ∈ w, InPool pool a)
    (hfinal : (gs.foldl maskStep w).getD out 0 = (653341883 : Mask)) :
    ∃ u ≤ gs.length, Gen 653341883 u pool := by
  induction gs generalizing w pool with
  | nil =>
    have h := getpool hw out
    change w.getD out 0 = (653341883 : Mask) at hfinal
    rw [hfinal] at h
    exact ⟨0, by simp, .done ((h.resolve_left (by decide)).resolve_left (by decide))⟩
  | cons g gs ih =>
    have hg := hm g List.mem_cons_self
    have ht : Monotone2 ⟨gs, 0⟩ := fun k hk => hm k (List.mem_cons_of_mem _ hk)
    by_cases known : InPool pool (gateMask g w)
    · have hstep : ∀ x ∈ maskStep w g, InPool pool x := by
        intro x hx
        rcases List.mem_append.mp hx with old | new
        · exact hw _ old
        · exact List.mem_singleton.mp new ▸ known
      obtain ⟨u, hu, h⟩ := ih _ _ ht hstep hfinal
      exact ⟨u, by simp; omega, h⟩
    · obtain ⟨c, a, b, ha, hb, hz⟩ := (gate_choice g w pool hw hg).resolve_left known
      have nonzero : bin c a b ≠ 0 := by
        intro h; apply known; left; apply BitVec.eq_of_toNat_eq; rw [hz,h]; rfl
      have nontop : bin c a b ≠ 68719476735 := by
        intro h; apply known; right; left; apply BitVec.eq_of_toNat_eq; rw [hz,h]; rfl
      have hstep : ∀ x ∈ maskStep w g, InPool (bin c a b :: pool) x := by
        intro x hx
        rcases List.mem_append.mp hx with old | new
        · exact avail_append (hw _ old) _
        · obtain rfl := List.mem_singleton.mp new
          exact Or.inr (Or.inr (hz ▸ List.mem_cons_self))
      obtain ⟨u, hu, h⟩ := ih _ _ ht hstep hfinal
      exact ⟨u+1, by simp; omega, .step c ha hb nonzero nontop h⟩
def reducedPins : List Mask := [63, 4032, 258048, 16515072, 1056964608, 0, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def start : List Nat := [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
private theorem listReadMono {x y : List Bool} (h : List.Forall₂ (· ≤ ·) x y) (i : Nat) :
    x.getD i false ≤ y.getD i false := by
  induction h generalizing i with
  | nil => simp
  | cons hxy htail ih => cases i <;> simp_all
private theorem gateBoolMono {x y : List Bool} (h : List.Forall₂ (· ≤ ·) x y) (g : Gate)
    (hg : g.op=.and ∨ g.op=.or) : List.Forall₂ (· ≤ ·) (boolStep x g) (boolStep y g) := by
  apply List.rel_append h
  apply List.Forall₂.cons _ .nil
  rcases hg with he | he <;> rw [he]
  · simp only [GateOp.eval,List.all_map,Function.comp_def,id_eq]
    intro hx
    rw [List.all_eq_true] at hx ⊢
    exact fun i hi => listReadMono h i (hx i hi)
  · simp only [GateOp.eval,List.any_map,Function.comp_def,id_eq]
    intro hx
    rw [List.any_eq_true] at hx ⊢
    obtain ⟨i,hi,hy⟩ := hx
    exact ⟨i,hi,listReadMono h i hy⟩
private theorem foldBoolMono (gs : List Gate) {x y : List Bool} (h : List.Forall₂ (· ≤ ·) x y)
    (ok : ∀ g ∈ gs, g.op=.and ∨ g.op=.or) :
    List.Forall₂ (· ≤ ·) (gs.foldl boolStep x) (gs.foldl boolStep y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih => apply ih (gateBoolMono h g (ok g List.mem_cons_self))
                    exact fun a ha => ok a (List.mem_cons_of_mem _ ha)
private theorem clearRow {C : Circuit} (hm : Monotone2 C) (hr : Represents (@packed 6 6 653341883) C) :
    (C.gates.foldl maskStep reducedPins).getD C.output 0 = (653341883 : Mask) := by
  have old := circuit_output C hm hr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let p : Fin 36 := ⟨i,hi⟩
  have ok := fun g h => (hm g h).1
  change bit p _ = bit p _
  replace old := congrArg (bit p) old
  rw [bit_read,fold_bits _ _ _ ok] at old ⊢
  by_cases hp : p.val < 30
  · have h : ∀ j : Fin 36, j.val < 30 → reducedPins.map (bit j) = pins.map (bit j) := by decide +kernel
    rw [h p hp, old]
  · have h : ∀ j : Fin 36, List.Forall₂ (· ≤ ·) (reducedPins.map (bit j)) (pins.map (bit j)) := by decide +kernel
    have zero : ∀ j : Fin 36, ¬j.val < 30 → bit j (653341883 : Mask) = false := by decide +kernel
    have v := listReadMono (foldBoolMono _ (h p) ok) C.output
    rw [old,zero p hp] at v
    rw [zero p hp]; exact le_antisymm v (by simp)
theorem reduced_gen {C : Circuit} (hm : Monotone2 C) (hr : Represents (@packed 6 6 653341883) C) :
    ∃ u ≤ C.size, Gen 653341883 u start := by
  have hp : ∀ x ∈ reducedPins, InPool start x := by
    intro x hx
    simp only [reducedPins,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [InPool,start]
  exact collect_gen C.gates reducedPins start C.output hm hp (clearRow hm hr)
def keep (k : Bool) (a : Nat) (xs : List Nat) := if k then a :: xs else xs
inductive Run (target : Nat) : Nat → List Nat → Prop
  | done : Run target 0 [target]
  | perm {n xs ys} (h : xs.Perm ys) (run : Run target n xs) : Run target n ys
  | step {n rest a b} (andGate ka kb : Bool)
      (valid : bin andGate a b ∉ a::b::rest ∧ bin andGate a b ≠ 0 ∧ bin andGate a b ≠ 68719476735)
      (next : Run target n (bin andGate a b :: keep ka a (keep kb b rest))) :
      Run target (n+1) (a :: b :: rest)
private theorem splitOut (x : Nat) (rs : List Nat) :
    rs.Perm (keep (decide (x ∈ rs)) x (rs.erase x)) := by
  by_cases h : x ∈ rs
  · simpa [keep,h] using List.perm_cons_erase h
  · simp [keep,h,List.erase_of_not_mem h]
private theorem keep_perm (k : Bool) (a : Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    (keep k a xs).Perm (keep k a ys) := by
  cases k
  · exact h
  · exact h.cons a
theorem trim {target n pool} (proof : Gen target n pool) :
    ∃ t ≤ n, ∃ xs : List Nat, xs ⊆ pool ∧ xs.Nodup ∧ Run target t xs := by
  induction proof with
  | done h => exact ⟨0, Nat.le_refl _, [_], by simpa, by simp, .done⟩
  | @step n pool a b c ha hb nonzero nontop _ ih =>
    obtain ⟨t, ht, xs, sub, unique, run⟩ := ih
    let z := bin c a b
    by_cases needed : z ∈ xs
    · by_cases old : z ∈ pool
      · exact ⟨t,by omega,xs,fun w hw => (List.mem_cons.mp (sub hw)).elim (fun e => e ▸ old) id,unique,run⟩
      have diff : a ≠ b := by
        rintro rfl
        cases c <;> simp [z,bin] at old <;> contradiction
      let tail := xs.erase z
      have unTail : tail.Nodup := unique.erase _
      have subTail : tail ⊆ pool := by
        intro w hw
        obtain ⟨other, mem⟩ := unique.mem_erase_iff.mp hw
        exact (List.mem_cons.mp (sub mem)).resolve_left other
      let tA := tail.erase a
      let rest := tA.erase b
      have unA : tA.Nodup := unTail.erase _
      have unRest : rest.Nodup := unA.erase _
      have noA : a ∉ rest := fun h => (unTail.mem_erase_iff.mp (List.mem_of_mem_erase h)).1 rfl
      have noB : b ∉ rest := fun h => (unA.mem_erase_iff.mp h).1 rfl
      have subRest : rest ⊆ pool := fun _ h => subTail (List.mem_of_mem_erase (List.mem_of_mem_erase h))
      let ka := decide (a ∈ tail)
      let kb := decide (b ∈ tA)
      have split : tail.Perm (keep ka a (keep kb b rest)) :=
        (splitOut a tail).trans (keep_perm ka a (splitOut b tA))
      have post : Run target t (z :: keep ka a (keep kb b rest)) :=
        .perm ((List.perm_cons_erase needed).trans <| split.cons z) run
      refine ⟨t+1,by omega,a::b::rest,?_,?_,.step c ka kb ⟨fun hh => old (by rcases List.mem_cons.mp hh with eq | hh; simpa only [z,eq] using ha; rcases List.mem_cons.mp hh with eq | hh; simpa only [z,eq] using hb; exact subRest hh),nonzero,nontop⟩ post⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ha
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hb
        · exact subRest hw
      · simpa [List.nodup_cons,diff,noA,noB] using unRest
    · refine ⟨t,by omega,xs,?_,unique,run⟩
      intro w hw
      exact (List.mem_cons.mp (sub hw)).resolve_left (fun h => needed (by simpa only [z, ← h] using hw))
private theorem bin_witness {a b p q : Nat} (op : Bool)
    (hp : (bin op a b).testBit p = true) (hq : (bin op a b).testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨
    (b.testBit p = true ∧ b.testBit q = false) := by
  cases op <;> simp only [bin,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_or] at hp hq
  all_goals
    cases ap : a.testBit p <;> cases aq : a.testBit q <;> cases bp : b.testBit p <;>
      cases bq : b.testBit q <;> simp_all
private theorem keep_sub {ka kb : Bool} {a b w : Nat} {r : List Nat}
    (h : w ∈ keep ka a (keep kb b r)) : w ∈ a::b::r := by
  cases ka <;> cases kb <;> simp_all [keep]
  tauto
theorem separating {target n ws} (run : Run target n ws) (p q : Nat)
    (hp : target.testBit p = true) (hq : target.testBit q = false) :
    ∃ w ∈ ws, w.testBit p = true ∧ w.testBit q = false := by
  induction run with
  | done => exact ⟨target,by simp,hp,hq⟩
  | perm h _ ih =>
    obtain ⟨w,mem,hpos,hneg⟩ := ih
    exact ⟨w,h.mem_iff.mp mem,hpos,hneg⟩
  | @step n r a b op ka kb _ _ ih =>
    obtain ⟨w,mem,hpos,hneg⟩ := ih
    rcases List.mem_cons.mp mem with rfl | mem
    · rcases bin_witness op hpos hneg with ha | hb
      · exact ⟨a,by simp,ha⟩
      · exact ⟨b,by simp,hb⟩
    · exact ⟨w,keep_sub mem,hpos,hneg⟩
def goal : Nat := 653341883
def positives : List Nat := [0, 1, 3, 4, 5, 7, 10, 12, 13, 16, 20, 21, 22, 23, 25, 26, 29]
def negatives : List Nat := [2, 6, 8, 9, 11, 14, 15, 17, 18, 19, 24, 27, 28, 30, 31, 32, 33, 34, 35]
def separates (ws : List Nat) : Bool :=
  positives.all fun p => negatives.all fun q =>
    ws.any fun w => w.testBit p && !(w.testBit q)
theorem separates_iff {ws : List Nat} :
    separates ws = true ↔ ∀ p ∈ positives, ∀ q ∈ negatives,
      ∃ w ∈ ws, w.testBit p = true ∧ w.testBit q = false := by
  simp [separates,List.all_eq_true,List.any_eq_true]
theorem step_separates {n ws} (run : Run goal n ws) : separates ws = true := by
  apply separates_iff.mpr
  intro p hpos q hneg
  have ap : positives.all (goal.testBit ·) = true := by decide
  have aq : negatives.all (fun q => !(goal.testBit q)) = true := by decide
  exact separating run p q (List.all_eq_true.mp ap p hpos) (by simpa using List.all_eq_true.mp aq q hneg)
theorem needed_pins {n xs} (sub : xs ⊆ start) (run : Run goal n xs) :
    start ⊆ xs := by
  have cert : start.all (fun x => positives.any fun p => negatives.any fun q =>
      start.all fun w => !(w.testBit p && !(w.testBit q)) || (w == x)) = true := by decide +kernel
  intro x hx
  obtain ⟨p,hp,qp⟩ := List.any_eq_true.mp (List.all_eq_true.mp cert x hx)
  obtain ⟨q,hq,wq⟩ := List.any_eq_true.mp qp
  obtain ⟨w,hw,wp,wfalse⟩ := separates_iff.mp (step_separates run) p hp q hq
  have same : w = x := by simpa [wp,wfalse] using List.all_eq_true.mp wq w (sub hw)
  simpa [← same] using hw
theorem run_of_circuit {C : Circuit} (hm : Monotone2 C) (hr : Represents (@packed 6 6 653341883) C) :
    ∃ t ≤ C.size, Run goal t start := by
  obtain ⟨n,hn,g⟩ := reduced_gen hm hr
  obtain ⟨t,ht,xs,subset,nodup,run⟩ := trim g
  have both := needed_pins subset run
  have pm : start.Perm xs :=
    (List.perm_ext_iff_of_nodup (by decide) nodup).mpr fun _ => ⟨fun h => both h, fun h => subset h⟩
  exact ⟨t,ht.trans hn,.perm pm.symm run⟩
end Unit124102.FiniteModel
namespace Unit124102.ProjectedBudget
open Unit124102.FiniteModel
def pin (d w : Nat) := d &&& w
def isConst (d w : Nat) : Bool := decide (pin d w = 0 ∨ pin d w = d)
def count (d : Nat) (ws : List Nat) := (ws.filter (isConst d)).length
def available (d : Nat) (pool : List Nat) (w : Nat) : Prop := w = 0 ∨ w = d ∨ w ∈ pool
inductive Build (d target : Nat) : Nat → List Nat → Prop
  | done {pool} (h : available d pool target) : Build d target 0 pool
  | step {pool n a b} (op : Bool) (ha : available d pool a) (hb : available d pool b)
      (next : Build d target n (bin op a b :: pool)) : Build d target (n+1) pool
theorem pin_bin (d : Nat) (op : Bool) (a b : Nat) :
    pin d (bin op a b) = bin op (pin d a) (pin d b) := by
  cases op <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp [pin,bin,Nat.testBit_and,Nat.testBit_or] <;> grind
theorem pin_idem (d w : Nat) : d &&& pin d w = pin d w := by
  simp [pin,← Nat.and_assoc]
theorem pin_absorb (d w : Nat) : d ||| pin d w = d := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [pin,Nat.testBit_or,Nat.testBit_and] <;> tauto
theorem const_operand {d a b} (op : Bool) (h : isConst d a ∨ isConst d b) :
    available d [pin d a,pin d b] (pin d (bin op a b)) := by
  simp only [isConst,decide_eq_true_eq] at h
  rw [pin_bin]; rcases h with (h|h)|(h|h) <;> cases op <;>
    simp [available,bin,h,pin_idem,pin_absorb,Nat.and_comm (pin d a) d,Nat.or_comm (pin d a) d]
end Unit124102.ProjectedBudget
namespace Unit124102.ForkForm
open Unit124102.FiniteModel
open scoped BigOperators
abbrev Bag := Multiset Nat
def legal (a b w : Nat) := w ≠ a ∧ w ≠ b ∧ w ≠ 0 ∧ w ≠ 68719476735
inductive Flow (target : Nat) : Nat → Bag → Prop
  | done : Flow target 0 {target}
  | merge {k s a b} (op : Bool) (ok : legal a b (bin op a b))
      (next : Flow target k (bin op a b ::ₘ s)) : Flow target k (a ::ₘ b ::ₘ s)
  | fork {k s w} (next : Flow target k (w ::ₘ w ::ₘ s)) : Flow target (k+1) (w ::ₘ s)
theorem explicit_fanout {target n xs} (r : Run target n xs) :
    ∃ f, f + xs.length = n + 1 ∧ Flow target f (xs : Bag) := by
  induction r with
  | done => exact ⟨0,rfl,.done⟩
  | perm p _ ih =>
    obtain ⟨f,eq,run⟩ := ih
    exact ⟨f,p.length_eq ▸ eq,Multiset.coe_eq_coe.mpr p ▸ run⟩
  | @step n rest a b op ka kb ok _ ih =>
    have val : legal a b (bin op a b) := by
      refine ⟨fun h => ok.1 (by simp [h]),fun h => ok.1 (by simp [h]),ok.2⟩
    obtain ⟨f,eq,body⟩ := ih
    cases ka <;> cases kb <;> simp only [keep,Bool.false_eq_true,ite_false,ite_true,List.length_cons,←Multiset.cons_coe] at eq body ⊢
    · exact ⟨f,by omega,.merge op val body⟩
    · refine ⟨f+1,by omega,?_⟩
      rw [Multiset.cons_swap a b]
      apply Flow.fork
      have run := Flow.merge (a:=a) (b:=b) (s:=b ::ₘ (rest:Bag)) op val body
      convert run using 1 <;> simp [←Multiset.singleton_add,add_assoc,add_comm,add_left_comm]
    · refine ⟨f+1,by omega,Flow.fork ?_⟩
      have run := Flow.merge (a:=a) (b:=b) (s:=a ::ₘ (rest:Bag)) op val body
      convert run using 1 <;> simp [←Multiset.singleton_add,add_assoc,add_comm,add_left_comm]
    · refine ⟨f+2,by omega,Flow.fork ?_⟩
      rw [Multiset.cons_swap a b (rest:Bag),Multiset.cons_swap a b]
      apply Flow.fork
      have run := Flow.merge (a:=a) (b:=b) (s:=a ::ₘ b ::ₘ (rest:Bag)) op val body
      convert run using 1 <;> simp [←Multiset.singleton_add,add_assoc,add_comm,add_left_comm]
inductive Tree : Bag → Nat → Prop
  | leaf (x : Nat) : Tree {x} x
  | merge {L R a b} (op : Bool) (ok : legal a b (bin op a b))
      (left : Tree L a) (right : Tree R b) : Tree (L+R) (bin op a b)
inductive Forest : Bag → Bag → Prop
  | nil : Forest 0 0
  | cons {part rest values w} (tree : Tree part w) (forest : Forest rest values) :
      Forest (part+rest) (w ::ₘ values)
theorem raw_forest (s : Bag) : Forest s s := by
  induction s using Multiset.induction_on with
  | empty => exact .nil
  | cons w s ih => simpa using Forest.cons (.leaf w) ih
theorem extract {leaves roots : Bag} (forest : Forest leaves roots) {v : Nat} (mem : v ∈ roots) :
    ∃ part rest, leaves=part+rest ∧ Tree part v ∧ Forest rest (roots.erase v) := by
  induction forest with
  | nil => simp at mem
  | @cons part rest values w tree forest ih =>
    by_cases equal : v=w
    · subst v;exact ⟨part,rest,rfl,tree,by simpa using forest⟩
    · obtain ⟨a,b,eq,obt,tail⟩ := ih ((Multiset.mem_cons.mp mem).resolve_left equal)
      refine ⟨a,part+b,by rw [eq];ac_rfl,obt,?_⟩
      rw [Multiset.erase_cons_tail _ (Ne.symm equal)]
      exact .cons tree tail
theorem empty_forest {s : Bag} (h : Forest s 0) : s=0 := by
  generalize eq : (0 : Bag) = t at h
  cases h with
  | nil => rfl
  | cons a b => simp at eq
inductive Forked (target : Nat) : Nat → Bag → Prop
  | finish {leaves} (tree : Tree leaves target) : Forked target 0 leaves
  | split {f part rest w} (tree : Tree part w) (next : Forked target f (w ::ₘ w ::ₘ rest)) :
      Forked target (f+1) (part+rest)
end Unit124102.ForkForm
namespace Unit124102.ForkProjection
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.ProjectedBudget
inductive Sequence (top target : Nat) : List Nat → Bag → Prop
  | done : Sequence top target [] {target}
  | merge {fs s a b} (op : Bool) (ok : bin op a b ≠ a ∧ bin op a b ≠ b ∧ bin op a b ≠ 0 ∧ bin op a b ≠ top)
      (next : Sequence top target fs (bin op a b ::ₘ s)) : Sequence top target fs (a ::ₘ b ::ₘ s)
  | copy {fs s w} (next : Sequence top target fs (w ::ₘ w ::ₘ s)) :
      Sequence top target (w::fs) (w ::ₘ s)
theorem label {target k s} (h : Flow target k s) : ∃ fs, fs.length=k ∧ Sequence 68719476735 target fs s := by
  induction h with
  | done => exact ⟨[],rfl,.done⟩
  | merge op ok _ ih => obtain ⟨fs,hl,h⟩ := ih; exact ⟨fs,hl,.merge op ok h⟩
  | fork _ ih => obtain ⟨fs,hl,h⟩ := ih; exact ⟨_::fs,by simp [hl],.copy h⟩
inductive Grouped (target : Nat) : List Nat → Bag → Prop
  | finish {leaves} (tree : Tree leaves target) : Grouped target [] leaves
  | split {f part rest w} (tree : Tree part w) (next : Grouped target f (w ::ₘ w ::ₘ rest)) :
      Grouped target (w::f) (part+rest)
theorem group_seq {target f roots} (h : Sequence 68719476735 target f roots) {leaves} (forest : Forest leaves roots) :
    Grouped target f leaves := by
  induction h generalizing leaves with
  | done =>
    obtain ⟨part,rest,eq,tree,tail⟩ := extract forest (by simp : target ∈ ({target}:Bag))
    have := empty_forest (by simpa using tail)
    exact eq ▸ (by simpa [this] using Grouped.finish tree)
  | @merge f s a b op ok _ ih =>
    obtain ⟨A,rem,eqA,ta,tail⟩ := extract forest (Multiset.mem_cons_self _ _)
    simp only [Multiset.erase_cons_head] at tail
    obtain ⟨B,R,eqB,tb,tail'⟩ := extract tail (Multiset.mem_cons_self _ _)
    simp only [Multiset.erase_cons_head] at tail'
    rw [eqA,eqB,←add_assoc]
    exact ih (.cons (.merge op ok ta tb) tail')
  | @copy f s w _ ih =>
    obtain ⟨part,rest,eq,t,tail⟩ := extract forest (Multiset.mem_cons_self _ _)
    simp only [Multiset.erase_cons_head] at tail
    rw [eq];apply Grouped.split t;apply ih
    simpa using (Forest.cons (.leaf w) (Forest.cons (.leaf w) tail))
theorem tree_into {L w} (tree : Tree L w) {rest t fs}
    (next : Sequence 68719476735 t fs (w ::ₘ rest)) : Sequence 68719476735 t fs (L+rest) := by
  induction tree generalizing rest with
  | leaf x => simpa [Multiset.singleton_add] using next
  | @merge A B a b op legal left right ihL ihR =>
    rw [add_assoc]; apply ihL
    have endStep := Sequence.merge (a := a) (b := b) (s := rest) op legal next
    rw [Multiset.cons_swap] at endStep
    have back := ihR endStep
    simpa [← Multiset.singleton_add,add_comm,add_left_comm,add_assoc] using back
theorem ungroup {t fs s} (h : Grouped t fs s) : Sequence 68719476735 t fs s := by
  induction h with
  | finish term =>
    have endStep : Sequence 68719476735 t [] (t ::ₘ (0:Bag)) := .done
    simpa using tree_into term endStep
  | split tree next ih => exact tree_into tree (.copy ih)
theorem grouped_counterexample {C : PEqualNP.CircuitLowerBounds.Circuit} (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : PEqualNP.Represents.Represents (@packed 6 6 653341883) C) (sm : C.size ≤ 14) :
    ∃ fs, fs.length ≤ 4 ∧ Grouped goal fs (start : Bag) := by
  obtain ⟨n,hn,r⟩ := run_of_circuit hm hr
  obtain ⟨f,cost,h⟩ := explicit_fanout r
  obtain ⟨fs,hlen,seq⟩ := label h
  have h11 : start.length = 11 := by decide
  exact ⟨fs,by omega,group_seq seq (raw_forest _)⟩
end Unit124102.ForkProjection
namespace Unit124102.FullNormalize
open Unit124102.FiniteModel Unit124102.ProjectedBudget
theorem normalize {d t n pool} (prog : Build d t n pool) (hd : d < 68719476735)
    (tn : t ≠ 0 ∧ t ≠ d) {stock : List Nat}
    (supply : ∀ w ∈ pool, available d stock w) (closed : ∀ w ∈ stock, pin d w = w) :
    ∃ k ≤ n, Gen t k stock := by
  induction prog generalizing stock with
  | done atEnd =>
    have ht : t ∈ stock := by
      rcases atEnd with hz|he|mem
      · exact (tn.1 hz).elim
      · exact (tn.2 he).elim
      · rcases supply t mem with hz|he|hs
        · exact (tn.1 hz).elim
        · exact (tn.2 he).elim
        · exact hs
    exact ⟨0,by omega,.done ht⟩
  | @step pool n a b op ha hb _ ih =>
    have go {v} (h : available d pool v) : available d stock v := by
      rcases h with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact supply _ h
    have cl {v} (h : available d stock v) : pin d v = v := by
      rcases h with rfl|rfl|h
      · simp [pin]
      · simp [pin]
      · exact closed _ h
    have ca := cl (go ha)
    have cb := cl (go hb)
    have cw : pin d (bin op a b) = bin op a b := by rw [pin_bin,ca,cb]
    by_cases old : available d stock (bin op a b)
    · obtain ⟨k,hk,path⟩ := ih (stock := stock) (by
        intro w mem; rcases List.mem_cons.mp mem with rfl|mem
        · exact old
        · exact supply _ mem) closed
      exact ⟨k,by omega,path⟩
    · have both : a ∈ stock ∧ b ∈ stock := by
        by_contra! hh
        have hc : isConst d a ∨ isConst d b := by
          have aa := go ha
          have bb := go hb
          simp only [isConst,ca,cb,decide_eq_true_eq]
          unfold available at aa bb
          tauto
        have H := const_operand op hc
        rw [cw,ca,cb] at H
        rcases H with hz|ht|mem
        · exact old (Or.inl hz)
        · exact old (Or.inr (Or.inl ht))
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
          rcases mem with eq|eq
          · exact old (eq.symm ▸ go ha)
          · exact old (eq.symm ▸ go hb)
      have fresh0 : bin op a b ≠ 0 := fun z => old (Or.inl z)
      have lower : bin op a b ≤ d := cw ▸ (Nat.and_le_left (n := d) (m := bin op a b))
      obtain ⟨k,hk,path⟩ := ih (stock := bin op a b::stock) (by
        intro w mem; rcases List.mem_cons.mp mem with rfl|mem
        · exact Or.inr (Or.inr (by simp))
        · rcases supply w mem with hz|ht|here
          · exact Or.inl hz
          · exact Or.inr (Or.inl ht)
          · exact Or.inr (Or.inr (List.mem_cons_of_mem _ here))) (by
        intro w mem; rcases List.mem_cons.mp mem with rfl|mem
        · exact cw
        · exact closed _ mem)
      exact ⟨k+1,by omega,.step op both.1 both.2 fresh0 (by omega) path⟩
end Unit124102.FullNormalize
namespace Unit124102.FullRealise
open Unit124102.FiniteModel
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def wires (gs : List Gate) (x : List Bool) := (Circuit.mk gs 0).wires x
theorem wire_length (gs : List Gate) (x : List Bool) : (wires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [wires,Circuit.wires]
  | cons g gs ih =>
    change (wires gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])).length = _
    rw [ih]; simp; omega
theorem wire_append (gs : List Gate) (g : Gate) (x : List Bool) :
    wires (gs ++ [g]) x = (wires gs x) ++ [g.op.eval (g.inputs.map fun i => (wires gs x).getD i false)] := by
  simp [wires,Circuit.wires,List.foldl_append]
def Stock {r c : Nat} (p : Fin r → Fin c → Nat) (gs : List Gate) (ws : List Nat) :=
  ∀ w ∈ ws, ∃ i < r+c+gs.length, ∀ u v, (wires gs (oneEach u v)).getD i false = w.testBit (p u v)
theorem gen_rep {r c t n ws} (p : Fin r → Fin c → Nat) (h : Gen t n ws) (gs : List Gate)
    (hm : Monotone2 ⟨gs,0⟩) (stock : Stock p gs ws) :
    RepSizeAtMost (fun u v => t.testBit (p u v)) (gs.length+n) := by
  induction h generalizing gs with
  | done ht =>
    obtain ⟨i,_,hi⟩ := stock _ ht
    exact ⟨⟨gs,i⟩,hm,by simp [Circuit.size],hi⟩
  | @step n ws a b op ha hb _ _ _ ih =>
    obtain ⟨ia,hia,ea⟩ := stock _ ha
    obtain ⟨ib,hib,eb⟩ := stock _ hb
    let g : Gate := ⟨if op then .and else .or, [ia, ib]⟩
    have legal : Monotone2 ⟨gs ++ [g],0⟩ := by
      intro gate hgate
      change gate ∈ gs ++ [g] at hgate
      rcases List.mem_append.mp hgate with old|new
      · exact hm gate old
      · have eq : gate = g := List.mem_singleton.mp new
        subst gate; cases op <;> simp [g]
    have stocked : Stock p (gs ++ [g]) (bin op a b :: ws) := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl|old
      · refine ⟨r+c+gs.length, by simp, ?_⟩
        intro u v
        have len : (wires gs (oneEach u v)).length = r+c+gs.length := by simp [wire_length,oneEach]
        rw [wire_append,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),len,Nat.sub_self]
        have hia' := ea u v
        have hib' := eb u v
        simp only [List.getD_eq_getElem?_getD] at hia' hib'
        cases op <;> simp [g,bin,GateOp.eval,hia',hib',Nat.testBit_and,Nat.testBit_or]
      · obtain ⟨i,hi,hw⟩ := stock _ old
        refine ⟨i,by simp; omega,?_⟩
        intro u v
        have len : (wires gs (oneEach u v)).length = r+c+gs.length := by simp [wire_length,oneEach]
        rw [wire_append,List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega),← List.getD_eq_getElem?_getD]
        exact hw u v
    have fin := ih (gs ++ [g]) legal stocked
    convert fin using 1 <;> simp <;> omega
end Unit124102.FullRealise
namespace Unit124102.Packed
open Unit124102.FiniteModel
def sample : List Nat → Nat → Nat
  | [], _ => 0
  | i::is, w => Nat.bit (w.testBit i) (sample is w)
theorem sample_bit (is : List Nat) (w k : Nat) :
    (sample is w).testBit k = ((is[k]?).map w.testBit).getD false := by
  induction is generalizing k with
  | nil => simp [sample]
  | cons i is ih =>
    cases k with
    | zero => simp [sample,Nat.testBit_bit_zero]
    | succ k => simpa [sample,Nat.testBit_bit_succ] using ih k
theorem sample_bin (is : List Nat) (op : Bool) (a b : Nat) :
    sample is (bin op a b) = bin op (sample is a) (sample is b) := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases op <;> simp only [bin, Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_or,sample_bit]
  all_goals cases h : is[k]? <;> simp [Nat.testBit_and,Nat.testBit_or]
end Unit124102.Packed
namespace Unit124102.ProjectedBudget
open Unit124102.FiniteModel
def Improves (goal x y : Nat) : Prop :=
  ∀ i, x.testBit i = goal.testBit i → y.testBit i = goal.testBit i
theorem improves_refl (goal x : Nat) : Improves goal x x := fun _ h => h
theorem improves_goal {goal x : Nat} (h : Improves goal goal x) : x = goal := by
  apply Nat.eq_of_testBit_eq
  exact fun i => h i rfl
theorem improves_gate {goal a b x y : Nat} (op : Bool)
    (h : Improves goal a x) (k : Improves goal b y) :
    Improves goal (bin op a b) (bin op x y) := by
  intro i
  have hx := h i
  have hy := k i
  cases op <;> simp [bin, Nat.testBit_and, Nat.testBit_or] <;>
    cases hg : goal.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;>
    cases hxx : x.testBit i <;> cases hyy : y.testBit i <;> simp_all
end Unit124102.ProjectedBudget
namespace Unit124102.SignedFork
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.ForkProjection Unit124102.ProjectedBudget
def usable (d w : Nat) : Bool := decide (w ≠ 0 ∧ w ≠ d)
def load (d : Nat) (s : Bag) := (s.filter fun w => usable d w = true).card
private theorem load_cons (d w : Nat) (s : Bag) : load d (w ::ₘ s) = (usable d w).toNat + load d s := by
  cases h : usable d w <;> simp [load,h,Nat.add_comm]
def CanMake (d t n : Nat) (s : Bag) : Prop := ∀ p : List Nat, (∀ w ∈ s, available d p w) → Build d t n p
theorem good_of_bits {t x y : Nat} (h : (x ^^^ t) ||| (y ^^^ t) = x ^^^ t) : Improves t x y := by
  intro i hi
  have hh := congrArg (fun w : Nat => w.testBit i) h
  change ((x ^^^ t) ||| (y ^^^ t)).testBit i = (x ^^^ t).testBit i at hh
  simp only [Nat.testBit_or,Nat.testBit_xor] at hh
  cases ht : t.testBit i <;> cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
theorem rel_map_selected (R : Nat → Nat → Prop) (f : Nat → Nat) (s : Bag)
    (h : ∀ x ∈ s, R x (f x)) : Multiset.Rel R s (s.map f) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons]
    exact Multiset.rel_cons_left.mpr ⟨_,_,h a (by simp),ih (fun x hx => h x (by simp [hx])),rfl⟩
end Unit124102.SignedFork
namespace Unit124102.SignedFork
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.ForkProjection Unit124102.ProjectedBudget
theorem discounted_pull {tt orig d t fs s} (path : Sequence tt orig fs s) (pull : Nat → Nat)
    (hom : ∀ op x y, pull (bin op x y) = bin op (pull x) (pull y)) (endval : pull orig = t)
    (nt : t ≠ 0 ∧ t ≠ d) (skip : Nat → Bool) (reset : Nat → Nat)
    (free_wire : ∀ w, skip w = true → Improves t (pull w) (reset w) ∧ (reset w = 0 ∨ reset w = d)) {y : Bag}
    (matching : Multiset.Rel (fun a b => Improves t (pull a) b ∧ pin d b = b) s y) :
    ∃ k, k+1 ≤ load d y + (fs.filter fun w => !skip w).length ∧ CanMake d t k y := by
  induction path generalizing y with
  | done =>
    change Multiset.Rel _ (orig ::ₘ 0) y at matching
    obtain ⟨v,rest,hv,hr,rfl⟩ := Multiset.rel_cons_left.mp matching
    have emp : rest = 0 := by simpa using hr
    subst rest
    have eq : v=t := improves_goal (endval ▸ hv.1)
    subst v
    refine ⟨0,by simp [load_cons,load,usable,nt],fun p hs => .done (hs t (by simp))⟩
  | @copy fs s w next ih =>
    obtain ⟨v,rest,hv,hr,rfl⟩ := Multiset.rel_cons_left.mp matching
    by_cases sk : skip w = true
    · obtain ⟨im,constant⟩ := free_wire w sk
      have pinned : pin d (reset w) = reset w := by rcases constant with h|h <;> simp [h,pin]
      have zero : usable d (reset w) = false := by rcases constant with h|h <;> simp [h,usable]
      have twice := Multiset.rel_cons_left.mpr ⟨reset w,reset w ::ₘ rest,⟨im,pinned⟩,Multiset.rel_cons_left.mpr ⟨reset w,rest,⟨im,pinned⟩,hr,rfl⟩,rfl⟩
      obtain ⟨k,hk,go⟩ := ih twice
      refine ⟨k,?_,?_⟩
      · simp only [load_cons,zero,Bool.toNat_false,Nat.zero_add] at hk
        simp [load_cons,List.filter_cons,sk];omega
      · intro p hs; apply go p; intro z hz
        rcases (by simpa using hz : z = reset w ∨ z ∈ rest) with rfl|mem
        · exact constant.elim Or.inl (fun hd => Or.inr (Or.inl hd))
        · exact hs z (by simp [mem])
    · have no : skip w = false := by simpa using sk
      have twice := Multiset.rel_cons_left.mpr ⟨v,v ::ₘ rest,hv,Multiset.rel_cons_left.mpr ⟨v,rest,hv,hr,rfl⟩,rfl⟩
      obtain ⟨k,hk,go⟩ := ih twice
      refine ⟨k,?_,fun p hs => go p (fun z hz => hs z (by simpa using hz))⟩
      simp only [load_cons] at *
      cases h : usable d v <;> simp [h,List.filter_cons,no] at * <;> omega
  | @merge fs s a b op legal next ih =>
    obtain ⟨x,rem,hx,hr,rfl⟩ := Multiset.rel_cons_left.mp matching
    obtain ⟨z,rest,hz,hr2,rfl⟩ := Multiset.rel_cons_left.mp hr
    let v := bin op x z
    have hv : Improves t (pull (bin op a b)) v ∧ pin d v = v := by
      refine ⟨?_,?_⟩
      · rw [hom]; exact improves_gate op hx.1 hz.1
      · simp [v,pin_bin,hx.2,hz.2]
    obtain ⟨k,hk,go⟩ := ih (Multiset.rel_cons_left.mpr ⟨v,rest,hv,hr2,rfl⟩)
    by_cases free : available d [x,z] v
    · refine ⟨k,?_,?_⟩
      · simp only [load_cons] at *
        by_cases h : usable d x = false ∧ usable d z = false
        · have vz : usable d v = false := by
            rcases h with ⟨ha,hb⟩;simp [usable] at ha hb ⊢; rcases eq_or_ne x 0 with rfl|nx <;> rcases eq_or_ne z 0 with rfl|nz <;> cases op <;> simp_all [v,bin]
          simp_all
        · cases ha : usable d x <;> cases hb : usable d z <;> cases hc : usable d v <;> simp_all <;> omega
      · intro p hs; apply go p; intro w hw; rcases Multiset.mem_cons.mp hw with rfl|inR
        · rcases free with h|h|h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · apply hs v
            rcases List.mem_cons.mp h with he | he
            · rw [he];simp
            · rw [List.mem_singleton.mp he];simp
        · exact hs w (by simp [inR])
    · have both : usable d x = true ∧ usable d z = true := by
        have H : ¬ (isConst d x = true ∨ isConst d z = true) := by
          intro H; have h := const_operand op H;rw [hx.2,hz.2] at h; exact free (hv.2 ▸ h)
        simpa [usable,isConst,hx.2,hz.2,not_or] using H
      refine ⟨k+1,?_,?_⟩
      · simp only [load_cons,both.1,both.2,Bool.toNat_true] at *
        cases hc : usable d v <;> simp [hc] at * <;> omega
      · intro p hs
        apply Build.step (a:=x) (b:=z) op (hs x (by simp)) (hs z (by simp))
        apply go; intro w hw; rcases Multiset.mem_cons.mp hw with rfl|mem
        · exact Or.inr (Or.inr List.mem_cons_self)
        · rcases hs w (by simp [mem]) with h|h|av
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (List.mem_cons_of_mem _ av))
theorem forbidden_anywhere {top orig t d lb fs s} (path : Sequence top orig fs s)
    (pull f : Nat → Nat) (hom : ∀ o x y, pull (bin o x y) = bin o (pull x) (pull y)) (endval : pull orig = t)
    (nt : t ≠ 0 ∧ t ≠ d) (skip : Nat → Bool) (reset : Nat → Nat)
    (free_wire : ∀ w, skip w = true → Improves t (pull w) (reset w) ∧ (reset w = 0 ∨ reset w = d))
    (raw : List Nat) (good : ∀ x ∈ s, Improves t (pull x) (f x) ∧ pin d (f x) = f x ∧ available d raw (f x))
    (budget : load d (s.map f) + fs.length ≤ lb + 1)
    (floor : ∀ k, Build d t k raw → lb ≤ k) : ∀ w ∈ fs, skip w = false := by
  have rel := rel_map_selected (fun a b => Improves t (pull a) b ∧ pin d b = b) f s
    (fun x hx => ⟨(good x hx).1,(good x hx).2.1⟩)
  obtain ⟨k,hk,make⟩ := discounted_pull path pull hom endval nt skip reset free_wire rel
  have actual := make raw (by intro a ha; obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp ha; exact (good x hx).2.2)
  have lo := floor k actual
  have upper := List.length_filter_le (fun w => !skip w) fs
  have eq : (fs.filter fun w => !skip w).length = fs.length := by omega
  simpa using List.length_filter_eq_length_iff.mp eq
end Unit124102.SignedFork
namespace Unit124102.TwelveRoots
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.ForkProjection Unit124102.ProjectedBudget
open Unit124102.SignedFork Unit124102.Packed Unit124102.FullNormalize Unit124102.FullRealise
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def pins : List Nat := [15,240,3840,61440,4369,8738,17476,34952]
theorem graph_floor {t b : Nat} (nz : t ≠ 0 ∧ t ≠ 65535)
    (known : ¬ RepSizeAtMost (fun u v : Fin 4 => t.testBit (4*u.val+v.val)) b) (n : Nat)
    (prog : Build 65535 t n pins) : b+1 ≤ n := by
  by_contra! bad
  obtain ⟨u,hu,path⟩ := normalize prog (by decide) nz (stock := pins)
    (fun w hw => Or.inr (Or.inr hw)) (by decide)
  let point := fun (i j : Fin 4) => 4*i.val+j.val
  have stock : Stock point [] pins := by unfold Stock; decide +kernel
  obtain ⟨C,hm,sz,eq⟩ := gen_rep point path [] (by intro g hg; cases hg) stock
  exact known ⟨C,hm,by simpa using (le_trans sz (by simp;omega : ([] : List Gate).length+u ≤ b)),eq⟩
end Unit124102.TwelveRoots
namespace Unit124102.AllLabels
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.ForkProjection Unit124102.ProjectedBudget
open Unit124102.SignedFork Unit124102.Packed Unit124102.TwelveRoots
open PEqualNP.Represents
structure SampleMap where
  table : Nat
  obs : List Nat
  vals : List Nat
def applyMap (c : SampleMap) (w : Nat) : Nat := c.vals.getD (start.idxOf w) 0
def goodBits (t a b : Nat) : Bool := (((a ^^^ t) ||| (b ^^^ t)) == (a ^^^ t))
def eraseWire (c : SampleMap) (w : Nat) :=
  goodBits c.table (sample c.obs w) 0 || goodBits c.table (sample c.obs w) 65535
def resetWire (c : SampleMap) (w : Nat) := if goodBits c.table (sample c.obs w) 0 then 0 else 65535
theorem restrictAll (c : SampleMap) (b : Nat)
    (known : ¬ RepSizeAtMost (fun u v : Fin 4 => c.table.testBit (4*u.val+v.val)) b)
    (endval : sample c.obs goal = c.table) (nz : c.table ≠ 0 ∧ c.table ≠ 65535)
    (good : ∀ x ∈ start, goodBits c.table (sample c.obs x) (applyMap c x) ∧ pin 65535 (applyMap c x) = applyMap c x ∧ available 65535 pins (applyMap c x))
    (budget : load 65535 ((start:Bag).map (applyMap c)) + 4 ≤ (b+1)+1)
    {fs} (len : fs.length ≤ 4) (r : Grouped goal fs (start:Bag)) : ∀ w ∈ fs, eraseWire c w = false := by
  apply forbidden_anywhere (ungroup r) (sample c.obs) (applyMap c) (sample_bin c.obs) endval nz (eraseWire c) (resetWire c) _ pins _ _ (graph_floor nz known)
  · intro w hw
    by_cases a : goodBits c.table (sample c.obs w) 0
    · simp [resetWire,a]
      exact good_of_bits (by simpa [goodBits] using a)
    · have z : goodBits c.table (sample c.obs w) 65535 := by simpa [eraseWire,a] using hw
      simp [resetWire,a]
      exact good_of_bits (by simpa [goodBits] using z)
  · intro x hx; obtain ⟨v,p,av⟩ := good x (by simpa using hx)
    exact ⟨good_of_bits (by simpa [goodBits] using v),p,av⟩
  · omega
def map0 : SampleMap := ⟨1981,[4, 28, 22, 16, 1, 25, 19, 13, 5, 29, 23, 17, 2, 24, 19, 14],[4369, 0, 34952, 17476, 8738, 0, 240, 0, 0, 15, 3840]⟩
def map1 : SampleMap := ⟨1981,[5, 2, 3, 1, 29, 26, 27, 25, 23, 20, 21, 19, 35, 2, 15, 19],[15, 0, 0, 3840, 240, 0, 34952, 8738, 17476, 0, 4369]⟩
def map3 : SampleMap := ⟨1981,[1, 19, 7, 25, 5, 23, 11, 29, 4, 22, 10, 28, 2, 18, 6, 24],[4369, 17476, 0, 8738, 34952, 0, 15, 0, 0, 3840, 240]⟩
def maps : List SampleMap := [map0, map1, map3]
def permitted (w : Nat) := maps.all (fun c => !(eraseWire c w))
theorem permitted_all {fs} (len : fs.length ≤ 4) (r : Grouped goal fs (start:Bag))
    (A : ¬ RepSizeAtMost (fun u v : Fin 4 => (1981:Nat).testBit (4*u.val+v.val)) 9)
    :
    ∀ w ∈ fs, permitted w = true := by
  intro w hw
  apply List.all_eq_true.mpr
  intro c hc
  simp only [maps,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl
  · simpa using restrictAll map0 9 A (by decide +kernel) (by decide) (by unfold available; decide +kernel) (by decide +kernel) len r w hw
  · simpa using restrictAll map1 9 A (by decide +kernel) (by decide) (by unfold available; decide +kernel) (by decide +kernel) len r w hw
  · simpa using restrictAll map3 9 A (by decide +kernel) (by decide) (by unfold available; decide +kernel) (by decide +kernel) len r w hw
end Unit124102.AllLabels
namespace Unit124102.AllLabels
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.ForkProjection Unit124102.Packed
open PEqualNP.Represents
private theorem as_zero {t x : Nat} (h : x &&& t = 0) : goodBits t x 0 = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq; intro i
  have bit := congrArg (fun w : Nat => w.testBit i) h
  change (x &&& t).testBit i = (0:Nat).testBit i at bit
  simp only [Nat.testBit_and,Nat.testBit_zero] at bit
  simp only [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_zero]
  cases hx : x.testBit i <;> cases ht : t.testBit i <;> simp_all
private theorem as_full {t d x : Nat} (ht : t &&& d = t) (h : x &&& (d ^^^ t) = d ^^^ t) :
    goodBits t x d = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq; intro i
  have bit := congrArg (fun w : Nat => w.testBit i) h
  have td := congrArg (fun w : Nat => w.testBit i) ht
  change (t &&& d).testBit i = t.testBit i at td
  change (x &&& (d ^^^ t)).testBit i = (d ^^^ t).testBit i at bit
  simp only [Nat.testBit_and,Nat.testBit_xor] at bit td
  simp only [Nat.testBit_or,Nat.testBit_xor]
  cases hx : x.testBit i <;> cases hd : d.testBit i <;> cases hh : t.testBit i <;> simp_all
theorem keeps_pair (c : SampleMap) (p n : Nat) (w : Nat)
    (pos : sample c.obs p = c.table) (neg : sample c.obs n = 65535 ^^^ c.table)
    (z : sample c.obs 0 = 0) (ht : c.table &&& 65535 = c.table) (keep : eraseWire c w = false) :
    w &&& p ≠ 0 ∧ w &&& n ≠ n := by
  have no := Bool.or_eq_false_iff.mp keep
  constructor
  · intro bad
    have hom := sample_bin c.obs true w p
    change sample c.obs (w &&& p) = sample c.obs w &&& sample c.obs p at hom
    rw [bad,pos,z] at hom
    exact Bool.noConfusion ((as_zero hom.symm).symm.trans no.1)
  · intro bad
    have hom := sample_bin c.obs true w n
    change sample c.obs (w &&& n) = sample c.obs w &&& sample c.obs n at hom
    rw [bad,neg] at hom
    exact Bool.noConfusion ((as_full ht hom.symm).symm.trans no.2)
def boundaries : List (Nat × Nat) := [(583082034,285884420), (649068586,34494513156), (583009458,286001220)]
def allowed (w : Nat) := boundaries.all (fun pn => (w &&& pn.1 != 0) && (w &&& pn.2 != pn.2))
theorem allowed_of_permitted {w : Nat} (h : permitted w) : allowed w = true := by
  have keep : ∀ c ∈ maps, eraseWire c w = false := by simpa [permitted,List.all_eq_true] using h
  apply List.all_eq_true.mpr
  intro pn hp
  simp only [boundaries,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · simpa using keeps_pair map0 583082034 285884420 w (by decide +kernel) (by decide +kernel) (by decide) (by decide) (keep _ (by simp [maps]))
  · simpa using keeps_pair map1 649068586 34494513156 w (by decide +kernel) (by decide +kernel) (by decide) (by decide) (keep _ (by simp [maps]))
  · simpa using keeps_pair map3 583009458 286001220 w (by decide +kernel) (by decide +kernel) (by decide) (by decide) (keep _ (by simp [maps]))
end Unit124102.AllLabels
namespace Unit124102.AllLabels
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.ForkProjection Unit124102.ProjectedBudget Unit124102.Packed Unit124102.TwelveRoots Unit124102.SignedFork
open PEqualNP.Represents
theorem four_of_map0 {fs} (r : Grouped goal fs (start:Bag)) (le : fs.length ≤ 4)
    (known : ¬ RepSizeAtMost (fun u v : Fin 4 => (1981:Nat).testBit (4*u.val+v.val)) 9) : fs.length = 4 := by
  let f := applyMap map0
  have h : ∀ x ∈ start, goodBits 1981 (sample map0.obs x) (f x) ∧ pin 65535 (f x) = f x ∧ available 65535 pins (f x) := by
    unfold available; decide +kernel
  have rel := SignedFork.rel_map_selected (fun x y => Improves 1981 (sample map0.obs x) y ∧ pin 65535 y = y) f (start:Bag)
    (fun x hx => ⟨good_of_bits (by simpa [goodBits] using (h x (by simpa using hx)).1), (h x (by simpa using hx)).2.1⟩)
  obtain ⟨k,budget,make⟩ := discounted_pull (ungroup r) (sample map0.obs) (sample_bin _) (show sample map0.obs goal = 1981 by decide)
    (d:=65535) (by decide) (fun _ => false) (fun _ => 0) (by simp) rel
  have run := make pins (by intro a ha; obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp ha;exact (h x (by simpa using hx)).2.2)
  have lower := graph_floor (by decide) known _ run
  have count : load 65535 ((start:Bag).map f) = 7 := by decide +kernel
  rw [count] at budget
  simp at budget
  omega
theorem counterexample {C : PEqualNP.CircuitLowerBounds.Circuit} (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : PEqualNP.Represents.Represents (@packed 6 6 653341883) C) (small : C.size ≤ 14) :
    ∃ fs, fs.length = 4 ∧ (∀ w ∈ fs, allowed w = true) ∧ Grouped goal fs (start:Bag) := by
  obtain ⟨fs,len,run⟩ := grouped_counterexample hm hr small
  exact ⟨fs,four_of_map0 run len Unit124102.Packed6337,
    fun w hw => allowed_of_permitted (permitted_all len run Unit124102.Packed6337 w hw),run⟩
end Unit124102.AllLabels

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
namespace Unit124102
def witness : Circuit :=
  ⟨[⟨.or, [4, 10]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [16, 11]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.or, [13, 1]⟩,
    ⟨.or, [19, 8]⟩,
    ⟨.or, [20, 11]⟩,
    ⟨.and, [21, 18]⟩,
    ⟨.and, [15, 17]⟩,
    ⟨.and, [13, 6]⟩,
    ⟨.or, [22, 23]⟩,
    ⟨.or, [25, 24]⟩], 26⟩
theorem upperBound : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 15 ∧
    Represents (fun (i j : Fin 6) => Nat.testBit 653341883 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold ReadsBack
    decide +kernel
end Unit124102

namespace Unit124102.FiniteModel
def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | x::xs => if a ≤ x then a::x::xs else x::ins a xs
def sort : List Nat → List Nat
  | [] => []
  | x::xs => ins x (sort xs)
end Unit124102.FiniteModel
namespace Unit124102.Packed
open Unit124102.FiniteModel
def pairs := positives.flatMap fun p => negatives.map fun q => (p,q)
def ps := pairs.map Prod.fst
def qs := pairs.map Prod.snd
def allPairs : Nat := 2^pairs.length-1
structure Wire where
  raw : Nat
  pos : Nat
  neg : Nat
  deriving DecidableEq
def liftWire (w : Nat) : Wire := ⟨w,sample ps w,sample qs w⟩
def gate (op : Bool) (a b : Wire) : Wire :=
  ⟨bin op a.raw b.raw,bin op a.pos b.pos,bin op a.neg b.neg⟩
theorem gate_lift (op : Bool) (a b : Nat) :
    gate op (liftWire a) (liftWire b) = liftWire (bin op a b) := by
  simp [gate,liftWire,sample_bin]
def cut (w : Wire) := w.pos &&& (allPairs ^^^ w.neg)
def cover : List Wire → Nat
  | [] => 0
  | w::ws => cut w ||| cover ws
theorem test_cover (ws : List Wire) (i : Nat) :
    (cover ws).testBit i = ws.any (fun w => (cut w).testBit i) := by
  induction ws with
  | nil => simp [cover]
  | cons w ws ih => simp [cover,Nat.testBit_or,ih]
theorem bits_all (k : Nat) : allPairs.testBit k = decide (k < pairs.length) := by
  simp [allPairs,Nat.testBit_two_pow_sub_one]
end Unit124102.Packed
namespace Unit124102.ForkForm
open Unit124102.FiniteModel
def distinguishes (v p q : Nat) : Prop := v.testBit p = true ∧ v.testBit q = false
def Sep (t : Nat) (s : Bag) := ∀ p q, distinguishes t p q → ∃ v ∈ s, distinguishes v p q
theorem merge_sep {a b p q} (op) (h : distinguishes (bin op a b) p q) :
    distinguishes a p q ∨ distinguishes b p q := by
  cases op <;> simp only [distinguishes,bin,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_or] at *
  all_goals cases ap : a.testBit p <;> cases aq : a.testBit q <;> cases bp : b.testBit p <;>
    cases bq : b.testBit q <;> simp_all
theorem tree_leaf {s w} (h : Tree s w) {p q} (d : distinguishes w p q) : ∃ x∈s, distinguishes x p q := by
  induction h with
  | leaf => exact ⟨_,by simp,d⟩
  | merge op _ _ _ ia ib =>
    rcases merge_sep op d with h|h
    · obtain ⟨x,hx,hp⟩ := ia h;exact ⟨x,Multiset.mem_add.mpr (Or.inl hx),hp⟩
    · obtain ⟨x,hx,hp⟩ := ib h;exact ⟨x,Multiset.mem_add.mpr (Or.inr hx),hp⟩
theorem fork_sep {t k s} (h : Forked t k s) : Sep t s := by
  induction h with
  | finish tree => exact fun _ _ ht => tree_leaf tree ht
  | split tree _ ih =>
    intro p q hp; obtain ⟨x,mem,hx⟩ := ih p q hp
    simp only [Multiset.mem_cons] at mem
    rcases mem with rfl|rfl|mem
    all_goals first | exact ⟨_,Multiset.mem_add.mpr (Or.inr mem),hx⟩
                    | obtain ⟨x,mem,hx⟩ := tree_leaf tree hx;exact ⟨x,Multiset.mem_add.mpr (Or.inl mem),hx⟩
abbrev Key := Bag × Nat
def Closed (t : Nat) (stock : Bag) (bank : List Key) : Prop :=
  (∀ x ∈ stock, (({x}:Bag),x) ∈ bank) ∧
  ∀ e ∈ bank, ∀ f ∈ bank, ∀ op : Bool,
    e.1 + f.1 ≤ stock → legal e.2 f.2 (bin op e.2 f.2) →
    Sep t (bin op e.2 f.2 ::ₘ (stock - (e.1+f.1))) → (e.1+f.1,bin op e.2 f.2) ∈ bank
theorem reopen {t a b extra B} (bTree : Tree B b) (op) (h : Sep t (bin op a b ::ₘ extra)) :
    Sep t (a ::ₘ (B+extra)) := by
  intro p q ok;obtain ⟨x,hx,dx⟩ := h p q ok
  rcases Multiset.mem_cons.mp hx with rfl|inS
  · rcases merge_sep op dx with d|d
    · exact ⟨_,Multiset.mem_cons_self ..,d⟩
    · obtain ⟨y,hy,dy⟩ := tree_leaf bTree d
      exact ⟨y,Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)),dy⟩
  · exact ⟨x,Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr inS)),dx⟩
theorem covered_by {t stock bank} (ok : Closed t stock bank) {s w} (tree : Tree s w)
    (extra : Bag) (eq : stock = s+extra) (sep : Sep t (w ::ₘ extra)) : (s,w) ∈ bank := by
  induction tree generalizing extra with
  | leaf x => exact ok.1 x (by simp [eq])
  | @merge L R a b op good ha hb ia ib =>
    have left := ia (R+extra) (by rw [eq,add_assoc]) (reopen hb op sep)
    have comm : bin op b a = bin op a b := by cases op <;> simp [bin,Nat.and_comm,Nat.or_comm]
    have right := ib (L+extra) (by rw [eq];ac_rfl) (reopen ha op (by simpa [comm] using sep))
    apply ok.2 _ left _ right op
    · exact Multiset.le_iff_exists_add.mpr ⟨extra,eq⟩
    · exact good
    · simpa [eq] using sep
end Unit124102.ForkForm
namespace Unit124102.ForkForm
open Unit124102.FiniteModel
def pairBit (v p q : Nat) := v.testBit p && !(v.testBit q)
def rejection (t : Nat) (s : Bag) (pq : Nat × Nat) : Bool :=
  pairBit t pq.1 pq.2 && decide (∀ v ∈ s, pairBit v pq.1 pq.2 = false)
theorem rejected {t s pq} (r : rejection t s pq = true) : ¬ Sep t s := by
  simp only [rejection,Bool.and_eq_true,decide_eq_true_eq] at r
  intro h
  have hd : distinguishes t pq.1 pq.2 := by simpa [pairBit,distinguishes] using r.1
  obtain ⟨v,hv,d⟩ := h pq.1 pq.2 hd
  have no := r.2 v hv
  simp [pairBit,d.1,d.2] at no
def checkJoin (t : Nat) (stock : Bag) (bank : List Key) (e f : Key) (op : Bool) (pq : Nat × Nat) :=
  let u := e.1+f.1
  let w := bin op e.2 f.2
  !(decide (u ≤ stock)) || w == e.2 || w == f.2 || w == 0 || w == 68719476735 ||
    bank.contains (u,w) || rejection t (w ::ₘ (stock-u)) pq
theorem check_join_ok {t stock bank e f op pq} (h : checkJoin t stock bank e f op pq = true)
    (fits : e.1+f.1 ≤ stock) (valid : legal e.2 f.2 (bin op e.2 f.2))
    (sep : Sep t (bin op e.2 f.2 ::ₘ (stock-(e.1+f.1)))) : (e.1+f.1,bin op e.2 f.2) ∈ bank := by
  have nr : rejection t (bin op e.2 f.2 ::ₘ (stock-(e.1+f.1))) pq = false := by
    cases r : rejection t (bin op e.2 f.2 ::ₘ (stock-(e.1+f.1))) pq
    · rfl
    · exact False.elim (rejected r sep)
  rcases valid with ⟨h1,h2,h3,h4⟩
  simpa [checkJoin,fits,h1,h2,h3,h4,nr] using h
def closedCheck (t : Nat) (pins : List Nat) (bank : List Key) (hint : Key → Key → Bool → Nat × Nat) :=
  pins.all (fun w => bank.contains (({w}:Bag),w)) &&
  bank.all (fun e => bank.all (fun f => [false,true].all (fun op => checkJoin t pins bank e f op (hint e f op))))
theorem from_check {t pins bank hint} (h : closedCheck t pins bank hint = true) : Closed t pins bank := by
  obtain ⟨base,joins⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_,?_⟩
  · intro w hw; simpa using List.all_eq_true.mp base w (by simpa using hw)
  · intro e he f hf op; apply check_join_ok
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp joins e he) f hf) op (by cases op <;> simp)
end Unit124102.ForkForm
namespace Unit124102.IndexedFork
open Unit124102.ForkForm Unit124102.FiniteModel
def select : List Nat → Nat → Bag
  | [], _ => 0
  | x::xs, m => if m.testBit 0 then x ::ₘ select xs (m >>> 1) else select xs (m >>> 1)
theorem select_bit (x : Nat) (xs : List Nat) (b : Bool) (m : Nat) :
    select (x::xs) (Nat.bit b m) = if b then x ::ₘ select xs m else select xs m := by
  simp [select,Nat.bit_shiftRight_one]
theorem split {xs : List Nat} {m : Nat} {a b : Bag} (h : select xs m = a+b) :
    ∃ u v : Nat, u &&& v=0 ∧ u ||| v=m ∧ select xs u=a ∧ select xs v=b := by
  induction xs generalizing m a b with
  | nil =>
    have z : a=0 ∧ b=0 := by simpa [select] using h.symm
    exact ⟨0,m,by simp,by simp,by simpa [select] using z.1.symm,by simpa [select] using z.2.symm⟩
  | cons x xs ih =>
    let n := m >>> 1
    have bits : Nat.bit (m.testBit 0) n = m := Nat.bit_testBit_zero_shiftRight_one _
    cases flag : m.testBit 0 with
    | false =>
      simp only [select,flag,Bool.false_eq_true,ite_false] at h
      obtain ⟨u,v,uv,un,ua,vb⟩ := ih h
      refine ⟨Nat.bit false u,Nat.bit false v,?_,?_,?_,?_⟩
      · rw [Nat.land_bit,uv]; rfl
      · rw [Nat.lor_bit,un]; simpa only [flag,n,Bool.true_or,Bool.false_or] using bits
      · rw [select_bit]; exact ua
      · rw [select_bit]; exact vb
    | true =>
      have hx : x ::ₘ select xs n = a+b := by simpa [select,flag,n] using h
      have mem : x∈a+b := hx ▸ Multiset.mem_cons_self ..
      rcases Multiset.mem_add.mp mem with ha|hb
      · have tails := congrArg (fun s : Bag => s.erase x) hx
        rw [Multiset.erase_cons_head,Multiset.erase_add_left_pos _ ha] at tails
        obtain ⟨u,v,uv,un,ua,vb⟩ := ih tails
        refine ⟨Nat.bit true u,Nat.bit false v,?_,?_,?_,?_⟩
        · rw [Nat.land_bit,uv]; rfl
        · rw [Nat.lor_bit,un]; simpa only [flag,n,Bool.true_or,Bool.false_or] using bits
        · rw [select_bit,ua];exact Multiset.cons_erase ha
        · rw [select_bit]; exact vb
      · have tails := congrArg (fun s : Bag => s.erase x) hx
        rw [Multiset.erase_cons_head,Multiset.erase_add_right_pos _ hb] at tails
        obtain ⟨u,v,uv,un,ua,vb⟩ := ih tails
        refine ⟨Nat.bit false u,Nat.bit true v,?_,?_,?_,?_⟩
        · rw [Nat.land_bit,uv]; rfl
        · rw [Nat.lor_bit,un]; simpa only [flag,n,Bool.true_or,Bool.false_or] using bits
        · rw [select_bit]; exact ua
        · rw [select_bit,vb];exact Multiset.cons_erase hb
def allBits : List Nat → Nat
  | [] => 0
  | _::xs => Nat.bit true (allBits xs)
theorem select_all (xs : List Nat) : select xs (allBits xs) = (xs : Bag) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [allBits,select_bit];simpa [ih] using (Multiset.cons_coe x xs)
theorem add_select (xs : List Nat) (u v : Nat) (disjoint : u &&& v = 0) :
    select xs u + select xs v = select xs (u ||| v) := by
  induction xs generalizing u v with
  | nil => simp [select]
  | cons x xs ih =>
    have tail : (u >>> 1) &&& (v >>> 1) = 0 := by rw [← Nat.shiftRight_and_distrib,disjoint];rfl
    have low : (u.testBit 0 && v.testBit 0) = false := by
      rw [←Nat.testBit_and,disjoint];rfl
    cases a : u.testBit 0 <;> cases b : v.testBit 0 <;>
      simp only [select,Nat.testBit_or,Nat.shiftRight_or_distrib,a,b,Bool.false_or,Bool.true_or,ite_true,Bool.false_eq_true,ite_false,Multiset.cons_add,Multiset.add_cons,ih _ _ tail] <;>
      simp [a,b] at low
def singletonKeys : List Nat → List (Nat × Nat)
  | [] => []
  | x::xs => (1,x) :: (singletonKeys xs).map (fun e => (Nat.bit false e.1,e.2))
theorem tail_bound {x m : Nat} {xs : List Nat} (h : m ≤ allBits (x::xs)) : m >>> 1 ≤ allBits xs := by
  simp [allBits,Nat.bit_val,Nat.shiftRight_eq_div_pow] at *;omega
theorem empty_bits {xs m} (h : select xs m = 0) (bound : m ≤ allBits xs) : m=0 := by
  induction xs generalizing m with
  | nil => simpa [allBits] using bound
  | cons x xs ih =>
    have tailBound := tail_bound bound
    have eqm := m.bit_testBit_zero_shiftRight_one
    cases a : m.testBit 0 <;> simp [select,a] at h
    have hn := ih h tailBound
    simpa [a,hn] using eqm.symm
theorem singleton_mem {xs m w} (h : select xs m = {w}) (bound : m ≤ allBits xs) :
    (m,w) ∈ singletonKeys xs := by
  induction xs generalizing m with
  | nil => simp [select] at h
  | cons x xs ih =>
    have tailBound := tail_bound bound
    have eqm := m.bit_testBit_zero_shiftRight_one
    cases a : m.testBit 0
    · simp [select,a] at h
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ih h tailBound,by simp only [a] at eqm; exact Prod.ext eqm rfl⟩)
    · simp only [select,a,ite_true] at h
      have card := congrArg Multiset.card h
      have zero : select xs (m>>>1)=0 := by simp at card;simpa using card
      have hn := empty_bits zero tailBound
      have xw : x=w := by simpa [zero] using h
      have one : m=1 := by simpa [a,hn] using eqm.symm
      simp [singletonKeys,one,xw]
end Unit124102.IndexedFork
namespace Unit124102.IndexedFork
open Unit124102.ForkForm Unit124102.FiniteModel
def rest : List Nat → Nat → List Nat
  | [],_ => []
  | a::xs,m => if m.testBit 0 then rest xs (m>>>1) else a::rest xs (m>>>1)
theorem select_rest (xs : List Nat) (m : Nat) : select xs m + (rest xs m : Bag) = (xs : Bag) := by
  induction xs generalizing m with
  | nil => simp [select,rest]
  | cons a xs ih =>
    cases h : m.testBit 0 <;> simp only [select,rest,h,Bool.false_eq_true,ite_false,ite_true,←Multiset.cons_coe,Multiset.cons_add,Multiset.add_cons,ih]
abbrev Entry := Nat × Nat
def IndexedClosed (t : Nat) (xs : List Nat) (bank : List Entry) : Prop :=
  singletonKeys xs ⊆ bank ∧ ∀ e ∈ bank, ∀ f ∈ bank, ∀ op : Bool,
    e.1 &&& f.1 = 0 → legal e.2 f.2 (bin op e.2 f.2) →
    Sep t (bin op e.2 f.2 ::ₘ (rest xs (e.1 ||| f.1) : Bag)) →
    (e.1 ||| f.1,bin op e.2 f.2) ∈ bank
theorem tree_in_bank {t xs bank} (closed : IndexedClosed t xs bank) {s w} (h : Tree s w)
    {m} (hm : m ≤ allBits xs) (hs : select xs m = s)
    (needed : Sep t (w ::ₘ (rest xs m : Bag))) : (m,w) ∈ bank := by
  induction h generalizing m with
  | leaf x => exact closed.1 (singleton_mem hs hm)
  | @merge A B a b op ok treeA treeB ia ib =>
    obtain ⟨u,v,disj,join,hu,hv⟩ := split hs
    have ru : (rest xs u : Bag) = B+(rest xs m : Bag) := by
      apply add_left_cancel (a:=A)
      calc A+(rest xs u : Bag) = (xs : Bag) := hu ▸ select_rest xs u
           _ = (A+B)+(rest xs m : Bag) := hs ▸ (select_rest xs m).symm
           _ = _ := add_assoc ..
    have rv : (rest xs v : Bag) = A+(rest xs m : Bag) := by
      apply add_left_cancel (a:=B)
      calc B+(rest xs v : Bag) = (xs : Bag) := hv ▸ select_rest xs v
           _ = (A+B)+(rest xs m : Bag) := hs ▸ (select_rest xs m).symm
           _ = _ := by ac_rfl
    have ua : u ≤ allBits xs := le_trans (Nat.left_le_or (m:=v)) (join ▸ hm)
    have va : v ≤ allBits xs := le_trans (Nat.right_le_or (n:=u)) (join ▸ hm)
    have ma := ia ua hu (ru ▸ reopen treeB op needed)
    have cb : bin op b a = bin op a b := by cases op <;> simp [bin,Nat.and_comm,Nat.or_comm]
    have mb := ib va hv (rv ▸ reopen treeA op (by simpa [cb] using needed))
    simpa only [join] using closed.2 _ ma _ mb op disj ok (by simpa only [join] using needed)
theorem choose_indices {xs : List Nat} {a b : Bag} (eq : (xs : Bag) = a+b) :
    ∃ m ≤ allBits xs, select xs m=a ∧ (rest xs m : Bag)=b := by
  obtain ⟨m,j,_,join,hm,_⟩ := split ((select_all xs).trans eq)
  refine ⟨m,join ▸ (Nat.left_le_or (m:=j)),hm,?_⟩
  apply add_left_cancel (a:=a)
  calc a + (rest xs m : Bag) = (xs : Bag) := hm ▸ select_rest xs m
       _ = a+b := eq
end Unit124102.IndexedFork
namespace Unit124102.CopyCertificate
open Unit124102.ForkForm Unit124102.ForkProjection
theorem grouped_sep {t fs s} (g : Grouped t fs s) : Sep t s := by
  induction g with
  | finish tree => exact fun _ _ ht => tree_leaf tree ht
  | split tree _ ih =>
    intro p q d;obtain ⟨x,hx,dx⟩ := ih p q d
    rcases Multiset.mem_cons.mp hx with rfl|hx
    · obtain ⟨y,hy,dy⟩ := tree_leaf tree dx; exact ⟨y,Multiset.mem_add.mpr (Or.inl hy),dy⟩
    · rcases Multiset.mem_cons.mp hx with rfl|hx
      · obtain ⟨y,hy,dy⟩ := tree_leaf tree dx; exact ⟨y,Multiset.mem_add.mpr (Or.inl hy),dy⟩
      · exact ⟨x,Multiset.mem_add.mpr (Or.inr hx),dx⟩
end Unit124102.CopyCertificate

namespace Unit124102.Conflict
open Unit124102.FiniteModel
def weight (v : BitVec 6) : Nat :=
  let a := (v.getLsbD 0 && !v.getLsbD 1, v.getLsbD 4 && !v.getLsbD 3)
  let b := (v.getLsbD 0 && !v.getLsbD 2, v.getLsbD 5 && !v.getLsbD 3)
  if a.1 && a.2 && b.1 && b.2 then 3
  else (a.1 || a.2).toNat + (b.1 || b.2).toNat
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem weight_gate : ∀ (a b : BitVec 6),
    weight (a &&& b) ≤ weight a + weight b ∧ weight (a ||| b) ≤ weight a + weight b := by
  decide +kernel
def measured (examples : List Nat) (w : Nat) := weight (BitVec.ofNat 6 (Unit124102.Packed.sample examples w))
end Unit124102.Conflict

namespace Unit124102.PairRows
open Unit124102.Packed Unit124102.FiniteModel
theorem sample_append (xs ys : List Nat) (w : Nat) : sample (xs++ys) w =
    sample xs w ||| (sample ys w <<< xs.length) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or,Nat.testBit_shiftLeft]
  simp only [sample_bit,List.getElem?_append]
  by_cases h : i < xs.length
  · simp [h,show ¬ (xs.length ≤ i) by omega]
  · simp [h,show xs.length ≤ i by omega,List.getElem?_eq_none (by omega : xs.length ≤ i)]
theorem sample_repeat (p n w : Nat) : sample (List.replicate n p) w =
    if w.testBit p then 2^n-1 else 0 := by
  apply Nat.eq_of_testBit_eq;intro i
  rw [sample_bit,List.getElem?_replicate]
  by_cases hi : i<n <;> cases b : w.testBit p <;> simp [hi,b,Nat.testBit_two_pow_sub_one]
def high : List Nat → Nat → Nat
  | [],_ => 0
  | p::ps,w => (if w.testBit p then 524287 else 0) ||| (high ps w <<< 19)
def repeated : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => x ||| (repeated n x <<< 19)
theorem high_spec (xs : List Nat) (w : Nat) : high xs w =
    sample (xs.flatMap (List.replicate 19)) w := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [high,List.flatMap_cons,sample_append,sample_repeat,List.length_replicate,ih];rfl
theorem repeated_spec (n w : Nat) : repeated n (sample negatives w) =
    sample (List.replicate n negatives).flatten w := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repeated,List.replicate_succ, List.flatten_cons,sample_append,←ih];rfl
def lift (w : Nat) : Wire := ⟨w,high positives w,repeated 17 (sample negatives w)⟩
theorem exact_lift (w : Nat) : lift w = liftWire w := by
  have hp : ps = positives.flatMap (List.replicate 19) := by decide +kernel
  have hq : qs = (List.replicate 17 negatives).flatten := by decide +kernel
  simp only [lift,liftWire,hp,hq,high_spec,repeated_spec]
end Unit124102.PairRows

namespace Unit124102.FastBank
open Unit124102.ForkForm Unit124102.IndexedFork Unit124102.FiniteModel Unit124102.Packed
theorem cover_sep (xs : List Nat) (sep : Sep goal (xs : Bag)) : cover (xs.map liftWire) = allPairs := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [test_cover,bits_all]
  by_cases hk : k < pairs.length
  · let e := pairs[k]
    have em : e ∈ pairs := List.getElem_mem _
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp em
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
    have hh : pairs[k]? = some (p,q) := (List.getElem?_eq_getElem hk).trans (congrArg some he.symm)
    have pv : positives.all (goal.testBit ·) = true := by decide
    have qv : negatives.all (fun j => !(goal.testBit j)) = true := by decide
    have pos := List.all_eq_true.mp pv _ hp
    have neg : goal.testBit q=false := by simpa using List.all_eq_true.mp qv _ hq
    obtain ⟨w,hw,hd⟩ := sep p q ⟨pos,neg⟩
    simp only [hk,decide_true,List.any_eq_true,List.mem_map]
    refine ⟨liftWire w,⟨w,by simpa using hw,rfl⟩,?_⟩
    simp [cut,liftWire,Nat.testBit_and,Nat.testBit_xor,sample_bit,ps,qs,List.getElem?_map,hh,bits_all,hk]
    change w.testBit e.1 = true ∧ w.testBit e.2 = false
    simpa [←he,distinguishes] using hd
  · have eqn : pairs[k]? = none := List.getElem?_eq_none (by omega)
    simp [hk,List.any_eq_false,cut,liftWire,Nat.testBit_and,Nat.testBit_xor,sample_bit,ps,qs,List.getElem?_map,eqn,bits_all]
def outside : List Nat → Nat → Nat
  | [],_ => 0
  | x::xs,m => if m.testBit 0 then outside xs (m>>>1) else x ||| outside xs (m>>>1)
def wireCut (x : Nat) := cut (PairRows.lift x)
theorem outside_eq (xs : List Nat) (m : Nat) :
    outside (xs.map wireCut) m = cover ((rest xs m).map liftWire) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => cases h : m.testBit 0 <;> simp [outside,rest,h,wireCut,cover,ih,PairRows.exact_lift]
structure Row where
  bits : Nat
  signal : Wire
def rowOf (e : Entry) : Row := ⟨e.1,PairRows.lift e.2⟩
def accept (test : Entry → Bool) (used outsideBits : Nat) (a b : Wire) (op : Bool) :=
  let z := gate op a b
  z.raw == a.raw || z.raw == b.raw || z.raw == 0 || z.raw == 68719476735 ||
  ((cut z ||| outsideBits) != allPairs) || test (used,z.raw)
def rowPair (test : Entry → Bool) (cuts : List Nat) (a b : Row) :=
  if a.bits &&& b.bits != 0 then true else
  let used := a.bits ||| b.bits
  let out := outside cuts used
  accept test used out a.signal b.signal false && accept test used out a.signal b.signal true
def passes (test : Entry → Bool) (xs : List Nat) (bank : List Entry) :=
  let rows := bank.map rowOf
  let cs := xs.map wireCut
  (singletonKeys xs).all test && rows.all (fun a => rows.all (rowPair test cs a))
theorem raw_lift (x : Nat) : (liftWire x).raw = x := rfl
theorem checked {xs bank test} (search : ∀ e, test e = true → e∈bank)
    (p : passes test xs bank = true) : IndexedClosed goal xs bank := by
  obtain ⟨base,all⟩ := Bool.and_eq_true_iff.mp p
  refine ⟨fun v h => search v (List.all_eq_true.mp base v h),?_⟩
  intro e he f hf op disj legal sep
  have hit := List.all_eq_true.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem (f:=rowOf) he)) _ (List.mem_map_of_mem (f:=rowOf) hf)
  simp [rowPair,rowOf,disj,PairRows.exact_lift] at hit
  have needed := cover_sep (bin op e.2 f.2 :: rest xs (e.1 ||| f.1)) (by simpa only [←Multiset.cons_coe] using sep)
  simp only [List.map_cons,cover] at needed
  have oc := outside_eq xs (e.1 ||| f.1)
  rcases legal with ⟨h1,h2,h3,h4⟩
  apply search
  cases op
  · simpa [accept,gate_lift,h1,h2,h3,h4,oc,needed,raw_lift] using hit.1
  · simpa [accept,gate_lift,h1,h2,h3,h4,oc,needed,raw_lift] using hit.2
def binary (bank : Array Entry) (needle : Entry) (fuel lo hi : Nat) : Nat :=
  match fuel with
  | 0 => lo
  | n+1 =>
    let mid := (lo+hi)/2
    let e := bank.getD mid (0,0)
    if e == needle then mid else
    if e.1 < needle.1 || e.1 == needle.1 && e.2 < needle.2 then binary bank needle n (mid+1) hi
    else binary bank needle n lo mid
def hits (bank : Array Entry) (needle : Entry) :=
  bank[binary bank needle (bank.size.log2+2) 0 bank.size]? == some needle
theorem hits_sound (bank : Array Entry) (e : Entry) (h : hits bank e = true) : e∈bank.toList := by
  have eq := beq_iff_eq.mp h
  exact List.mem_iff_getElem?.mpr ⟨_, by simpa using eq⟩
theorem closed_of_array {xs : List Nat} {bank : Array Entry} (ok : passes (hits bank) xs bank.toList = true) :
    IndexedClosed goal xs bank.toList := checked (hits_sound bank) ok
end Unit124102.FastBank

namespace Unit124102.Digits
open Unit124102.ForkForm Unit124102.FiniteModel Unit124102.ForkProjection Unit124102.Packed Unit124102.FastBank
def encode : List Nat → Bag → Nat
  | [],_ => 0
  | x::xs,s => s.count x + 16*encode xs s
theorem encode_add (ls : List Nat) (a b : Bag) :
    encode ls (a+b) = encode ls a + encode ls b := by
  induction ls with
  | nil => rfl
  | cons x xs ih => simp only [encode,Multiset.count_add,ih];omega
def expand (ls : List Nat) (s : Bag) := ls.flatMap fun x => List.replicate (s.count x) x
theorem count_expand {ls : List Nat} (nodup : ls.Nodup) (s : Bag) (w : Nat) :
    (expand ls s).count w = if w∈ls then s.count w else 0 := by
  induction ls with
  | nil => simp [expand]
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nodup
    change (List.replicate (s.count x) x ++ expand xs s).count w = _
    rw [List.count_append,List.count_replicate,ih nd]
    by_cases eq : x=w
    · subst x;simp [fresh]
    · simp [eq,Ne.symm eq]
theorem expand_eq {ls : List Nat} {s : Bag} (nd : ls.Nodup) (sup : ∀ x∈s, x∈ls) : (expand ls s : Bag) = s := by
  apply Multiset.ext.mpr;intro w
  rw [Multiset.coe_count,count_expand nd]
  by_cases h : w∈ls
  · simp [h]
  · have none : w∉s := fun m => h (sup _ m)
    simp [h,Multiset.count_eq_zero.mpr none]
structure Pin where
  raw : Nat
  cap : Nat
  cut : Nat
def profile (xs ls : List Nat) : List Pin := ls.map fun x => ⟨x,xs.count x,wireCut x⟩
def leftover : List Pin → Nat → List Nat
  | [],_ => []
  | h::ps,m => List.replicate (h.cap - m % 16) h.raw ++ leftover ps (m/16)
def scan : List Pin → Nat → Option Nat
  | [],_ => some 0
  | p::ps,m =>
    let cnt := m % 16
    if cnt>p.cap then none else
    (scan ps (m/16)).map (fun tail => if cnt=p.cap then tail else p.cut ||| tail)
def small (xs ls : List Nat) := ls.all fun v => decide (xs.count v < 16)
theorem counts {xs : List Nat} {part rem : Bag} (hs : (xs : Bag)=part+rem) (v : Nat) :
    xs.count v = part.count v + rem.count v := by
  have e := congrArg (Multiset.count v) hs
  simpa [Multiset.count_add] using e
theorem low_high {x : Nat} {part : Bag} {ls : List Nat} (lt : part.count x < 16) :
  encode (x::ls) part % 16 = part.count x ∧ encode (x::ls) part /16=encode ls part := by
  simp only [encode];omega
theorem leftover_exact {xs : List Nat} (ls : List Nat) {part rem : Bag} (hs : (xs : Bag)=part+rem)
    (limits : small xs ls=true) : leftover (profile xs ls) (encode ls part) = expand ls rem := by
  induction ls with
  | nil => rfl
  | cons x xs' ih =>
    have e := counts hs x
    obtain ⟨lt,next⟩ : xs.count x < 16 ∧ small xs xs'=true := by simpa [small] using limits
    obtain ⟨low,high⟩ := low_high (ls:=xs') (by omega : part.count x<16)
    have cnt : xs.count x-part.count x=rem.count x := by omega
    simp only [profile,List.map_cons,leftover,low,high,cnt,expand,List.flatMap_cons]
    exact congrArg (List.replicate (rem.count x) x ++ ·) (ih next)
def rawCover (xs : List Nat) := cover (xs.map liftWire)
theorem raw_append (a b : List Nat) : rawCover (a++b) = rawCover a ||| rawCover b := by
  induction a with
  | nil => simp [rawCover,cover]
  | cons x xs ih => change cut (liftWire x) ||| rawCover (xs++b) = (cut (liftWire x) ||| rawCover xs) ||| rawCover b
                    rw [ih,Nat.or_assoc]
theorem raw_rep_succ (n x : Nat) : rawCover (List.replicate (n+1) x) = wireCut x := by
  induction n with
  | zero => simp [rawCover,wireCut,PairRows.exact_lift,cover]
  | succ n ih =>
    rw [List.replicate_succ]
    change cut (liftWire x) ||| rawCover (List.replicate (n+1) x) = wireCut x
    rw [ih];simp [wireCut,PairRows.exact_lift]
theorem scan_exact {xs : List Nat} (ls : List Nat) {part rem : Bag} (hs : (xs : Bag)=part+rem)
    (limits : small xs ls=true) : scan (profile xs ls) (encode ls part) = some (rawCover (expand ls rem)) := by
  induction ls with
  | nil => rfl
  | cons x xs' ih =>
    have e := counts hs x
    obtain ⟨lt,next⟩ : xs.count x < 16 ∧ small xs xs'=true := by simpa [small] using limits
    obtain ⟨low,high⟩ := low_high (ls:=xs') (by omega : part.count x<16)
    change (if encode (x::xs') part % 16 > xs.count x then none else
      (scan (profile xs xs') (encode (x::xs') part/16)).map
        (fun r => if encode (x::xs') part % 16 = xs.count x then r else wireCut x ||| r)) =
      some (rawCover (List.replicate (rem.count x) x ++ expand xs' rem))
    rw [low,high,if_neg (by omega),ih next,raw_append]
    cases hn : rem.count x with
    | zero => simp [show part.count x=xs.count x by omega,rawCover,cover]
    | succ n => simp [show part.count x≠xs.count x by omega,raw_rep_succ]
def pair (test : IndexedFork.Entry → Bool) (ps : List Pin) (a b : Row) :=
  let used := a.bits+b.bits
  match scan ps used with
  | none => true
  | some out => accept test used out a.signal b.signal false && accept test used out a.signal b.signal true
def verifiedRows (test : IndexedFork.Entry → Bool) (ps : List Pin) (bank : List IndexedFork.Entry) :=
  let rs := bank.map rowOf
  rs.all (fun a => rs.all (pair test ps a))
theorem reported {xs ls : List Nat} {test : IndexedFork.Entry → Bool} {bank : List IndexedFork.Entry}
    (nd : ls.Nodup) (sup : xs ⊆ ls) (limits : small xs ls = true)
    (lookup : ∀ e, test e = true → e∈bank)
    (single : xs.all (fun x => test (encode ls {x},x)) = true)
    (rows : verifiedRows test (profile xs ls) bank=true)
    {part w} (tree : Tree part w) (rem : Bag) (eq : (xs : Bag)=part+rem)
    (needed : Sep goal (w ::ₘ rem)) : (encode ls part,w)∈bank := by
  induction tree generalizing rem with
  | leaf x =>
    apply lookup;apply List.all_eq_true.mp single x
    have m : x ∈ (xs:Bag) := eq ▸ Multiset.mem_add.mpr (Or.inl (by simp))
    simpa using m
  | @merge A B a b op good ta tb ia ib =>
    have left := ia (B+rem) (by rw [eq,add_assoc]) (reopen tb op needed)
    have swap : bin op b a = bin op a b := by cases op <;> simp [bin,Nat.and_comm,Nat.or_comm]
    have right := ib (A+rem) (by rw [eq];ac_rfl) (reopen ta op (by simpa [swap] using needed))
    have applied := List.all_eq_true.mp (List.all_eq_true.mp rows _ (List.mem_map_of_mem (f:=rowOf) left)) _ (List.mem_map_of_mem (f:=rowOf) right)
    have code := encode_add ls A B
    have exactScan := scan_exact ls eq limits
    rw [code] at exactScan
    have re : (expand ls rem : Bag) = rem := expand_eq nd (fun x mem => sup (by
      have h : x ∈ (xs : Bag) := eq ▸ Multiset.mem_add.mpr (Or.inr mem)
      simpa using h))
    have covered := cover_sep (bin op a b :: expand ls rem) (by simpa only [←Multiset.cons_coe,re] using needed)
    change cut (liftWire (bin op a b)) ||| rawCover (expand ls rem)=allPairs at covered
    simp only [pair,rowOf,exactScan,PairRows.exact_lift,Bool.and_eq_true] at applied
    rcases good with ⟨h1,h2,h3,h4⟩
    apply lookup;rw [code]
    cases op
    · simpa [accept,gate_lift,raw_lift,covered,h1,h2,h3,h4] using applied.1
    · simpa [accept,gate_lift,raw_lift,covered,h1,h2,h3,h4] using applied.2
end Unit124102.Digits

namespace Unit124102.Boundary
open Unit124102.ForkForm Unit124102.FiniteModel Unit124102.ForkProjection Unit124102.FastBank Unit124102.Digits
open Unit124102.IndexedFork (Entry)
def possible (allow : Nat → Bool) (k : Nat) (s : Bag) :=
  ∃ seq : List Nat, seq.length=k ∧ (∀ v∈seq, allow v = true) ∧ Grouped goal seq s
theorem insertBag (w : Nat) (xs : List Nat) : ((ins w xs : List Nat) : Bag) = w ::ₘ (xs : Bag) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    by_cases h : w≤v
    · simp only [ins,if_pos h,←Multiset.cons_coe]
    · simp only [ins,if_neg h,←Multiset.cons_coe,ih];exact Multiset.cons_swap ..
def child (ps : List Pin) (e : Entry) := ins e.2 (ins e.2 (leftover ps e.1))
def base (xs ls : List Nat) (bank : Array Entry) :=
  decide ls.Nodup && xs.all ls.contains && small xs ls &&
    xs.all (fun x => hits bank (encode ls {x},x))
def rowCheck (xs ls : List Nat) (bank : Array Entry) (i : Nat) :=
  (bank.toList.map rowOf).all (pair (hits bank) (profile xs ls) (rowOf (bank.getD i (0,0))))
theorem verified_of_rows {xs ls : List Nat} {bank : Array Entry}
    (ok : ∀ i : Fin bank.size, rowCheck xs ls bank i.val = true) :
    verifiedRows (hits bank) (profile xs ls) bank.toList = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp he
  let j : Fin bank.size := ⟨i,by simpa using hi⟩
  have hlt : i < bank.size := by simpa using hi
  have act : bank.getD i (0,0) = e := by simpa [Array.getD,hlt] using eq
  exact act ▸ ok j
theorem transition {allow xs ls bank k}
    (bases : base xs ls bank = true)
    (rows : verifiedRows (hits bank) (profile xs ls) bank.toList = true)
    (h : possible allow (k+1) (xs : Bag)) :
    ∃ e∈bank.toList, allow e.2 = true ∧ possible allow k (child (profile xs ls) e : Bag) := by
  simp only [base,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at bases
  obtain ⟨seq,len,allowed,g⟩ := h
  cases seq with
  | nil => simp at len
  | cons w fs =>
    have n : fs.length=k := by simpa using len
    have ap := allowed w (by simp)
    have tail : ∀ v∈fs, allow v=true := fun v hv => allowed _ (List.mem_cons_of_mem _ hv)
    generalize eq : (xs : Bag)=s at g
    cases g with
    | @split fs part rem w tree rest =>
      have sep : Sep goal (w ::ₘ rem) := by
        intro p q d;obtain ⟨x,hx,dh⟩ := CopyCertificate.grouped_sep rest p q d
        exact ⟨x,by simpa using hx,dh⟩
      have certified := reported bases.1.1.1 (fun _ h => bases.1.1.2 _ h) bases.1.2 (hits_sound bank)
        (List.all_eq_true.mpr bases.2) rows tree rem eq sep
      refine ⟨_,certified,ap,fs,n,tail,?_⟩
      have back : (expand ls rem : Bag) = rem := expand_eq bases.1.1.1 (fun v hv => bases.1.1.2 v (by
        have a : v∈(xs:Bag) := eq ▸ Multiset.mem_add.mpr (Or.inr hv);simpa using a))
      simpa only [child,insertBag,leftover_exact ls eq bases.1.2,back] using rest
theorem zero {allow s} (h : possible allow 0 s) : Tree s goal := by
  obtain ⟨f,len,_,g⟩ := h
  cases f with
  | nil => cases g with | finish tree => exact tree
  | cons => simp at len
theorem one {allow s} (h : possible allow 1 s) : ∃ w, allow w=true ∧ Grouped goal [w] s := by
  obtain ⟨f,len,ha,g⟩ := h
  rcases f with _|⟨w,_|⟨v,tail⟩⟩ <;> simp at len
  exact ⟨w,ha w (by simp),g⟩
structure Node where
  xs : List Nat
  ls : List Nat
  bank : Array Entry
  dest : Array Nat
  deriving Inhabited
def destId (n : Node) (j : Nat) (count : Nat) (positive : 0 < count) : Fin count :=
  ⟨n.dest.getD j 0 % count, Nat.mod_lt _ positive⟩
def validLinks {count : Nat} (positive : 0<count) (allow : Nat → Bool) (n : Node) (next : Fin count → List Nat) :=
  (List.range n.bank.size).all fun j =>
    let e := n.bank.getD j (0,0)
    !(allow e.2) || child (profile n.xs n.ls) e == next (destId n j count positive)
theorem descend {count k : Nat} {allow : Nat→Bool} {n : Node} {next : Fin count → List Nat}
    (positive : 0<count) (bs : base n.xs n.ls n.bank = true)
    (rows : verifiedRows (hits n.bank) (profile n.xs n.ls) n.bank.toList = true)
    (links : validLinks positive allow n next = true)
    (hyp : possible allow (k+1) (n.xs : Bag)) : ∃ j : Fin count, possible allow k (next j : Bag) := by
  obtain ⟨e,he,ha,kid⟩ := transition bs rows hyp
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp he
  have hlt : i<n.bank.size := by simpa using hi
  have act : n.bank.getD i (0,0) = e := by simpa [Array.getD,hlt] using ei
  have chk := List.all_eq_true.mp links i (List.mem_range.mpr hlt)
  have equal : child (profile n.xs n.ls) e = next (destId n i count positive) := by
    simpa [act,ha] using chk
  exact ⟨_,equal ▸ kid⟩
def fromBits : List Nat → Nat → Nat
  | [],_ => 0
  | v::vs,m => (if m.testBit 0 then v else 0) + fromBits vs (m>>>1)
def makeNode (raw : Array Nat) (xs : List Nat) (codes : Array Nat) : Node :=
  let ls := xs.eraseDups
  let weights := xs.map (fun x => 16^(ls.idxOf x))
  let table := codes.map (fun code => (fromBits weights (code>>>21),raw.getD ((code>>>11)%1024) 0))
  ⟨xs,ls,table,codes.map (· % 2048)⟩
def stock (raw : Array Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,code => if code=0 then [] else raw.getD ((code % 1024)-1) 0 :: stock raw n (code>>>10)
end Unit124102.Boundary

namespace Unit124102.TreeWeight
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.Packed
def price (data shift x : Nat) := (data >>> (shift*x)) % (2^shift)
def row (data shift n a : Nat) : Bool :=
  let ca := price data shift a
  (List.range n).all fun b =>
    let total := ca + price data shift b
    decide (price data shift (a &&& b) ≤ total ∧ price data shift (a ||| b) ≤ total)
def block (data shift n base count : Nat) :=
  (List.range' base count).all (row data shift n)
theorem block_row {data shift n base count : Nat} (test : block data shift n base count = true)
    {a : Nat} (lo : base ≤ a) (hi : a < base+count) : row data shift n a = true :=
  List.all_eq_true.mp test a (List.mem_range'_1.mpr ⟨lo,hi⟩)
theorem row_result {data shift n a b} (r : row data shift n a = true) (hb : b < n) (op : Bool) :
    price data shift (bin op a b) ≤ price data shift a + price data shift b := by
  have both := of_decide_eq_true (List.all_eq_true.mp r b (List.mem_range.mpr hb))
  cases op
  · exact both.2
  · exact both.1
theorem sample_bound (es : List Nat) (x : Nat) : sample es x < 2^es.length := by
  induction es with
  | nil => simp [sample]
  | cons e es ih => cases he : x.testBit e <;> simp [sample,he,Nat.bit,pow_succ] <;> omega
theorem tree_weight {s w} (tr : Tree s w) (m : Nat → Nat)
    (subadd : ∀ op a b, m (bin op a b) ≤ m a+m b) : m w ≤ (s.map m).sum := by
  induction tr with
  | leaf x => simp
  | @merge l r a b op ok hl hr ihl ihr =>
    simp only [Multiset.map_add,Multiset.sum_add]
    exact (subadd op a b).trans (Nat.add_le_add ihl ihr)
theorem no_tree {ws : List Nat} {t data shift : Nat} (es : List Nat)
    (ok : ∀ a < 2^es.length, row data shift (2^es.length) a = true)
    (gap : (ws.map (fun w => price data shift (sample es w))).sum < price data shift (sample es t)) : ¬ Tree (ws : Bag) t := by
  intro tr
  have h := tree_weight tr (fun w => price data shift (sample es w)) (by
    intro op a b; rw [sample_bin]; exact row_result (ok _ (sample_bound _ _)) (sample_bound _ _) op)
  simpa using (show False by simpa using (not_lt_of_ge h) gap)
end Unit124102.TreeWeight

namespace Unit124102.OneFork
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.ForkProjection
structure Last (t : Nat) (xs : List Nat) where
  part : Bag
  rest : Bag
  wire : Nat
  split : (xs : Bag) = part + rest
  before : Tree part wire
  after : Tree (wire ::ₘ wire ::ₘ rest) t
theorem last_of_grouped {t w : Nat} {xs : List Nat} (h : Grouped t [w] (xs : Bag)) : Nonempty (Last t xs) := by
  generalize eq : (xs : Bag) = stock at h
  cases h with
  | @split fs part rest w before later =>
    cases later with
    | finish after => exact ⟨⟨part,rest,w,eq,before,after⟩⟩
def privatePair (t : Nat) (xs : List Nat) (x p q : Nat) : Bool :=
  pairBit t p q && (xs.count x == 1) &&
  xs.all (fun y => !pairBit y p q || y == x)
theorem carries {t xs x p q} (h : Last t xs) (valid : privatePair t xs x p q = true) :
    distinguishes h.wire p q ↔ x ∈ h.part := by
  simp only [privatePair,Bool.and_eq_true,beq_iff_eq] at valid
  have tgt : distinguishes t p q := by simpa [pairBit,distinguishes] using valid.1.1
  have unique : ∀ y ∈ (xs : Bag), distinguishes y p q → y=x := by
    intro y hy dy
    have chk := List.all_eq_true.mp valid.2 y (by simpa using hy)
    have yes : pairBit y p q = true := by simpa [pairBit,distinguishes] using dy
    simpa [yes] using chk
  constructor
  · intro yes
    obtain ⟨y,hy,dy⟩ := tree_leaf h.before yes
    have eq := unique y (h.split ▸ Multiset.mem_add.mpr (Or.inl hy)) dy
    exact eq ▸ hy
  · intro inside
    obtain ⟨y,hy,dy⟩ := tree_leaf h.after tgt
    rcases Multiset.mem_cons.mp hy with rfl|mem
    · exact dy
    rcases Multiset.mem_cons.mp mem with rfl|rem
    · exact dy
    have eq := unique y (h.split ▸ Multiset.mem_add.mpr (Or.inr rem)) dy
    subst y
    have left : 0 < h.part.count x := Multiset.count_pos.mpr inside
    have right : 0 < h.rest.count x := Multiset.count_pos.mpr rem
    have one : (xs : Bag).count x = 1 := by simpa using valid.1.2
    rw [h.split,Multiset.count_add] at one
    omega
theorem triangle {t xs i j k p q a b} (h : Last t xs)
    (one : privatePair t xs i p a = true) (two : privatePair t xs j b q = true)
    (three : privatePair t xs k p q = true) :
    i∈h.part → j∈h.part → k∈h.part := by
  intro hi hj
  exact (carries h three).mp ⟨((carries h one).mpr hi).1,((carries h two).mpr hj).2⟩
structure Six where
  p : Nat
  a : Nat
  b : Nat
  q : Nat
  c : Nat
  d : Nat
  deriving DecidableEq
def Six.cells (e : Six) := [e.p,e.a,e.b,e.q,e.c,e.d]
def Six.price (e : Six) (v : Nat) := Unit124102.Conflict.measured e.cells v
def Six.bits (e : Six) (v : Nat) :=
  let i := pairBit v e.p e.a
  let j := pairBit v e.c e.q
  let k := pairBit v e.p e.b
  let l := pairBit v e.d e.q
  if i && j && k && l then 3 else (i || j).toNat + (k || l).toNat
theorem six_bits (e : Six) (v : Nat) : e.price v = e.bits v := by
  simp only [Six.price,Six.cells,Six.bits,Unit124102.Conflict.measured,Unit124102.Conflict.weight,
    BitVec.getLsbD_ofNat,Unit124102.Packed.sample_bit,pairBit]
  rfl
theorem six_sub (e : Six) (op : Bool) (a b : Nat) :
    e.price (bin op a b) ≤ e.price a+e.price b := by
  let xs := e.cells
  have both := Unit124102.Conflict.weight_gate (BitVec.ofNat 6 (Unit124102.Packed.sample xs a))
    (BitVec.ofNat 6 (Unit124102.Packed.sample xs b))
  unfold Six.price Unit124102.Conflict.measured
  rw [Unit124102.Packed.sample_bin]
  cases op <;> simp [bin,xs,both.1,both.2] at *
def edgeOk (t : Nat) (xs : List Nat) (i j : Nat) (e : Six) :=
  privatePair t xs i e.p e.a && privatePair t xs i e.c e.q &&
  privatePair t xs j e.p e.b && privatePair t xs j e.d e.q &&
  (e.bits t == 3) && decide ((xs.map e.bits).sum ≤ 2)
theorem opposite {t xs i j e} (h : Last t xs) (ok : edgeOk t xs i j e = true) :
    (i∈h.part) ↔ ¬(j∈h.part) := by
  simp only [edgeOk,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨oa,ob⟩,oc⟩,od⟩,top⟩,small⟩ := ok
  simp only [← six_bits] at top
  have eqp : e.bits = e.price := funext (fun v => (six_bits e v).symm)
  rw [eqp] at small
  have part := Unit124102.TreeWeight.tree_weight h.before e.price (six_sub e)
  have last := Unit124102.TreeWeight.tree_weight h.after e.price (six_sub e)
  have sum : (h.part.map e.price).sum + (h.rest.map e.price).sum ≤ 2 := by
    rw [← Multiset.sum_add,← Multiset.map_add,← h.split]
    simpa using small
  simp only [Multiset.map_cons,Multiset.sum_cons,top] at last
  have val (x p q : Nat) (hx : privatePair t xs x p q = true) :
      pairBit h.wire p q = decide (x∈h.part) := by
    apply Bool.eq_iff_iff.mpr
    simpa [pairBit,distinguishes] using carries h hx
  have price := six_bits e h.wire
  simp only [Six.bits,val _ _ _ oa,val _ _ _ ob,val _ _ _ oc,val _ _ _ od] at price
  by_cases a : i∈h.part <;> by_cases b : j∈h.part <;> simp_all <;> omega
inductive Rule where
  | edge (i j : Nat) (cells : Six)
  | tri (i j k p q b a : Nat)
  deriving DecidableEq
def Rule.ok (target : Nat) (xs vs : List Nat) : Rule → Bool
  | .edge i j e => decide (i<7 ∧ j<7) && edgeOk target xs (vs.getD i 0) (vs.getD j 0) e
  | .tri i j k p q b a => decide (i<7 ∧ j<7 ∧ k<7) &&
      privatePair target xs (vs.getD i 0) p a && privatePair target xs (vs.getD j 0) b q &&
      privatePair target xs (vs.getD k 0) p q
def pack : Nat → (Nat → Bool) → Nat
  | 0,_ => 0
  | n+1,f => Nat.bit (f 0) (pack n (fun k => f (k+1)))
theorem pack_bound (n : Nat) (f : Nat → Bool) : pack n f < 2^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have bound := ih (fun k => f (k+1))
    cases h : f 0 <;> simp [pack,Nat.bit_val,pow_succ,h] <;> omega
theorem pack_bit {n i : Nat} (f : Nat → Bool) (h : i<n) : (pack n f).testBit i=f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [pack,Nat.testBit_bit_zero]
    | succ i => exact (Nat.testBit_bit_succ ..).trans (ih _ (by omega))
def pattern (i : Nat) := ([226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] : List Nat).getD i 0
def univ : Nat := 2^128-1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem patterns : ∀ (i : Fin 7) (k : Fin 128),
    (pattern i.val).testBit k.val = k.val.testBit i.val := by decide +kernel
def Rule.bits : Rule → Nat
  | .edge i j _ => pattern i ^^^ pattern j
  | .tri i j k _ _ _ _ => (univ ^^^ (pattern i &&& pattern j)) ||| pattern k
def assignment {t xs} (h : Last t xs) (vs : List Nat) :=
  pack 7 (fun i => decide (vs.getD i 0 ∈ h.part))
theorem assignment_lt {t xs} (h : Last t xs) (vs : List Nat) : assignment h vs < 128 :=
  pack_bound 7 _
theorem pattern_at {t xs} (h : Last t xs) (vs : List Nat) {i : Nat} (hi : i<7) :
  (pattern i).testBit (assignment h vs) = decide (vs.getD i 0 ∈ h.part) :=
  (patterns ⟨i,hi⟩ ⟨_,assignment_lt h vs⟩).trans (pack_bit _ hi)
theorem univ_at {k : Nat} (h : k<128) : univ.testBit k = true := by
  unfold univ
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h
theorem rule_at {t xs} (h : Last t xs) (vs : List Nat) (r : Rule)
    (ok : r.ok t xs vs = true) : r.bits.testBit (assignment h vs) = true := by
  cases r with
  | edge i j e =>
    simp only [Rule.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    have eq := opposite h ok.2
    simp only [Rule.bits,Nat.testBit_xor,pattern_at h vs ok.1.1,pattern_at h vs ok.1.2]
    by_cases a : vs.getD i 0 ∈ h.part <;> by_cases b : vs.getD j 0 ∈ h.part <;> simp_all
  | tri i j k p q b a =>
    simp only [Rule.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hi,hj,hk⟩,one⟩,two⟩,three⟩ := ok
    have imp := triangle h one two three
    simp only [Rule.bits,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,
      pattern_at h vs hi,pattern_at h vs hj,pattern_at h vs hk,univ_at (assignment_lt h vs)]
    by_cases x : vs.getD i 0 ∈ h.part <;> by_cases y : vs.getD j 0 ∈ h.part <;> simp_all
def possible : List Rule → Nat
  | [] => univ
  | r::rs => r.bits &&& possible rs
theorem possible_at {t xs} (h : Last t xs) (vs : List Nat) (rs : List Rule)
    (ok : rs.all (Rule.ok t xs vs) = true) : (possible rs).testBit (assignment h vs) = true := by
  induction rs with
  | nil => exact univ_at (assignment_lt h vs)
  | cons r rs ih =>
    have pair := Bool.and_eq_true_iff.mp (by simpa only [List.all_cons] using ok)
    simp [possible,Nat.testBit_and,rule_at h vs r pair.1,ih pair.2]
def check (t : Nat) (xs vs : List Nat) (rs : List Rule) :=
  rs.all (Rule.ok t xs vs) && (possible rs == 0)
theorem checked {t xs vs rs} (yes : check t xs vs rs = true) (w : Nat) :
    ¬Grouped t [w] (xs : Bag) := by
  intro run
  obtain ⟨h⟩ := last_of_grouped run
  obtain ⟨good,empty⟩ := Bool.and_eq_true_iff.mp yes
  have bad := possible_at h vs rs good
  rw [beq_iff_eq.mp empty] at bad
  simp at bad
def decode (dictionary word : Nat) : Rule :=
  let i := word % 8
  let j := (word >>> 3) % 8
  let k := (word >>> 6) % 8
  let entry := dictionary >>> (37*(word >>> 9))
  let cell := fun n : Nat => (entry >>> (1+6*n)) % 64
  if entry.testBit 0 then .tri i j k (cell 0) (cell 1) (cell 2) (cell 3)
  else .edge i j ⟨cell 0,cell 1,cell 2,cell 3,cell 4,cell 5⟩
def readRules (dictionary : Nat) : Nat → Nat → List Rule
  | 0,_ => []
  | n+1,bits => decode dictionary (bits % 131072) :: readRules dictionary n (bits>>>17)
def packedCheck (t : Nat) (xs : List Nat) (dictionary data : Nat) :=
  let vs := (List.range 7).map (fun i => xs.getD ((data >>> (4+4*i))%16) 0)
  check t xs vs (readRules dictionary (data % 16) (data>>>32))
theorem packed_sound {t xs dictionary data} (yes : packedCheck t xs dictionary data = true) (w : Nat) :
    ¬ Grouped t [w] (xs : Bag) := checked yes w
end Unit124102.OneFork

namespace Unit124102.DecisionPrice
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.Packed Unit124102.TreeWeight
structure Node where
  lo : Nat
  hi : Nat
  zero : Nat
  one : Nat
  deriving Inhabited, DecidableEq
structure Table where
  size : Nat
  data : Nat
def read (t : Table) (i : Nat) : Node :=
  if i < t.size then
    let n := t.data >>> (32*i)
    ⟨n % 16, (n >>> 4) % 16, (n >>> 8) % 4096, (n >>> 20) % 4096⟩
  else default
def inside (t : Table) (v : Node) : Bool :=
  decide (v.lo ≤ v.hi ∧ v.lo ≤ (read t v.zero).lo ∧ (read t v.zero).hi ≤ v.hi ∧
    v.lo ≤ (read t v.one).lo ∧ (read t v.one).hi ≤ v.hi)
def consistent (t : Table) := (List.range t.size).all (fun i => inside t (read t i)) && inside t default
theorem inside_read {t : Table} (h : consistent t = true) (i : Nat) : inside t (read t i) = true := by
  obtain ⟨rows,others⟩ := Bool.and_eq_true_iff.mp h
  by_cases lt : i < t.size
  · exact List.all_eq_true.mp rows i (List.mem_range.mpr lt)
  · simpa [read,lt] using others
def pick (v : Node) (b : Bool) := if b then v.one else v.zero
def eval (t : Table) : Nat → Nat → Nat → Nat
  | 0,i,_ => (read t i).lo
  | n+1,i,x => eval t n (pick (read t i) (x.testBit n)) x
theorem bounds {t : Table} (valid : consistent t = true) (n i x : Nat) :
    (read t i).lo ≤ eval t n i x ∧ eval t n i x ≤ (read t i).hi := by
  induction n generalizing i with
  | zero => exact ⟨le_rfl,(of_decide_eq_true (inside_read valid i)).1⟩
  | succ n ih =>
    have h := of_decide_eq_true (inside_read valid i)
    cases bit : x.testBit n
    · simpa [eval,pick,bit] using And.intro (le_trans h.2.1 (ih (read t i).zero).1)
        (le_trans (ih (read t i).zero).2 h.2.2.1)
    · simpa [eval,pick,bit] using And.intro (le_trans h.2.2.2.1 (ih (read t i).one).1)
        (le_trans (ih (read t i).one).2 h.2.2.2.2)
def check (t : Table) (op : Bool) : Nat → Nat → Nat → Nat → Bool
  | n,a,b,c =>
    let x := read t a; let y := read t b; let z := read t c
    if z.hi ≤ x.lo + y.lo then true else
    match n with
    | 0 => false
    | k+1 =>
      check t op k x.zero y.zero z.zero &&
      check t op k x.zero y.one (pick z (!op)) &&
      check t op k x.one y.zero (pick z (!op)) &&
      check t op k x.one y.one z.one
theorem check_sound {t : Table} (valid : consistent t = true) (op : Bool) (n a b c x y : Nat)
    (h : check t op n a b c = true) : eval t n c (bin op x y) ≤ eval t n a x + eval t n b y := by
  induction n generalizing a b c with
  | zero =>
    simp only [check, Bool.if_true_right, Bool.false_eq_true, ite_false] at h
    have hi := (bounds valid 0 c (bin op x y)).2
    simp only [eval] at *; split at h <;> simp_all <;> omega
  | succ k ih =>
    simp only [check] at h
    split at h
    next small =>
      exact (bounds valid (k+1) c _).2.trans (small.trans (Nat.add_le_add (bounds valid (k+1) a _).1 (bounds valid (k+1) b _).1))
    next _ =>
      simp only [Bool.and_eq_true] at h
      cases op <;> cases xa : x.testBit k <;> cases yb : y.testBit k <;>
        simp only [eval,pick,bin,Nat.testBit_and,Nat.testBit_or,xa,yb,Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,ite_true,Bool.false_eq_true,ite_false] at * <;>
        first | exact ih _ _ _ h.1.1.1 | exact ih _ _ _ h.1.1.2 | exact ih _ _ _ h.1.2 | exact ih _ _ _ h.2
theorem excludes {tab : Table} {n root : Nat} (consistent' : consistent tab = true)
    (both : check tab false n root root root = true ∧ check tab true n root root root = true)
    (pts : List Nat) {ws : List Nat} {target : Nat}
    (gap : (ws.map (fun w => eval tab n root (sample pts w))).sum < eval tab n root (sample pts target)) :
    ¬ Tree (ws : Bag) target := by
  intro tree
  have h := tree_weight tree (fun w => eval tab n root (sample pts w)) (by
    intro op a b; rw [sample_bin]; apply check_sound consistent'
    cases op
    · exact both.1
    · exact both.2)
  exact (Nat.not_lt_of_ge (by simpa using h)) gap
end Unit124102.DecisionPrice
namespace Unit124102.DecisionPrice
theorem combine {t : Table} {op : Bool} {d a b c : Nat}
    (h00 : check t op d (read t a).zero (read t b).zero (read t c).zero = true)
    (h01 : check t op d (read t a).zero (read t b).one (pick (read t c) (!op)) = true)
    (h10 : check t op d (read t a).one (read t b).zero (pick (read t c) (!op)) = true)
    (h11 : check t op d (read t a).one (read t b).one (read t c).one = true) :
    check t op (d+1) a b c = true := by
  simp only [check]; split <;> simp_all
end Unit124102.DecisionPrice

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
section
namespace Unit124102.EndpointCertificate
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.DecisionPrice
def tab0 : Table := ⟨110, 0x6c03f5006b05b5106a0615106906551068066510670125100900d2105205242064062510630125100d0092104d04d4306005d5101305f5105e05e3102c0173101305c510400402105a04c5105905051058057520180125205605252055054530230464305302353004005540510254201f0153204f04e5100e0125104904d430480174304b0445101304a5204904542048047430150464304601543004004440410173201304351042040310410163200b0153202c00d2103e02a5003d0345003c0375101303b5103a038310390392101e00b2102002031013036520350183201700d3203302f50013032500310302002b02c2000800c2001302e5002d00a2002c02b2000700b210060071002901b5002801d510130275102602241025024420230234302301f42003004430210203101f01f3201f01e31002003320010022101301c520180183201a014500130195101800e31017016320150153301500b320030033301300f500120125501101155010010550050055500e00a2000d00c2100b00b2200b00721002002220090081000700711007006100010011100000000005005550040044400300333002002220010011100000000⟩
private theorem ok0 : consistent tab0 = true := by decide +kernel
private theorem b0_1 : check tab0 false 8 63 63 63 = true := by decide +kernel
private theorem b0_2 : check tab0 false 8 63 108 108 = true := by decide +kernel
private theorem b0_3 : check tab0 false 8 108 63 108 = true := by decide +kernel
private theorem b0_4 : check tab0 false 8 108 108 108 = true := by decide +kernel
private theorem b0_0 : check tab0 false 9 109 109 109 = true := combine b0_1 b0_2 b0_3 b0_4
private theorem b0_5 : check tab0 true 9 109 109 109 = true := by decide +kernel
private theorem impossible0 (s pts : List Nat) (gap : (s.map (fun x => eval tab0 9 109 (Unit124102.Packed.sample pts x))).sum < eval tab0 9 109 (Unit124102.Packed.sample pts goal)) : ¬ Tree (s : Bag) goal := DecisionPrice.excludes ok0 ⟨b0_0,b0_5⟩ pts gap
def stock0 : List Nat := [63, 63, 63, 4032, 258048, 1090785345, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock0 : ¬ Tree (stock0 : Bag) goal := impossible0 _ [14, 7, 6, 22, 34, 12, 16, 18, 10] (by decide +kernel)
def stock1 : List Nat := [63, 63, 4032, 258048, 16515072, 1090785345, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock1 : ¬ Tree (stock1 : Bag) goal := impossible0 _ [15, 10, 6, 25, 31, 12, 13, 24, 7] (by decide +kernel)
def stock2 : List Nat := [63, 63, 4032, 258048, 1056964608, 1090785345, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock2 : ¬ Tree (stock2 : Bag) goal := impossible0 _ [14, 10, 6, 22, 31, 12, 13, 24, 7] (by decide +kernel)
def stock3 : List Nat := [63, 63, 4032, 258048, 1090785345, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094672, 18241094672, 34905131040]
theorem impossible_stock3 : ¬ Tree (stock3 : Bag) goal := impossible0 _ [17, 10, 6, 22, 19, 12, 13, 24, 7] (by decide +kernel)
def stock4 : List Nat := [63, 63, 4032, 258048, 1090785345, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094672, 34905131040, 34905131040]
theorem impossible_stock4 : ¬ Tree (stock4 : Bag) goal := impossible0 _ [15, 7, 6, 22, 28, 12, 16, 18, 10] (by decide +kernel)
def stock5 : List Nat := [63, 63, 4032, 258048, 1090785345, 2197561474, 2197561474, 4363141380, 18241094672, 26833159704, 26833159704, 34905131040]
theorem impossible_stock5 : ¬ Tree (stock5 : Bag) goal := impossible0 _ [14, 10, 6, 22, 19, 12, 13, 24, 7] (by decide +kernel)
def stock6 : List Nat := [63, 63, 4032, 258048, 1090785345, 2197561474, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock6 : ¬ Tree (stock6 : Bag) goal := impossible0 _ [15, 7, 6, 22, 28, 12, 16, 18, 10] (by decide +kernel)
def stock9 : List Nat := [63, 4032, 258048, 1090785345, 2197561474, 2197561535, 2197561535, 4363141380, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock9 : ¬ Tree (stock9 : Bag) goal := impossible0 _ [14, 7, 6, 25, 28, 12, 16, 18, 10] (by decide +kernel)
def stock10 : List Nat := [63, 4032, 258048, 1090785345, 2197561474, 2197561474, 4363141439, 4363141439, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock10 : ¬ Tree (stock10 : Bag) goal := impossible0 _ [14, 7, 6, 22, 28, 12, 16, 18, 10] (by decide +kernel)
def stock11 : List Nat := [63, 4032, 258048, 1090785345, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094719, 18241094719, 34905131040]
theorem impossible_stock11 : ¬ Tree (stock11 : Bag) goal := impossible0 _ [14, 10, 6, 22, 31, 12, 13, 24, 7] (by decide +kernel)
def stock18 : List Nat := [4032, 258048, 16515072, 1090785345, 2197561474, 2197561474, 4363141439, 4363141439, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock18 : ¬ Tree (stock18 : Bag) goal := impossible0 _ [15, 7, 6, 25, 34, 12, 16, 18, 10] (by decide +kernel)
def stock19 : List Nat := [4032, 258048, 1056964608, 1090785345, 2197561474, 2197561474, 4363141439, 4363141439, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock19 : ¬ Tree (stock19 : Bag) goal := impossible0 _ [14, 7, 6, 22, 34, 12, 16, 18, 10] (by decide +kernel)
def stock20 : List Nat := [63, 4032, 258048, 1090785345, 2197561474, 2197561535, 4363141380, 18243191832, 18243191832, 34905131040]
theorem impossible_stock20 : ¬ Tree (stock20 : Bag) goal := impossible0 _ [14, 7, 6, 21, 27, 12, 16, 18, 10] (by decide +kernel)
def stock21 : List Nat := [4032, 258048, 1090785345, 2197561474, 2197561474, 2197561474, 4363141439, 4363141439, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock21 : ¬ Tree (stock21 : Bag) goal := impossible0 _ [15, 7, 6, 25, 34, 12, 16, 18, 10] (by decide +kernel)
def stock22 : List Nat := [4032, 258048, 1090785345, 2197561474, 2197561474, 4363141439, 4363141439, 8726282760, 18241094672, 18241094672, 18241094672, 34905131040]
theorem impossible_stock22 : ¬ Tree (stock22 : Bag) goal := impossible0 _ [17, 10, 6, 22, 19, 12, 13, 24, 7] (by decide +kernel)
def stock23 : List Nat := [4032, 258048, 1090785345, 2197561474, 2197561474, 4363141439, 4363141439, 8726282760, 18241094672, 18241094672, 34905131040, 34905131040]
theorem impossible_stock23 : ¬ Tree (stock23 : Bag) goal := impossible0 _ [14, 7, 6, 25, 28, 12, 16, 18, 10] (by decide +kernel)
def stock24 : List Nat := [4032, 258048, 1090785345, 2197561474, 2197561474, 4363141439, 4363141439, 18241094672, 26833159704, 26833159704, 34905131040]
theorem impossible_stock24 : ¬ Tree (stock24 : Bag) goal := impossible0 _ [15, 10, 6, 22, 31, 12, 13, 24, 7] (by decide +kernel)
def stock28 : List Nat := [4032, 258048, 68157503, 68157503, 1090785345, 2197561474, 8726282760, 18241094672, 20400907410, 34905131040]
theorem impossible_stock28 : ¬ Tree (stock28 : Bag) goal := impossible0 _ [15, 10, 6, 22, 19, 12, 13, 24, 7] (by decide +kernel)
def stock34 : List Nat := [4032, 258048, 1090785345, 2197561474, 2197561474, 4363141439, 4363141439, 4363141439, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock34 : ¬ Tree (stock34 : Bag) goal := impossible0 _ [17, 7, 6, 25, 28, 12, 16, 18, 10] (by decide +kernel)
def stock35 : List Nat := [4032, 258048, 1090785345, 2197561474, 2197561474, 4363141439, 8726282760, 18241094672, 22537127231, 22537127231, 34905131040]
theorem impossible_stock35 : ¬ Tree (stock35 : Bag) goal := impossible0 _ [14, 10, 6, 25, 19, 12, 13, 24, 7] (by decide +kernel)
def stock36 : List Nat := [4032, 258048, 1090785345, 2197561474, 4363141439, 6559654335, 6559654335, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock36 : ¬ Tree (stock36 : Bag) goal := impossible0 _ [15, 7, 6, 22, 28, 12, 16, 18, 10] (by decide +kernel)
def stock37 : List Nat := [4032, 258048, 1090785345, 2197561474, 4363141439, 6559654335, 18243191832, 18243191832, 34905131040]
theorem impossible_stock37 : ¬ Tree (stock37 : Bag) goal := impossible0 _ [14, 7, 6, 22, 28, 12, 16, 18, 10] (by decide +kernel)
def stock42 : List Nat := [63, 63, 4032, 258048, 16515072, 16515072, 1090785345, 2181570690, 2181570690, 4363141380, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock42 : ¬ Tree (stock42 : Bag) goal := impossible0 _ [17, 10, 6, 25, 31, 12, 13, 24, 7] (by decide +kernel)
def stock44 : List Nat := [4032, 258048, 16515072, 16515072, 1090785345, 2181570690, 2181570690, 4363141439, 4363141439, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock44 : ¬ Tree (stock44 : Bag) goal := impossible0 _ [15, 10, 6, 25, 31, 12, 13, 24, 7] (by decide +kernel)
def stock46 : List Nat := [63, 63, 4032, 258048, 1090785345, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock46 : ¬ Tree (stock46 : Bag) goal := impossible0 _ [14, 10, 6, 22, 19, 12, 13, 24, 7] (by decide +kernel)
def stock47 : List Nat := [63, 63, 4032, 258048, 1090785345, 2197561474, 2197561474, 4363141380, 18241094672, 26833159704, 34905131040]
theorem impossible_stock47 : ¬ Tree (stock47 : Bag) goal := impossible0 _ [17, 7, 6, 22, 34, 12, 16, 18, 10] (by decide +kernel)
def stock48 : List Nat := [63, 63, 4032, 258048, 1090785345, 2197561474, 4363141380, 8726282760, 18241094672, 20400907410, 34905131040]
theorem impossible_stock48 : ¬ Tree (stock48 : Bag) goal := impossible0 _ [14, 7, 6, 25, 34, 12, 16, 18, 10] (by decide +kernel)
def stock49 : List Nat := [63, 63, 258048, 1090785345, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094672, 34905133024]
theorem impossible_stock49 : ¬ Tree (stock49 : Bag) goal := impossible0 _ [14, 7, 6, 22, 34, 12, 16, 18, 10] (by decide +kernel)
def stock50 : List Nat := [63, 4032, 258048, 1090785345, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094719, 34905131040]
theorem impossible_stock50 : ¬ Tree (stock50 : Bag) goal := impossible0 _ [14, 7, 6, 22, 34, 12, 16, 18, 10] (by decide +kernel)
def stock51 : List Nat := [63, 4032, 258048, 1090785345, 2197561474, 2197561474, 4363141439, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock51 : ¬ Tree (stock51 : Bag) goal := impossible0 _ [14, 7, 6, 22, 34, 12, 16, 18, 10] (by decide +kernel)
def stock52 : List Nat := [63, 4032, 258048, 1090785345, 2197561474, 2197561535, 4363141380, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock52 : ¬ Tree (stock52 : Bag) goal := impossible0 _ [15, 7, 6, 22, 28, 12, 16, 18, 10] (by decide +kernel)
def stock53 : List Nat := [63, 4032, 258111, 1090785345, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock53 : ¬ Tree (stock53 : Bag) goal := impossible0 _ [14, 7, 6, 25, 28, 12, 16, 18, 10] (by decide +kernel)
def stock54 : List Nat := [63, 4032, 1090785345, 2197561474, 2197561474, 4363383103, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock54 : ¬ Tree (stock54 : Bag) goal := impossible0 _ [14, 10, 6, 22, 31, 12, 20, 24, 7] (by decide +kernel)
def stock55 : List Nat := [63, 4095, 258048, 1090785345, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock55 : ¬ Tree (stock55 : Bag) goal := impossible0 _ [15, 7, 6, 22, 28, 12, 16, 18, 10] (by decide +kernel)
def stock56 : List Nat := [63, 258048, 1090785345, 2197561474, 2197561474, 4363145215, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock56 : ¬ Tree (stock56 : Bag) goal := impossible0 _ [17, 20, 6, 22, 28, 12, 16, 18, 10] (by decide +kernel)
def stock57 : List Nat := [4032, 258048, 1090785345, 2197561474, 2197561474, 4363141439, 4363141439, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock57 : ¬ Tree (stock57 : Bag) goal := impossible0 _ [15, 7, 6, 25, 34, 12, 16, 18, 10] (by decide +kernel)
def stock58 : List Nat := [4032, 258048, 1090785345, 2197561474, 2197561474, 4363141439, 4363141439, 18241094672, 26833159704, 34905131040]
theorem impossible_stock58 : ¬ Tree (stock58 : Bag) goal := impossible0 _ [14, 7, 6, 22, 27, 12, 16, 18, 10] (by decide +kernel)
def stock59 : List Nat := [4032, 258048, 1090785345, 2197561474, 2197561474, 4363141439, 8726282760, 18241094672, 22537127231, 34905131040]
theorem impossible_stock59 : ¬ Tree (stock59 : Bag) goal := impossible0 _ [17, 7, 6, 22, 34, 12, 16, 18, 10] (by decide +kernel)
def stock60 : List Nat := [4032, 258048, 1090785345, 2197561474, 4363141439, 4363141439, 8726282760, 18241094672, 20400907410, 34905131040]
theorem impossible_stock60 : ¬ Tree (stock60 : Bag) goal := impossible0 _ [15, 7, 6, 25, 34, 12, 16, 18, 10] (by decide +kernel)
def stock61 : List Nat := [4032, 258048, 1090785345, 2197561474, 4363141439, 6559654335, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock61 : ¬ Tree (stock61 : Bag) goal := impossible0 _ [14, 7, 6, 22, 28, 12, 16, 18, 10] (by decide +kernel)
def stock62 : List Nat := [4032, 1090785345, 2197561474, 2197561474, 4363141439, 4363383103, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock62 : ¬ Tree (stock62 : Bag) goal := impossible0 _ [32, 7, 6, 22, 34, 12, 16, 18, 10] (by decide +kernel)
def stock63 : List Nat := [258048, 1090785345, 2197561474, 2197561474, 4363141439, 4363145215, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock63 : ¬ Tree (stock63 : Bag) goal := impossible0 _ [15, 7, 6, 22, 28, 12, 16, 18, 10] (by decide +kernel)
def tab1 : Table := ⟨250, 0xf809e700f70c8600f60e1610f50e9510f40ef410f30f2410e40b8420f10f04108d0164201a013310ee0eb420ed017420ec0123205100e320ea01442094013430e80e3510e70e6410a5035410e50e44201301643012013320e201851020044510e00d1610df0d8620de0db620dd0dc520d501642016068540da0d96307407863026068530d70d3620d60d4520d50264203805142066068540750d263026066530d00cb510cf0cd410ce0224100c012210cc0a342026016430ca0c95109f06751067063520c70b4500c60bd500c50c0510c40c35105d0b0520c20c14105201641012016420580bf520be01c42039013420bc0b6500bb0b95004c0ba51048049410b80b74001f0214203f01f300450b551043020410b30a8500b20ac510b10af5103a0b052021037530ae0ad410290164100f016420300ab520aa064520a90265202d028520a70a1400a60a4400220a54101e01f310a30a23000f0133200a012200180a04106309f4100f00c3109d0627009c0847109b08c5109a093510990965209804352097037530380154309501442094016430380384309208f5109101753090016540550555408e01b3108d013320510513208b0885208a06c53089044530370375408708552086044530680375401c014320830707208207d730810816408007e6407f07864073073640680165407c0767307b0777407a0787407907374005007750710716607206664075067630740726307302d6300400664071036650060066606f06b5206e06c5306d017530160375402c0174306a065520690675306806654036036550660265303601554064063420260264302600f4206103e5006004f5005f0595105e05b5205d0355205c037520280154205a01c42039016420580545105702c530560165302d0555300400554053050310520133102705131002003320120122204e0465004d0475104c04a5102104b5300e036530490484100b0154200900e310350204104504250044043520370215302101f420410403001f01f3201e03f200080091003d0255003c0315103b0345203a0355203903752028038420030044301503654005005550210214303301c42032016420280284203002b5102f02c5302e0165302d02d53003005530160164402a010410290264102802741002004420010033101500e430240194002301d41022020410130214300e0154301f01e3100b00e3200900b2101c01b310130133301201a210090091101801140017014420160134301501544004004440130123200e00e3300b00b2201000d3000f00f3200e00b320030033300c00a2000b00921002002220090081000100111000000000070077700600666005005550040044400300333002002220010011100000000⟩
private theorem ok1 : consistent tab1 = true := by decide +kernel
private theorem b1_3 : check tab1 false 7 62 62 62 = true := by decide +kernel
private theorem b1_4 : check tab1 false 7 62 97 97 = true := by decide +kernel
private theorem b1_5 : check tab1 false 7 97 62 97 = true := by decide +kernel
private theorem b1_6 : check tab1 false 7 97 97 97 = true := by decide +kernel
private theorem b1_2 : check tab1 false 8 98 98 98 = true := combine b1_3 b1_4 b1_5 b1_6
private theorem b1_7 : check tab1 false 8 98 157 157 = true := by decide +kernel
private theorem b1_8 : check tab1 false 8 157 98 157 = true := by decide +kernel
private theorem b1_9 : check tab1 false 8 157 157 157 = true := by decide +kernel
private theorem b1_1 : check tab1 false 9 158 158 158 = true := combine b1_2 b1_7 b1_8 b1_9
private theorem b1_12 : check tab1 false 7 62 180 180 = true := by decide +kernel
private theorem b1_13 : check tab1 false 7 62 199 199 = true := by decide +kernel
private theorem b1_14 : check tab1 false 7 97 180 199 = true := by decide +kernel
private theorem b1_15 : check tab1 false 7 97 199 199 = true := by decide +kernel
private theorem b1_11 : check tab1 false 8 98 200 200 = true := combine b1_12 b1_13 b1_14 b1_15
private theorem b1_16 : check tab1 false 8 98 247 247 = true := by decide +kernel
private theorem b1_17 : check tab1 false 8 157 200 247 = true := by decide +kernel
private theorem b1_18 : check tab1 false 8 157 247 247 = true := by decide +kernel
private theorem b1_10 : check tab1 false 9 158 248 248 = true := combine b1_11 b1_16 b1_17 b1_18
private theorem b1_21 : check tab1 false 7 180 62 180 = true := by decide +kernel
private theorem b1_22 : check tab1 false 7 180 97 199 = true := by decide +kernel
private theorem b1_23 : check tab1 false 7 199 62 199 = true := by decide +kernel
private theorem b1_24 : check tab1 false 7 199 97 199 = true := by decide +kernel
private theorem b1_20 : check tab1 false 8 200 98 200 = true := combine b1_21 b1_22 b1_23 b1_24
private theorem b1_25 : check tab1 false 8 200 157 247 = true := by decide +kernel
private theorem b1_26 : check tab1 false 8 247 98 247 = true := by decide +kernel
private theorem b1_27 : check tab1 false 8 247 157 247 = true := by decide +kernel
private theorem b1_19 : check tab1 false 9 248 158 248 = true := combine b1_20 b1_25 b1_26 b1_27
private theorem b1_29 : check tab1 false 8 200 200 200 = true := by decide +kernel
private theorem b1_30 : check tab1 false 8 200 247 247 = true := by decide +kernel
private theorem b1_31 : check tab1 false 8 247 200 247 = true := by decide +kernel
private theorem b1_32 : check tab1 false 8 247 247 247 = true := by decide +kernel
private theorem b1_28 : check tab1 false 9 248 248 248 = true := combine b1_29 b1_30 b1_31 b1_32
private theorem b1_0 : check tab1 false 10 249 249 249 = true := combine b1_1 b1_10 b1_19 b1_28
private theorem b1_34 : check tab1 true 9 158 158 158 = true := by decide +kernel
private theorem b1_35 : check tab1 true 9 158 248 158 = true := by decide +kernel
private theorem b1_36 : check tab1 true 9 248 158 158 = true := by decide +kernel
private theorem b1_38 : check tab1 true 8 200 200 200 = true := by decide +kernel
private theorem b1_39 : check tab1 true 8 200 247 200 = true := by decide +kernel
private theorem b1_40 : check tab1 true 8 247 200 200 = true := by decide +kernel
private theorem b1_41 : check tab1 true 8 247 247 247 = true := by decide +kernel
private theorem b1_37 : check tab1 true 9 248 248 248 = true := combine b1_38 b1_39 b1_40 b1_41
private theorem b1_33 : check tab1 true 10 249 249 249 = true := combine b1_34 b1_35 b1_36 b1_37
private theorem impossible1 (s pts : List Nat) (gap : (s.map (fun x => eval tab1 10 249 (Unit124102.Packed.sample pts x))).sum < eval tab1 10 249 (Unit124102.Packed.sample pts goal)) : ¬ Tree (s : Bag) goal := DecisionPrice.excludes ok1 ⟨b1_0,b1_33⟩ pts gap
def stock14 : List Nat := [63, 63, 4032, 1090785345, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094672, 34905258016, 34905258016]
theorem impossible_stock14 : ¬ Tree (stock14 : Bag) goal := impossible1 _ [2, 10, 0, 1, 7, 6, 3, 27, 21, 18] (by decide +kernel)
def stock32 : List Nat := [63, 4032, 2197565571, 2197565571, 4363383103, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock32 : ¬ Tree (stock32 : Bag) goal := impossible1 _ [19, 29, 13, 1, 5, 17, 21, 27, 3, 2] (by decide +kernel)
def stock40 : List Nat := [4032, 2197565571, 2197565571, 4363141439, 4363383103, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock40 : ¬ Tree (stock40 : Bag) goal := impossible1 _ [31, 29, 7, 0, 5, 11, 21, 27, 3, 8] (by decide +kernel)
def stock41 : List Nat := [4032, 2197561474, 2197561474, 4363141439, 4363383103, 8726282760, 18241098769, 18241098769, 34905131040]
theorem impossible_stock41 : ¬ Tree (stock41 : Bag) goal := impossible1 _ [31, 29, 13, 1, 5, 17, 21, 27, 3, 14] (by decide +kernel)
def tab2 : Table := ⟨306, 0x1300bb6012f0fb6012e1106112d11d6112c1256112b1276112a0b5621291284201101732014024431260b0510bd04e3112411f51123121510991225102409d530961205109d024530f111e420440534211c1166211b1176211a0a2621191184201701732024017420db0575211511152114113520a8112520981125209d095520510714310f1026110e1086210d1096210c08e6210b10a420110143200b015420cc089521071035310610453073105530150875304a0e2530850cf431010fe611000ff610c1080630be07a410c80fd520200fc4204401e420fa0d9500f90e8500f80ef500f70f2510f60f45103b0f5510140ae530380f351014087530f10f04201f0534201c053420ee0eb400ed0ec4201805342012053420ea0e93000e04e3000904e300e70e0520e60e1530e50e3530270e4530ae024530220e253087015530510de430df0dc420de0dd4304e04a4301604a430db06f320da04432017011320d80ca510d70d1520d60d2520d50d4520650d35203a0d35200b08752085023430d00cd420cf0ce4304e02243016022430cc01d320cb01c3201100b320c90c3510c80c5520c70c7540530c654087025540200c44201c01e420c20bf410c10c04304e01643016016430be0bc310bd00c3102e0082100c00c310ba06e600b9092610b80a5610b70ad620b60b1620b50b3620b20b4620240a0630b20b25201709d520b0078530770af530ae08754004005540ac0a7520ab0a9520aa09e52095024420a80a842095095420a604f43084053430a409c610a3058630a209f6309e0a1630a009d630040066409e09e5309d09d530030055309b0944109a0974109909841045095410240954209609641095045410020044209306f4201f04a420910836209008b6308f08a6308e08c6306708d6301507e630670675308a086530890545405308854087087540050045408504f4308402243014015430820766208107b6308007d6507c07f6507e055650060056507c07c550550555507a0784307707943025015430770774302401543075070420740714307307243014025430150254304a04a4302006f420440443206d0405006c05a5106b0625206a0645206906652068067520170254201405553065065420110254206304f430500534306105e4206004f4305f053430240254305d05c3201804e3205b05b220110112205904d510580525305705454053056540550255400500555053053440250254405104f4305004a430240144304e04e330140143304c0484104b0494201804a420250144301204432047043310460443104501131001003310140113204204221011041210010011103f02b4003e0354103d0374103c0394103b03a4102e0244100b02542038038410080154103601d4201f0224203403141033032420180224201201c3203002d3102f01c3102e00b310010022102c02c210080082102a01b4002902142028023430270264302402443025024430040044400300443022022430150154302001d4201f01e4201700b3201500b4201c01c3200b00b3201a01040019013420180164201701432002003320150144300400343003003330120123200b011320020022200f00a3000e00c3000d008200000022000b00831003002320090092000800720002001210010001000600666005005550040044400300333002002220010011100000000⟩
private theorem ok2 : consistent tab2 = true := by decide +kernel
private theorem b2_3 : check tab2 false 7 64 64 64 = true := by decide +kernel
private theorem b2_4 : check tab2 false 7 64 109 109 = true := by decide +kernel
private theorem b2_5 : check tab2 false 7 109 64 109 = true := by decide +kernel
private theorem b2_6 : check tab2 false 7 109 109 109 = true := by decide +kernel
private theorem b2_2 : check tab2 false 8 110 110 110 = true := combine b2_3 b2_4 b2_5 b2_6
private theorem b2_8 : check tab2 false 7 64 146 146 = true := by decide +kernel
private theorem b2_9 : check tab2 false 7 64 185 185 = true := by decide +kernel
private theorem b2_10 : check tab2 false 7 109 146 185 = true := by decide +kernel
private theorem b2_11 : check tab2 false 7 109 185 185 = true := by decide +kernel
private theorem b2_7 : check tab2 false 8 110 186 186 = true := combine b2_8 b2_9 b2_10 b2_11
private theorem b2_13 : check tab2 false 7 146 64 146 = true := by decide +kernel
private theorem b2_14 : check tab2 false 7 146 109 185 = true := by decide +kernel
private theorem b2_15 : check tab2 false 7 185 64 185 = true := by decide +kernel
private theorem b2_16 : check tab2 false 7 185 109 185 = true := by decide +kernel
private theorem b2_12 : check tab2 false 8 186 110 186 = true := combine b2_13 b2_14 b2_15 b2_16
private theorem b2_17 : check tab2 false 8 186 186 186 = true := by decide +kernel
private theorem b2_1 : check tab2 false 9 187 187 187 = true := combine b2_2 b2_7 b2_12 b2_17
private theorem b2_20 : check tab2 false 7 64 217 217 = true := by decide +kernel
private theorem b2_21 : check tab2 false 7 64 250 250 = true := by decide +kernel
private theorem b2_22 : check tab2 false 7 109 217 250 = true := by decide +kernel
private theorem b2_23 : check tab2 false 7 109 250 250 = true := by decide +kernel
private theorem b2_19 : check tab2 false 8 110 251 251 = true := combine b2_20 b2_21 b2_22 b2_23
private theorem b2_25 : check tab2 false 7 64 272 272 = true := by decide +kernel
private theorem b2_26 : check tab2 false 7 64 302 302 = true := by decide +kernel
private theorem b2_27 : check tab2 false 7 109 272 302 = true := by decide +kernel
private theorem b2_28 : check tab2 false 7 109 302 302 = true := by decide +kernel
private theorem b2_24 : check tab2 false 8 110 303 303 = true := combine b2_25 b2_26 b2_27 b2_28
private theorem b2_29 : check tab2 false 8 186 251 303 = true := by decide +kernel
private theorem b2_30 : check tab2 false 8 186 303 303 = true := by decide +kernel
private theorem b2_18 : check tab2 false 9 187 304 304 = true := combine b2_19 b2_24 b2_29 b2_30
private theorem b2_33 : check tab2 false 7 217 64 217 = true := by decide +kernel
private theorem b2_34 : check tab2 false 7 217 109 250 = true := by decide +kernel
private theorem b2_35 : check tab2 false 7 250 64 250 = true := by decide +kernel
private theorem b2_36 : check tab2 false 7 250 109 250 = true := by decide +kernel
private theorem b2_32 : check tab2 false 8 251 110 251 = true := combine b2_33 b2_34 b2_35 b2_36
private theorem b2_37 : check tab2 false 8 251 186 303 = true := by decide +kernel
private theorem b2_39 : check tab2 false 7 272 64 272 = true := by decide +kernel
private theorem b2_40 : check tab2 false 7 272 109 302 = true := by decide +kernel
private theorem b2_41 : check tab2 false 7 302 64 302 = true := by decide +kernel
private theorem b2_42 : check tab2 false 7 302 109 302 = true := by decide +kernel
private theorem b2_38 : check tab2 false 8 303 110 303 = true := combine b2_39 b2_40 b2_41 b2_42
private theorem b2_43 : check tab2 false 8 303 186 303 = true := by decide +kernel
private theorem b2_31 : check tab2 false 9 304 187 304 = true := combine b2_32 b2_37 b2_38 b2_43
private theorem b2_45 : check tab2 false 8 251 251 251 = true := by decide +kernel
private theorem b2_46 : check tab2 false 8 251 303 303 = true := by decide +kernel
private theorem b2_47 : check tab2 false 8 303 251 303 = true := by decide +kernel
private theorem b2_48 : check tab2 false 8 303 303 303 = true := by decide +kernel
private theorem b2_44 : check tab2 false 9 304 304 304 = true := combine b2_45 b2_46 b2_47 b2_48
private theorem b2_0 : check tab2 false 10 305 305 305 = true := combine b2_1 b2_18 b2_31 b2_44
private theorem b2_50 : check tab2 true 9 187 187 187 = true := by decide +kernel
private theorem b2_51 : check tab2 true 9 187 304 187 = true := by decide +kernel
private theorem b2_52 : check tab2 true 9 304 187 187 = true := by decide +kernel
private theorem b2_54 : check tab2 true 8 251 251 251 = true := by decide +kernel
private theorem b2_55 : check tab2 true 8 251 303 251 = true := by decide +kernel
private theorem b2_56 : check tab2 true 8 303 251 251 = true := by decide +kernel
private theorem b2_57 : check tab2 true 8 303 303 303 = true := by decide +kernel
private theorem b2_53 : check tab2 true 9 304 304 304 = true := combine b2_54 b2_55 b2_56 b2_57
private theorem b2_49 : check tab2 true 10 305 305 305 = true := combine b2_50 b2_51 b2_52 b2_53
private theorem impossible2 (s pts : List Nat) (gap : (s.map (fun x => eval tab2 10 305 (Unit124102.Packed.sample pts x))).sum < eval tab2 10 305 (Unit124102.Packed.sample pts goal)) : ¬ Tree (s : Bag) goal := DecisionPrice.excludes ok2 ⟨b2_0,b2_49⟩ pts gap
def stock13 : List Nat := [63, 63, 258048, 1090785345, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094672, 34905133024, 34905133024]
theorem impossible_stock13 : ¬ Tree (stock13 : Bag) goal := impossible2 _ [29, 17, 6, 7, 16, 13, 12, 24, 22, 18] (by decide +kernel)
def stock15 : List Nat := [63, 258048, 1090785345, 2197561474, 2197561474, 4363145215, 4363145215, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock15 : ¬ Tree (stock15 : Bag) goal := impossible2 _ [10, 14, 6, 7, 16, 13, 12, 24, 22, 18] (by decide +kernel)
def stock17 : List Nat := [63, 1056964608, 1090785345, 2197561474, 2197561474, 4363383103, 4363383103, 8726282760, 17452565520, 34905133024, 34905133024]
theorem impossible_stock17 : ¬ Tree (stock17 : Bag) goal := impossible2 _ [29, 8, 6, 7, 26, 13, 12, 24, 25, 18] (by decide +kernel)
def tab6 : Table := ⟨140, 0x8a06b500890785108806d5108707d5108608151085018510840835100d016510820165105b009310800185307f07e53032016530590165301907c5207b0185207a07a520790165205b0073207706d510760715101907552074018520730725202001652011016520190705106f0185106e06e5100b0165106c06c550190195506a03a500690495006805851067064510660185106504e4104b05c3106305e5206206153054054430600545305f026530030055305d05a4205c05c3205b00a320020033205904f4205300a4301905751056051410550524204f05442053026430030044304f04f4205004e4104b04f4104c00a4204d04b4104c007420020044204a007310010033104804050047043500460185004500c3004401c100090061003404242021041420290114201903f5103e03c3103d01f320110323203b01b3100d02021039025500380305201903753036034430330354302903243033031430320323300a00a330290294301902f5202e02b4202d02c42027029420270274202a028420110294202600a4302701142026007420040044402401a500190235102201e3102101f3202002022007007220110113201d01b3101c01c110090091101100d3101901450018018550170175501601655015015550050055501300f300120103100b0113100a0073200b00b3100e00c3000800d200070092100b0083000a009310030033300100111007006200020022200000000005005550040044400300333002002220010011100000000⟩
private theorem ok6 : consistent tab6 = true := by decide +kernel
private theorem b6_2 : check tab6 false 8 58 58 58 = true := by decide +kernel
private theorem b6_3 : check tab6 false 8 58 106 106 = true := by decide +kernel
private theorem b6_4 : check tab6 false 8 106 58 106 = true := by decide +kernel
private theorem b6_5 : check tab6 false 8 106 106 106 = true := by decide +kernel
private theorem b6_1 : check tab6 false 9 107 107 107 = true := combine b6_2 b6_3 b6_4 b6_5
private theorem b6_6 : check tab6 false 9 107 138 138 = true := by decide +kernel
private theorem b6_7 : check tab6 false 9 138 107 138 = true := by decide +kernel
private theorem b6_8 : check tab6 false 9 138 138 138 = true := by decide +kernel
private theorem b6_0 : check tab6 false 10 139 139 139 = true := combine b6_1 b6_6 b6_7 b6_8
private theorem b6_10 : check tab6 true 9 107 107 107 = true := by decide +kernel
private theorem b6_11 : check tab6 true 9 107 138 107 = true := by decide +kernel
private theorem b6_12 : check tab6 true 9 138 107 107 = true := by decide +kernel
private theorem b6_13 : check tab6 true 9 138 138 138 = true := by decide +kernel
private theorem b6_9 : check tab6 true 10 139 139 139 = true := combine b6_10 b6_11 b6_12 b6_13
private theorem impossible6 (s pts : List Nat) (gap : (s.map (fun x => eval tab6 10 139 (Unit124102.Packed.sample pts x))).sum < eval tab6 10 139 (Unit124102.Packed.sample pts goal)) : ¬ Tree (s : Bag) goal := DecisionPrice.excludes ok6 ⟨b6_0,b6_9⟩ pts gap
def stock7 : List Nat := [63, 4095, 4095, 258048, 1090785345, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock7 : ¬ Tree (stock7 : Bag) goal := impossible6 _ [18, 20, 5, 2, 29, 28, 26, 23, 22, 35] (by decide +kernel)
def stock8 : List Nat := [63, 4032, 258111, 258111, 1090785345, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock8 : ¬ Tree (stock8 : Bag) goal := impossible6 _ [18, 20, 5, 2, 29, 28, 26, 23, 25, 35] (by decide +kernel)
def stock12 : List Nat := [63, 63, 4032, 258048, 1090785345, 2197561474, 4363141380, 8726282760, 18241094672, 20400907410, 20400907410, 34905131040]
theorem impossible_stock12 : ¬ Tree (stock12 : Bag) goal := impossible6 _ [2, 3, 29, 27, 23, 31, 21, 5, 1, 35] (by decide +kernel)
def stock25 : List Nat := [4032, 258048, 1090785345, 2197561474, 4363141439, 4363141439, 8726282760, 18241094672, 20400907410, 20400907410, 34905131040]
theorem impossible_stock25 : ¬ Tree (stock25 : Bag) goal := impossible6 _ [8, 3, 29, 27, 23, 31, 21, 5, 20, 35] (by decide +kernel)
def stock26 : List Nat := [1215, 1215, 258048, 1090785345, 2197561474, 4363141380, 8726282760, 18241094672, 20400907410, 34905131040]
theorem impossible_stock26 : ¬ Tree (stock26 : Bag) goal := impossible6 _ [31, 20, 5, 2, 29, 28, 26, 23, 22, 35] (by decide +kernel)
def stock27 : List Nat := [258048, 1090785345, 2197561474, 4363142591, 4363142591, 8726282760, 18241094672, 20400907410, 34905131040]
theorem impossible_stock27 : ¬ Tree (stock27 : Bag) goal := impossible6 _ [18, 13, 5, 14, 29, 34, 16, 23, 22, 35] (by decide +kernel)
def stock30 : List Nat := [63, 4032, 258111, 2197565571, 2197565571, 4363141380, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock30 : ¬ Tree (stock30 : Bag) goal := impossible6 _ [2, 3, 29, 27, 23, 31, 21, 5, 0, 35] (by decide +kernel)
def stock31 : List Nat := [63, 4032, 258111, 2197561474, 2197561474, 4363141380, 8726282760, 18241098769, 18241098769, 34905131040]
theorem impossible_stock31 : ¬ Tree (stock31 : Bag) goal := impossible6 _ [18, 20, 5, 2, 29, 28, 26, 23, 25, 35] (by decide +kernel)
def stock33 : List Nat := [63, 4032, 2197561474, 2197561474, 4363383103, 8726282760, 18241098769, 18241098769, 34905131040]
theorem impossible_stock33 : ¬ Tree (stock33 : Bag) goal := impossible6 _ [31, 20, 5, 2, 29, 24, 26, 23, 22, 35] (by decide +kernel)
def stock38 : List Nat := [258048, 1090785345, 2197561474, 2197561474, 4363141439, 4363145215, 4363145215, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock38 : ¬ Tree (stock38 : Bag) goal := impossible6 _ [34, 16, 5, 14, 23, 31, 13, 29, 25, 35] (by decide +kernel)
def stock39 : List Nat := [4032, 1090785345, 2197561474, 2197561474, 4363141439, 4363383103, 4363383103, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock39 : ¬ Tree (stock39 : Bag) goal := impossible6 _ [31, 7, 5, 8, 29, 28, 10, 23, 22, 35] (by decide +kernel)
def stock43 : List Nat := [63, 63, 4032, 258048, 1090785345, 2181570690, 2197561474, 2197561474, 4363141380, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock43 : ¬ Tree (stock43 : Bag) goal := impossible6 _ [31, 20, 5, 2, 29, 34, 26, 23, 22, 35] (by decide +kernel)
def tab7 : Table := ⟨138, 0x8806f6008707c610860716208507f62084082620830186202301462081018620690806205e00e6301907e6207d018620690696207b0716107a0756101907961078018610770146107600e6100800a2101907461073018610720726100b00e61070070660190196606e03c6006d04c6106c05b6106b0656106a018620690686206700e6205e067420660113200200332064060610580636306205663061054640040066405205f6105e05c4205d011430030044304f01f4201905a61059053610580576305600e63056056530550545300300553005005550520516104e00e6105004e4104f011420020044204d011310010033104b0436104a046610490186104801b6104700e61008008110450246204004463035020430190426204103e6204003f6302f00e6302f0204302303d6202f0223203b0276003a02e6201903962038033620370366303400e630350344301f01f4401101f430320306203100e6200a0113202002f430110113301902d6202c0296202b02a6302000e6302002043023028620120223202601a600190256002401e600230216202200e6200a00a220200124201f011430040044401d01b6001c00e600070081001200b3101901660018018660170176600e00e66015010600140136201200e620120123201100a320030033300f00c6000900e6000d00d660060066600b0092000a008210020022200800710001001110000000000600666005005550040044400300333002002220010011100000000⟩
private theorem ok7 : consistent tab7 = true := by decide +kernel
private theorem b7_2 : check tab7 false 8 60 60 60 = true := by decide +kernel
private theorem b7_3 : check tab7 false 8 60 110 110 = true := by decide +kernel
private theorem b7_4 : check tab7 false 8 110 60 110 = true := by decide +kernel
private theorem b7_5 : check tab7 false 8 110 110 110 = true := by decide +kernel
private theorem b7_1 : check tab7 false 9 111 111 111 = true := combine b7_2 b7_3 b7_4 b7_5
private theorem b7_6 : check tab7 false 9 111 136 136 = true := by decide +kernel
private theorem b7_7 : check tab7 false 9 136 111 136 = true := by decide +kernel
private theorem b7_8 : check tab7 false 9 136 136 136 = true := by decide +kernel
private theorem b7_0 : check tab7 false 10 137 137 137 = true := combine b7_1 b7_6 b7_7 b7_8
private theorem b7_10 : check tab7 true 9 111 111 111 = true := by decide +kernel
private theorem b7_11 : check tab7 true 9 111 136 111 = true := by decide +kernel
private theorem b7_12 : check tab7 true 9 136 111 111 = true := by decide +kernel
private theorem b7_13 : check tab7 true 9 136 136 136 = true := by decide +kernel
private theorem b7_9 : check tab7 true 10 137 137 137 = true := combine b7_10 b7_11 b7_12 b7_13
private theorem impossible7 (s pts : List Nat) (gap : (s.map (fun x => eval tab7 10 137 (Unit124102.Packed.sample pts x))).sum < eval tab7 10 137 (Unit124102.Packed.sample pts goal)) : ¬ Tree (s : Bag) goal := DecisionPrice.excludes ok7 ⟨b7_0,b7_9⟩ pts gap
def stock16 : List Nat := [63, 4032, 1090785345, 2197561474, 2197561474, 4363383103, 4363383103, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock16 : ¬ Tree (stock16 : Bag) goal := impossible7 _ [19, 20, 5, 2, 29, 28, 26, 23, 22, 35] (by decide +kernel)
def stock29 : List Nat := [258048, 68158655, 68158655, 1090785345, 2197561474, 8726282760, 18241094672, 20400907410, 34905131040]
theorem impossible_stock29 : ¬ Tree (stock29 : Bag) goal := impossible7 _ [2, 20, 23, 19, 29, 34, 22, 5, 10, 35] (by decide +kernel)
def stock45 : List Nat := [4032, 258048, 1090785345, 2181570690, 2197561474, 2197561474, 4363141439, 4363141439, 8726282760, 18241094672, 18241094672, 34905131040]
theorem impossible_stock45 : ¬ Tree (stock45 : Bag) goal := impossible7 _ [18, 20, 5, 32, 29, 34, 26, 23, 22, 35] (by decide +kernel)
def stocks : List (List Nat) := [stock0, stock1, stock2, stock3, stock4, stock5, stock6, stock7, stock8, stock9, stock10, stock11, stock12, stock13, stock14, stock15, stock16, stock17, stock18, stock19, stock20, stock21, stock22, stock23, stock24, stock25, stock26, stock27, stock28, stock29, stock30, stock31, stock32, stock33, stock34, stock35, stock36, stock37, stock38, stock39, stock40, stock41, stock42, stock43, stock44, stock45, stock46, stock47, stock48, stock49, stock50, stock51, stock52, stock53, stock54, stock55, stock56, stock57, stock58, stock59, stock60, stock61, stock62, stock63]
theorem no_tree {s : List Nat} (hs : s ∈ stocks) : ¬ Tree (s : Bag) goal := by
  simp only [stocks,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact impossible_stock0
  · exact impossible_stock1
  · exact impossible_stock2
  · exact impossible_stock3
  · exact impossible_stock4
  · exact impossible_stock5
  · exact impossible_stock6
  · exact impossible_stock7
  · exact impossible_stock8
  · exact impossible_stock9
  · exact impossible_stock10
  · exact impossible_stock11
  · exact impossible_stock12
  · exact impossible_stock13
  · exact impossible_stock14
  · exact impossible_stock15
  · exact impossible_stock16
  · exact impossible_stock17
  · exact impossible_stock18
  · exact impossible_stock19
  · exact impossible_stock20
  · exact impossible_stock21
  · exact impossible_stock22
  · exact impossible_stock23
  · exact impossible_stock24
  · exact impossible_stock25
  · exact impossible_stock26
  · exact impossible_stock27
  · exact impossible_stock28
  · exact impossible_stock29
  · exact impossible_stock30
  · exact impossible_stock31
  · exact impossible_stock32
  · exact impossible_stock33
  · exact impossible_stock34
  · exact impossible_stock35
  · exact impossible_stock36
  · exact impossible_stock37
  · exact impossible_stock38
  · exact impossible_stock39
  · exact impossible_stock40
  · exact impossible_stock41
  · exact impossible_stock42
  · exact impossible_stock43
  · exact impossible_stock44
  · exact impossible_stock45
  · exact impossible_stock46
  · exact impossible_stock47
  · exact impossible_stock48
  · exact impossible_stock49
  · exact impossible_stock50
  · exact impossible_stock51
  · exact impossible_stock52
  · exact impossible_stock53
  · exact impossible_stock54
  · exact impossible_stock55
  · exact impossible_stock56
  · exact impossible_stock57
  · exact impossible_stock58
  · exact impossible_stock59
  · exact impossible_stock60
  · exact impossible_stock61
  · exact impossible_stock62
  · exact impossible_stock63
end Unit124102.EndpointCertificate
end

namespace Unit124102.MaskFilter
open Unit124102.ForkForm Unit124102.ForkProjection Unit124102.FiniteModel
def negRow (w : Nat) := (2^36-1) ^^^ ((2^36-1) &&& w)
def rows : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,w => rows n w ||| (if w.testBit n then negRow w <<< (36*n) else 0)
theorem neg_bit (w k : Nat) : (negRow w).testBit k = (decide (k<36) && !(w.testBit k)) := by
  simp only [negRow,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  cases decide (k<36) <;> cases w.testBit k <;> rfl
theorem rows_bit (n w p q : Nat) (hq : q < 36) :
    (rows n w).testBit (36*p+q) = (decide (p<n) && pairBit w p q) := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows,Nat.testBit_or,ih]
    by_cases lo : p<n
    · have h : 36*p+q<36*n := by omega
      cases hn : w.testBit n <;> simp [lo,show p<n+1 by omega,h,Nat.not_le.mpr h]
    · by_cases eq : p=n
      · subst p
        cases hn : w.testBit n <;> simp [hn,pairBit,neg_bit,hq]
      · have h : 36*n ≤ 36*p+q := by omega
        have hg : ¬36*p+q-36*n<36 := by omega
        cases hn : w.testBit n <;> simp [lo,show ¬p<n+1 by omega,hn,h,hg,neg_bit]
def rel := rows 36
theorem rel_bit (w i : Nat) : (rel w).testBit i =
    (decide (i/36<36) && pairBit w (i/36) (i % 36)) := by
  have eq := rows_bit 36 w (i/36) (i % 36) (Nat.mod_lt _ (by decide))
  simpa [rel,Nat.div_add_mod] using eq
def cover : List Nat → Nat
  | [] => 0
  | x::xs => rel x ||| cover xs
theorem cover_bit {xs : List Nat} {i : Nat} : (cover xs).testBit i = true ↔
    ∃ v∈xs, (rel v).testBit i = true := by
  induction xs with
  | nil => simp [cover]
  | cons x xs ih => simp [cover,Nat.testBit_or,ih]
def below (a b : Nat) := a &&& b == a
theorem below_iff {a b} : below a b = true ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  simp only [below,beq_iff_eq]
  constructor
  · intro h i hi
    have e := congrArg (fun x : Nat => x.testBit i) h
    simpa [Nat.testBit_and,hi] using e
  · intro h; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
    cases e : a.testBit i <;> simp [e,h]
theorem cover_of_sep {x : Nat} {xs : List Nat} (h : Sep x (xs : Bag)) :
    below (rel x) (cover xs) = true := by
  apply below_iff.mpr
  intro i yes
  rw [rel_bit,Bool.and_eq_true] at yes
  obtain ⟨v,hv,hd⟩ := h _ _ (by simpa [pairBit,distinguishes] using yes.2)
  exact cover_bit.mpr ⟨v,by simpa using hv,by simp [rel_bit,yes.1,pairBit,hd.1,hd.2]⟩
theorem cover_add (xs ys : List Nat) : cover (xs++ys) = cover xs ||| cover ys := by
  induction xs with
  | nil => simp [cover]
  | cons x xs ih => simp [cover,ih,Nat.or_assoc]
def partitions (w t : Nat) (next : List Nat → Bool) :
    List Nat → Nat → Nat → List Nat → Bool
  | [],left,right,kept =>
      below (rel w) left && below (rel t) right && next kept
  | x::xs,left,right,kept =>
    let tail := cover xs
    let wx := rel x
    (below (rel t) (right ||| tail) && partitions w t next xs (wx ||| left) right kept) ||
    (below (rel w) (left ||| tail) && partitions w t next xs left (wx ||| right) (x::kept))
theorem cover_mono {xs ys : List Nat} (h : xs ⊆ ys) {i} (yes : (cover xs).testBit i = true) :
    (cover ys).testBit i = true := by
  obtain ⟨v,hv,hi⟩ := cover_bit.mp yes
  exact cover_bit.mpr ⟨v,h hv,hi⟩
theorem below_extend {a b c d : Nat} (h : below a (b ||| c) = true)
    (e : ∀ i, c.testBit i = true → d.testBit i = true) : below a (b ||| d) = true := by
  apply below_iff.mpr
  intro i ha
  have z := below_iff.mp h i ha
  rw [Nat.testBit_or,Bool.or_eq_true] at z ⊢
  exact z.imp_right (e i)
def taken : List Nat → Nat → List Nat
  | [],_ => []
  | x::xs,m => if m.testBit 0 then x::taken xs (m>>>1) else taken xs (m>>>1)
theorem taken_eq (xs : List Nat) (m : Nat) : (taken xs m : Bag) = IndexedFork.select xs m := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => cases h : m.testBit 0 <;> simp [taken,IndexedFork.select,h,←Multiset.cons_coe,ih]
theorem taken_sub (xs : List Nat) (m : Nat) : taken xs m ⊆ xs := by
  induction xs generalizing m with
  | nil => simp [taken]
  | cons x xs ih =>
    cases h : m.testBit 0 <;> simp only [taken,h,ite_true,Bool.false_eq_true,ite_false]
    · intro v hv; exact List.mem_cons_of_mem _ (ih _ hv)
    · exact List.cons_subset_cons _ (ih _)
theorem rest_sub (xs : List Nat) (m : Nat) : IndexedFork.rest xs m ⊆ xs := by
  induction xs generalizing m with
  | nil => simp [IndexedFork.rest]
  | cons x xs ih =>
    cases h : m.testBit 0 <;> simp only [IndexedFork.rest,h,ite_true,Bool.false_eq_true,ite_false]
    · exact List.cons_subset_cons _ (ih _)
    · intro v hv; exact List.mem_cons_of_mem _ (ih _ hv)
theorem partitions_complete {w t next} (xs : List Nat) (m left right : Nat) (kept : List Nat)
    (a : below (rel w) (left ||| cover (taken xs m)) = true)
    (b : below (rel t) (right ||| cover (IndexedFork.rest xs m)) = true)
    (ok : ∀ ys : List Nat, (ys : Bag) = (kept : Bag)+(IndexedFork.rest xs m : Bag) → next ys = true) :
    partitions w t next xs left right kept = true := by
  induction xs generalizing m left right kept with
  | nil => simp [partitions,taken,IndexedFork.rest,cover] at a b ok ⊢;exact ⟨⟨a,b⟩,ok _ (List.Perm.refl _)⟩
  | cons x xs ih =>
    rw [partitions,Bool.or_eq_true]
    cases low : m.testBit 0
    · right
      simp only [taken,IndexedFork.rest,low,ite_true,Bool.false_eq_true,ite_false,cover] at a b ok
      apply Bool.and_eq_true_iff.mpr
      refine ⟨below_extend a (fun _ => cover_mono (taken_sub _ _)),?_⟩
      apply ih (m>>>1) left (rel x ||| right) (x::kept) a
      · simpa [Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using b
      · intro ys h; apply ok;simpa only [←Multiset.cons_coe,Multiset.cons_add,Multiset.add_cons] using h
    · left
      simp only [taken,IndexedFork.rest,low,ite_true,Bool.false_eq_true,ite_false,cover] at a b ok
      apply Bool.and_eq_true_iff.mpr
      refine ⟨below_extend b (fun _ => cover_mono (rest_sub _ _)),?_⟩
      apply ih (m>>>1) (rel x ||| left) right kept _ b ok
      simpa [Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using a
theorem possible_step {w t fs next} {xs : List Nat} (h : Grouped t (w::fs) (xs : Bag))
    (kids : ∀ ys : List Nat, Grouped t fs ((w::w::ys : List Nat) : Bag) → next ys = true) :
    partitions w t next xs 0 (rel w) [] = true := by
  generalize eq : (xs : Bag) = s at h
  cases h with
  | @split fs part remain w tr g =>
    obtain ⟨m,_,hm,hr⟩ := IndexedFork.choose_indices eq
    apply partitions_complete xs m
    · simp only [Nat.zero_or]
      apply cover_of_sep
      rw [taken_eq,hm]
      exact fun _ _ d => tree_leaf tr d
    · change below (rel t) (cover (w :: IndexedFork.rest xs m)) = true
      apply cover_of_sep
      rw [←Multiset.cons_coe,hr]
      intro p q d; obtain ⟨v,hv,ok⟩ := CopyCertificate.grouped_sep g p q d
      exact ⟨v,by simpa using hv,ok⟩
    · intro ys hy
      apply kids
      simp only [←Multiset.cons_coe]
      simpa [hr] using (show Grouped t fs (w ::ₘ w ::ₘ (ys:Bag)) from (by
        have e : (ys : Bag)=remain := by simpa [hr] using hy
        simpa [e] using g))
end Unit124102.MaskFilter

namespace Unit124102.MaskGraph
open Unit124102.ForkProjection Unit124102.FiniteModel Unit124102.ForkForm Unit124102.MaskFilter
structure Step where
  raw : Nat
  code : Nat
  tailCover : Nat
def prepare : List Nat → List Step
  | [] => []
  | x::xs => ⟨x,rel x,cover xs⟩ :: prepare xs
def walk (a b : Nat) (next : List Nat → Bool) : List Step → Nat → Nat → List Nat → Bool
  | [],left,right,kept => below a left && below b right && next kept
  | x::xs,left,right,kept =>
      (below b (right ||| x.tailCover) && walk a b next xs (x.code ||| left) right kept) ||
      (below a (left ||| x.tailCover) && walk a b next xs left (x.code ||| right) (x.raw :: kept))
theorem walk_eq (xs : List Nat) (w t : Nat) (next : List Nat → Bool) (left right : Nat) (kept : List Nat) :
    walk (rel w) (rel t) next (prepare xs) left right kept = partitions w t next xs left right kept := by
  induction xs generalizing left right kept with
  | nil => rfl
  | cons x xs ih => simp only [prepare,walk,partitions,ih]
def rawChoices (a : Nat) := [a, a ||| 64, a ||| 1073741824, a ||| 1073741888]
def observed : Nat := (2^36-1) ^^^ ((2^6) ||| (2^30))
theorem choice_mem {w : Nat} (small : w < 2^36) : w ∈ rawChoices (w &&& observed) := by
  have e : (w &&& observed) ||| ((if w.testBit 6 then 2^6 else 0) |||
      (if w.testBit 30 then 2^30 else 0)) = w := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or,Nat.testBit_and]
    by_cases a : i=6
    · subst i; cases h : w.testBit 6 <;> cases j : w.testBit 30 <;> simp [h,j] <;> decide
    by_cases b : i=30
    · subst i; cases h : w.testBit 6 <;> cases j : w.testBit 30 <;> simp [h,j] <;> decide
    have z : ((2:Nat)^6).testBit i = false := by rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm a)
    have y : ((2:Nat)^30).testBit i = false := by rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm b)
    by_cases lo : i<36
    · cases h : w.testBit 6 <;> cases j : w.testBit 30 <;>
        simp only [observed,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,lo,h,j,z,y,ite_true,ite_false,Bool.false_eq_true,decide_true,Nat.zero_testBit] <;> cases w.testBit i <;> rfl
    · have high : w.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega)))
      cases h : w.testBit 6 <;> cases j : w.testBit 30 <;> simp only [h,j,high,Nat.testBit_or,z,y,ite_true,ite_false,Bool.false_eq_true,Nat.zero_testBit] <;> rfl
  cases h : w.testBit 6 <;> cases j : w.testBit 30 <;> simp only [h,j,ite_true,Bool.false_eq_true,ite_false] at e
  all_goals first
    | exact List.mem_cons.mpr (Or.inl (by simpa using e.symm))
    | exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (by simpa using e.symm))))
    | exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (by simpa using e.symm))))))
    | exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (by simpa using e.symm)))))))
theorem tree_bound {part w} (tr : Tree part w) (good : ∀ x∈part, x<2^36) : w<2^36 := by
  induction tr with
  | leaf x => exact good x (by simp)
  | @merge A B a b op _ _ _ ia ib =>
    have ha := ia (fun v h => good _ (Multiset.mem_add.mpr (Or.inl h)))
    have hb := ib (fun v h => good _ (Multiset.mem_add.mpr (Or.inr h)))
    cases op
    · exact Nat.or_lt_two_pow ha hb
    · exact Nat.and_lt_two_pow _ hb
theorem head_bound {t w fs} {xs : List Nat} (g : Grouped t (w::fs) (xs : Bag))
    (bound : xs.all (· < 2^36) = true) : w < 2^36 := by
  generalize hs : (xs : Bag)=s at g
  cases g with
  | @split _ part rest _ tr _ =>
    apply tree_bound tr
    intro x hx; apply of_decide_eq_true (List.all_eq_true.mp bound x _)
    have mem : x∈part+rest := Multiset.mem_add.mpr (Or.inl hx)
    simpa only [←hs,Multiset.mem_coe] using mem
private theorem insPerm (a : Nat) (xs : List Nat) : (ins a xs).Perm (a::xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : a≤x
    · simp [ins,h]
    · simpa only [ins,ite_eq_right h] using (ih.cons x).trans (List.Perm.swap a x xs)
theorem sortPerm (xs : List Nat) : (sort xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (insPerm x _).trans (ih.cons x)
def edgeTest (t a : Nat) (xs : List Nat) (permitted : List Nat → Bool) :=
  let prepared := prepare xs
  let rt := rel t
  (rawChoices a).any fun w =>
    let rw := rel w
    walk rw rt (fun ys => !(permitted (sort (w::w::ys)))) prepared 0 rw []
theorem edge_sound {t w fs} {xs : List Nat} {allow : List Nat → Bool}
    (g : Grouped t (w::fs) (xs : Bag)) (bound : xs.all (· < 2^36) = true)
    (test : edgeTest t (w &&& observed) xs allow = false) :
    ∃ ys : List Nat, allow ys = true ∧ Grouped t fs (ys : Bag) := by
  by_contra! no
  have step := possible_step g (next:=fun ys => !(allow (sort (w::w::ys)))) (by
    intro ys h; rw [Bool.not_eq_true']
    cases a : allow (sort (w::w::ys))
    · rfl
    · exact False.elim ((no _ a) (by
        have p : (sort (w::w::ys)).Perm (w::w::ys) := sortPerm _
        have eq : ((sort (w::w::ys) : List Nat) : Bag) = ((w::w::ys : List Nat) : Bag) := Quot.sound p
        simpa only [eq] using h)))
  have banned := List.any_eq_false.mp test w (choice_mem (head_bound g bound))
  rw [walk_eq] at banned
  simp_all
structure Edge where
  source : Nat
  label : Nat
  dest : List Nat
  deriving Inhabited
def permits (pool : Nat → List Nat) (e : Edge) (xs : List Nat) :=
  e.dest.any (fun j => xs == pool j)
def clean (t : Nat) (pool : Nat → List Nat) (e : Edge) :=
  (pool e.source).all (· < 2^36) && !(edgeTest t e.label (pool e.source) (permits pool e))
def refuted (endTest : Nat → Bool) (lookup : Nat → Nat → Edge) :
    List Nat → Nat → Bool
  | [],i => endTest i
  | a::fs,i =>
    let e := lookup i a
    e.source == i && e.label == a && e.dest.all (refuted endTest lookup fs)
theorem refuted_sound {t : Nat} {pool : Nat → List Nat} {endTest : Nat → Bool}
    {lookup : Nat → Nat → Edge}
    (terminal : ∀ i, endTest i=true → ¬Tree (pool i : Bag) t)
    (verified : ∀ i a, clean t pool (lookup i a) = true)
    {fs : List Nat} {i : Nat} (check : refuted endTest lookup (fs.map (· &&& observed)) i = true) :
    ¬Grouped t fs (pool i : Bag) := by
  induction fs generalizing i with
  | nil =>
    intro h;cases h with
    | finish tr => exact terminal i check tr
  | cons w fs ih =>
    intro g
    let e := lookup i (w &&& observed)
    have hit : (e.source == i && e.label == (w &&& observed) && e.dest.all (refuted endTest lookup (fs.map (· &&& observed)))) = true := check
    simp only [Bool.and_eq_true,beq_iff_eq] at hit
    have ok := verified i (w &&& observed)
    change clean t pool e = true at ok
    simp only [clean,hit.1.1,hit.1.2,Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨ys,py,rest⟩ := edge_sound g ok.1 ok.2
    obtain ⟨j,hj,hy⟩ := List.any_eq_true.mp py
    have h : ys=pool j := beq_iff_eq.mp hy
    exact ih (i:=j) (List.all_eq_true.mp hit.2 j hj) (h ▸ rest)
end Unit124102.MaskGraph

namespace Unit124102.LastEndgame
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.ForkProjection Unit124102.MaskFilter Unit124102.MaskGraph
open Unit124102.TreeWeight Unit124102.Conflict
def key (xs : List Nat) : Nat := xs.foldl (fun a v => (a*17+v) % 65521) 0
def lookup : Nat → Nat
  | 887 => 7890150090
  | 1057 => 13272478797
  | 1152 => 7940481738
  | 1290 => 13272478797
  | 1321 => 11163267783
  | 2334 => 11163267783
  | 2524 => 3426607232
  | 2990 => 11163267783
  | 4491 => 7940481738
  | 5393 => 5573042304
  | 5593 => 12939298688
  | 5607 => 11163267783
  | 5692 => 11163267783
  | 6114 => 5573042304
  | 6177 => 7940481738
  | 6258 => 3426607232
  | 6837 => 11163267783
  | 6941 => 11163267783
  | 7039 => 13222147149
  | 7081 => 11163267783
  | 8077 => 17605719117
  | 8368 => 3426607232
  | 8810 => 3426607232
  | 8882 => 3426607232
  | 9126 => 11163267783
  | 9136 => 11163267783
  | 9668 => 24064951508
  | 9724 => 11163267783
  | 10352 => 7940481738
  | 10439 => 7940481738
  | 10562 => 7940481738
  | 10868 => 11163267783
  | 11529 => 12939298688
  | 11881 => 11163267783
  | 11911 => 3426607232
  | 12434 => 11163267783
  | 12496 => 7940481738
  | 12907 => 13004043341
  | 12953 => 17605719117
  | 13398 => 12939298688
  | 13868 => 12939298688
  | 14133 => 12939298688
  | 14599 => 11163267783
  | 15143 => 13054387280
  | 15235 => 11163267783
  | 15321 => 11163267783
  | 16326 => 3426607232
  | 16654 => 3426607232
  | 16834 => 3426607232
  | 16908 => 3426607232
  | 17113 => 3426607232
  | 17252 => 7940481738
  | 17377 => 3426607232
  | 17489 => 5573042304
  | 17621 => 13272478797
  | 17692 => 7940481738
  | 17709 => 7940481738
  | 17801 => 13373154384
  | 18269 => 11163267783
  | 18413 => 13004043341
  | 18531 => 7940481738
  | 19903 => 7940743882
  | 19915 => 3426607232
  | 19983 => 11163267783
  | 20101 => 11163267783
  | 21077 => 7940743882
  | 21377 => 11163267783
  | 21832 => 7940481738
  | 23692 => 7940481738
  | 23746 => 3426607232
  | 24734 => 7940481738
  | 24821 => 3426607232
  | 25020 => 7940481738
  | 25544 => 12939298688
  | 25824 => 13222147149
  | 26314 => 21525829589
  | 26499 => 3426607232
  | 26754 => 11163267783
  | 27059 => 11163267783
  | 27228 => 12939298688
  | 28020 => 11163267783
  | 28225 => 11163267783
  | 28277 => 11163267783
  | 28620 => 11163267783
  | 28831 => 5573042304
  | 29023 => 11163267783
  | 29290 => 11163267783
  | 30010 => 7940481738
  | 30263 => 11163267783
  | 31020 => 7940481738
  | 31119 => 11163267783
  | 31259 => 12939298688
  | 31527 => 5573042304
  | 31554 => 13004043341
  | 32019 => 5573042304
  | 32269 => 17605719117
  | 32494 => 7940481738
  | 32539 => 7940481738
  | 32765 => 11163267783
  | 33361 => 3426607232
  | 33781 => 3426607232
  | 33928 => 84555660
  | 34458 => 11163267783
  | 34994 => 3426607232
  | 35626 => 12939298688
  | 35723 => 12939298688
  | 36048 => 11163267783
  | 36079 => 7940481738
  | 36352 => 11163267783
  | 36654 => 11163267783
  | 37294 => 7940481738
  | 37324 => 3426607232
  | 37406 => 11163267783
  | 37412 => 13054387280
  | 37518 => 11163267783
  | 37831 => 28253484825
  | 38115 => 22601401556
  | 38485 => 11163267783
  | 39401 => 28253484825
  | 39614 => 11163267783
  | 39758 => 12939298688
  | 39857 => 12939298688
  | 39894 => 3426607232
  | 39901 => 5574615168
  | 40185 => 13373154384
  | 41093 => 13004043341
  | 41173 => 7940481738
  | 41260 => 11163267783
  | 41830 => 3426607232
  | 42584 => 7940481738
  | 42632 => 3426607232
  | 43577 => 11163267783
  | 43682 => 7940481738
  | 43826 => 13054387280
  | 43878 => 11163267783
  | 44494 => 3426607232
  | 44986 => 11163267783
  | 45125 => 12939298688
  | 45356 => 12939298688
  | 45412 => 31341545242
  | 45517 => 3426607232
  | 45785 => 11163267783
  | 46058 => 11163267783
  | 47267 => 12939298688
  | 47701 => 11163267783
  | 48458 => 11163267783
  | 48668 => 12939298688
  | 49071 => 3426607232
  | 49355 => 28001842973
  | 49376 => 11163267783
  | 49534 => 13004043341
  | 49800 => 11163267783
  | 50194 => 11163267783
  | 50234 => 3426607232
  | 50372 => 3426607232
  | 50476 => 3426607232
  | 50670 => 11163267783
  | 50925 => 31341545242
  | 50982 => 3426607232
  | 51160 => 7940481738
  | 51678 => 13322822736
  | 52072 => 11163267783
  | 52373 => 11163267783
  | 52557 => 12939298688
  | 52567 => 7940481738
  | 52656 => 7940481738
  | 53090 => 28253484825
  | 53239 => 3426607232
  | 54010 => 13222147149
  | 54280 => 11163267783
  | 54703 => 7890150090
  | 55506 => 11163267783
  | 55838 => 22601401556
  | 56023 => 11163267783
  | 56272 => 3426607232
  | 56361 => 7940481738
  | 56659 => 11163267783
  | 56861 => 11163267783
  | 56942 => 3426607232
  | 57126 => 24064952276
  | 57248 => 11163267783
  | 57256 => 21525828821
  | 57625 => 7940481738
  | 57626 => 11163267783
  | 57894 => 11163267783
  | 57909 => 13272478797
  | 58149 => 11163267783
  | 58639 => 11163267783
  | 58899 => 7940743882
  | 58998 => 21525829589
  | 59221 => 3426607232
  | 59453 => 3426607232
  | 59539 => 5573042304
  | 59877 => 11163267783
  | 60011 => 24064952276
  | 60023 => 3426607232
  | 60506 => 11163267783
  | 60612 => 11163267783
  | 61102 => 13322822736
  | 61112 => 11163267783
  | 61873 => 24064951508
  | 62221 => 21525828821
  | 62359 => 11163267783
  | 62619 => 12939298688
  | 62896 => 11163267783
  | 63643 => 12939298688
  | 64034 => 3426607232
  | 64497 => 7940743882
  | 65394 => 3426607232
  | 65480 => 11163267783
  | _ => 0
def points (xs : List Nat) : List Nat :=
  let n := lookup (key xs)
  [n % 64,(n>>>6)%64,(n>>>12)%64,(n>>>18)%64,(n>>>24)%64,(n>>>30)%64]
def cheap (xs : List Nat) :=
  let m := measured (points xs)
  decide ((xs.map m).sum < m goal)
def rejected (xs : List Nat) := cheap xs || EndpointCertificate.stocks.contains xs
theorem noTree {xs : List Nat} (ok : rejected xs = true) : ¬ Tree (xs : Bag) goal := by
  simp only [rejected,Bool.or_eq_true] at ok
  rcases ok with six | hard
  · intro tree
    have valid := tree_weight tree (measured (points xs)) (by
      intro op a b
      have both := weight_gate (BitVec.ofNat 6 (Unit124102.Packed.sample (points xs) a))
        (BitVec.ofNat 6 (Unit124102.Packed.sample (points xs) b))
      unfold measured; rw [Unit124102.Packed.sample_bin]; cases op <;> simp [bin,both.1,both.2])
    exact (Nat.not_lt_of_ge (by simpa using valid)) (of_decide_eq_true six)
  · exact EndpointCertificate.no_tree (List.contains_iff_mem.mp hard)
def test (xs : List Nat) (w : Nat) :=
  let reach := rel w
  !(walk reach (rel goal) (fun ys => !(rejected (sort (w::w::ys)))) (prepare xs) 0 reach [])
theorem test_sound {xs : List Nat} {w : Nat} (ok : test xs w = true) : ¬ Grouped goal [w] (xs : Bag) := by
  intro g
  have claimed := possible_step g (next := fun ys => !(rejected (sort (w::w::ys)))) (by
    intro ys run
    cases run with
    | finish tr =>
      cases h : rejected (sort (w::w::ys))
      · rfl
      · have eq : ((sort (w::w::ys) : List Nat) : Bag) = ((w::w::ys : List Nat) : Bag) :=
          Quot.sound (sortPerm _)
        exact False.elim ((noTree h) (eq ▸ tr)))
  simp only [test,walk_eq,Bool.not_eq_true'] at ok
  simp_all
def palette : Array Nat := #[63,1215,4032,4095,258048,258111,16515072,68157503,68158655,1056964608,1090785345,2181570690,2197561474,2197561535,2197565571,3288084675,4363141380,4363141439,4363142591,4363145215,4363383103,6559654335,8726282760,9649029640,17452565520,18241094672,18241094719,18241098769,18243191832,19315102801,20400907410,22537127231,26833159704,34905131040,34905133024,34905258016]
def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,code => if code=0 then [] else palette.getD ((code % 64)-1) 0 :: unpack n (code>>>6)
def parentCodes : Array (Nat × Nat) := #[
  (0x2269a5d130b1c50c1041,0xd),
  (0x2265744d34b2850c1041,0x1a),
  (0x8995d130c2ca1c7143041,0x1a),
  (0x2269a5d130b1c7143041,0x34c),
  (0x2269a5d130b287143041,0xd),
  (0x2265744d34b287143041,0x1a),
  (0x2269a5d130c2c7143041,0x347),
  (0x2269a69744c2c7143041,0xd),
  (0x2289a69744c2c7143041,0xd),
  (0x8a185a44c2c7143041,0xd),
  (0x89e79a5d1307143041,0x0),
  (0x2265744d34b28a143041,0x1a),
  (0x2265744d34c2ca143041,0x1a),
  (0x2265744d34d2ca143041,0x1a),
  (0x228995d134d2ca143041,0x1a),
  (0x8995d141034a143041,0x0),
  (0x89a69744d34b143041,0x248e285f6da55448e346101),
  (0x89961844d34b143041,0x0),
  (0x92469a5d130b1c3041,0xd),
  (0x92465744d34b283041,0x1a),
  (0x8e369a5d130b1c5041,0xd),
  (0x8e365744d34b285041,0x695),
  (0x2269a5d130c2c71c50c1,0x481),
  (0x89b6da5d130b1c50c1,0xd),
  (0x89a69749230b1c50c1,0xd),
  (0x89a69744d34b1c50c1,0x481),
  (0x89a69744d34b2850c1,0x481),
  (0x8995d248d34b2850c1,0x1a),
  (0x8995d138e34b2850c1,0x75a),
  (0x89a69744d34c2c50c1,0x481),
  (0x89a69744d34d2c50c1,0x481),
  (0x89a69a5d134d2c50c1,0x481),
  (0x8a269a5d134d2c50c1,0x481),
  (0x2286169134d2c50c1,0x481),
  (0x227df69744d2c50c1,0x4d2248081),
  (0x89a69744c2c71860c1,0x3cd),
  (0x8995d134d2ca1860c1,0x71a),
  (0x89c71744c1c60c1,0xd),
  (0x8995d13cf2860c1,0x1a),
  (0x2269a5d554c2c70c1,0x3cd),
  (0x2271c5d53070c1,0xd),
  (0x2265755534d2ca0c1,0x2371a),
  (0x2265754f3ca0c1,0x1a),
  (0x2491a69744d34b0c1,0x1),
  (0x89a69744c2c7144101,0xd),
  (0x8995d134d2ca144101,0x1a),
  (0x2269a5d450c2c7141,0xd),
  (0x2265751434d2ca141,0x1a),
  (0x238da69744d34b141,0x1),
  (0x238d95d554c2ca1c1,0xd),
  (0x2265749230c2ca1c7143,0x1a),
  (0x89a69749230b1c7143,0x34c),
  (0x89a69749230b287143,0xd),
  (0x8995d248d34b287143,0x1a),
  (0x89a69749230c2c7143,0x347),
  (0x89a69749248c2c7143,0xd),
  (0x89a69a5d248c2c7143,0xd),
  (0x8a269a5d248c2c7143,0xd),
  (0x2286169248c2c7143,0xd),
  (0x2282069748c2c7143,0xd),
  (0x2279e697492307143,0x0),
  (0x8995d248d34b28a143,0x1a),
  (0x8995d248d34c2ca143,0x1a),
  (0x8995d248d34d2ca143,0x1a),
  (0x8995d249234d2ca143,0x1a),
  (0x8a265749234d2ca143,0x1a),
  (0x2265759648d2ca143,0x75a),
  (0x2265749241034a143,0x0),
  (0x2269a5d248d34b143,0x8a181f69655448d),
  (0x2265861248d34b143,0x0),
  (0x2269a5d555230b1c3,0x3cd),
  (0x2271c5d548c1c3,0xd),
  (0x2265755548d34b283,0x71a),
  (0x226575523cf283,0x1a),
  (0x2269a5d451230b1c5,0xd),
  (0x2265751448d34b285,0x1a)]
def lastPool (i : Nat) : List Nat := unpack 15 (parentCodes.getD i (0,0)).1
def lastLabels (i : Nat) : List Nat := unpack 15 (parentCodes.getD i (0,0)).2
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem checks (i : Fin 76) : (lastLabels i.val).all (test (lastPool i.val)) = true := by
  fin_cases i <;> decide +kernel
theorem lastLabelNoTree {i w : Nat} (hi : i < 76) (hw : w ∈ lastLabels i) :
    ¬ Grouped goal [w] (lastPool i : Bag) :=
  test_sound (List.all_eq_true.mp (checks ⟨i,hi⟩) w hw)
end Unit124102.LastEndgame

namespace Unit124102.TinySAT
structure Lit where
  key : Nat
  sense : Bool
  deriving DecidableEq, Repr
abbrev Clause := List Lit
abbrev Val := Nat → Bool
def Holds (f : Val) (c : Clause) := ∃ l ∈ c, f l.key = l.sense
structure Partial where
  yes : Nat
  no : Nat
  deriving DecidableEq, BEq
def Matches (f : Val) (s : Partial) := ∀ i,
  (s.yes.testBit i = true → f i=true) ∧ (s.no.testBit i = true → f i=false)
def Partial.onSide (s : Partial) (sense : Bool) := if sense then s.yes else s.no
theorem side {f s} (m : Matches f s) {b : Bool} {i} (h : (s.onSide b).testBit i = true) : f i=b := by
  cases b
  · exact (m i).2 h
  · exact (m i).1 h
def Partial.mark (s : Partial) (l : Lit) : Partial :=
  if l.sense then ⟨s.yes ||| 2^l.key,s.no⟩ else ⟨s.yes,s.no ||| 2^l.key⟩
theorem mark_ok {f s l} (m : Matches f s) (h : f l.key=l.sense) : Matches f (s.mark l) := by
  intro i
  cases b : l.sense <;> simp only [Partial.mark,b,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_or,
    Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  · constructor
    · exact (m i).1
    · rintro (old|eq)
      · exact (m i).2 old
      · subst i;exact h.trans b
  · constructor
    · rintro (old|eq)
      · exact (m i).1 old
      · subst i;exact h.trans b
    · exact (m i).2
inductive Need where | clash | unit (l : Lit) | free
def examine (s : Partial) : Clause → Need
  | [] => .clash
  | l::ls =>
    if (s.onSide l.sense).testBit l.key then .free
    else if (s.onSide (!l.sense)).testBit l.key then examine s ls
    else match examine s ls with
         | .clash => .unit l
         | _ => .free
def Need.good (f : Val) : Need → Prop
  | .clash => False
  | .unit l => f l.key=l.sense
  | .free => True
theorem examine_good {s f} (m : Matches f s) (clause : Clause) (h : Holds f clause) :
    (examine s clause).good f := by
  induction clause with
  | nil => simpa [Holds] using h
  | cons l ls ih =>
    rw [examine]
    split
    · trivial
    · split
      · rename_i off
        apply ih
        obtain ⟨v,hv,yes⟩ := h
        rcases List.mem_cons.mp hv with rfl|mem
        · have bad := (side m off).symm.trans yes
          cases v.sense <;> simp_all
        · exact ⟨v,mem,yes⟩
      · cases tail : examine s ls with
        | free => trivial
        | unit z => trivial
        | clash =>
          obtain ⟨v,hv,yes⟩ := h
          rcases List.mem_cons.mp hv with eq|mem
          · exact eq ▸ yes
          · have impossible := ih ⟨v,mem,yes⟩
            rw [tail] at impossible
            exact False.elim impossible
def sweep : List Clause → Partial → Option Partial
  | [],s => some s
  | c::cs,s => match examine s c with
    | .clash => none
    | .free => sweep cs s
    | .unit l => sweep cs (s.mark l)
theorem sweep_sound {f} (cs : List Clause) (hs : ∀c∈cs,Holds f c) (s : Partial) (m : Matches f s) :
    ∃r, sweep cs s=some r ∧ Matches f r := by
  induction cs generalizing s with
  | nil => exact ⟨s,rfl,m⟩
  | cons c cs ih =>
    have hv := examine_good m c (hs c (by simp))
    have more := ih (fun a h => hs a (by simp [h]))
    cases flag : examine s c with
    | clash => rw [flag] at hv;exact False.elim hv
    | free => simpa [sweep,flag] using more s m
    | unit l =>
      rw [flag] at hv
      simpa [sweep,flag] using more _ (mark_ok m hv)
def saturate (cs : List Clause) : Nat → Partial → Option Partial
  | 0,s => some s
  | n+1,s => match sweep cs s with
    | none => none
    | some r => if r==s then some r else saturate cs n r
theorem saturate_sound {f} (cs : List Clause) (hs : ∀c∈cs,Holds f c) (n : Nat) (s : Partial) (m : Matches f s) :
    ∃r, saturate cs n s=some r ∧ Matches f r := by
  induction n generalizing s with
  | zero => exact ⟨s,rfl,m⟩
  | succ n ih =>
    obtain ⟨r,hr,ok⟩ := sweep_sound cs hs s m
    by_cases eq : (r==s)=true
    · exact ⟨r,by simp [saturate,hr,eq],ok⟩
    · simpa [saturate,hr,eq] using ih r ok
inductive Hints where | leaf | split (key : Nat) (no yes : Hints)
def reject (cs : List Clause) (fuel : Nat) : Hints → Partial → Bool
  | .leaf,s => (saturate cs fuel s).isNone
  | .split k n y,s => match saturate cs fuel s with
    | none => true
    | some r => reject cs fuel n (r.mark ⟨k,false⟩) && reject cs fuel y (r.mark ⟨k,true⟩)
theorem reject_sound {f} (cs : List Clause) (hs : ∀c∈cs,Holds f c) (fuel) (h : Hints)
    (s : Partial) (m : Matches f s) : reject cs fuel h s = false := by
  induction h generalizing s with
  | leaf => obtain ⟨r,hr,ok⟩ := saturate_sound cs hs fuel s m; simp [reject,hr]
  | split k n y ni yi =>
    obtain ⟨r,hr,ok⟩ := saturate_sound cs hs fuel s m
    cases a : f k with
    | false => simp [reject,hr,ni _ (mark_ok ok (l:=⟨k,false⟩) a)]
    | true => simp [reject,hr,yi _ (mark_ok ok (l:=⟨k,true⟩) a)]
theorem unsat {f} (cs : List Clause) (hs : ∀c∈cs,Holds f c) (fuel) (h : Hints)
    (yes : reject cs fuel h ⟨0,0⟩ = true) : False := by
  have no := reject_sound cs hs fuel h ⟨0,0⟩ (by intro i;simp)
  rw [yes] at no
  contradiction
end Unit124102.TinySAT

namespace Unit124102.LastSem
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.ForkProjection Unit124102.IndexedFork
open Unit124102.OneFork Unit124102.TinySAT
def partList (b : Bool) : List Nat → Nat → List Nat
  | [],_ => []
  | x::xs,m => if m.testBit 0=b then x::partList b xs (m>>>1) else partList b xs (m>>>1)
theorem part_select (xs : List Nat) (m : Nat) :
    ((partList true xs m : List Nat) : Bag) = select xs m := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => cases h : m.testBit 0 <;> simp [partList,select,h,←Multiset.cons_coe,ih]
theorem part_rest (xs : List Nat) (m : Nat) : partList false xs m = rest xs m := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => cases h : m.testBit 0 <;> simp [partList,rest,h,ih]
theorem part_occ {b xs m x} : x ∈ partList b xs m ↔ ∃i<xs.length,
    xs.getD i 0=x ∧ m.testBit i=b := by
  induction xs generalizing m with
  | nil => simp [partList]
  | cons a xs ih =>
    constructor
    · intro mem
      have tail : x=a ∧ m.testBit 0=b ∨ x∈partList b xs (m>>>1) := by
        by_cases z : m.testBit 0=b
        · rw [partList,if_pos z,List.mem_cons] at mem;tauto
        · rw [partList,if_neg z] at mem;exact Or.inr mem
      rcases tail with ⟨rfl,low⟩ | later
      · exact ⟨0,by simp,by simp,low⟩
      · obtain ⟨i,hi,eq,bit⟩ := ih.mp later
        exact ⟨i+1,by simpa using hi,by simpa using eq,by simpa [Nat.testBit_shiftRight,Nat.add_comm] using bit⟩
    · rintro ⟨i,hi,eq,bit⟩
      cases i with
      | zero => simpa [partList,bit] using (show x=a ∨ x∈partList b xs (m>>>1) by left;simpa using eq.symm)
      | succ i =>
        have later : x∈partList b xs (m>>>1) := ih.mpr ⟨i,by simpa using hi,by simpa using eq,by simpa [Nat.testBit_shiftRight,Nat.add_comm] using bit⟩
        by_cases low : m.testBit 0=b
        · rw [partList,if_pos low];exact List.mem_cons_of_mem _ later
        · rw [partList,if_neg low];exact later
structure Marked (t : Nat) (xs : List Nat) (w : Nat) where
  base : Last t xs
  mask : Nat
  which : base.wire=w
  selected : (partList true xs mask : Bag)=base.part
  others : (partList false xs mask : Bag)=base.rest
theorem mark_run {t w} {xs : List Nat} (run : Grouped t [w] (xs : Bag)) : Nonempty (Marked t xs w) := by
  generalize eq : (xs : Bag)=stock at run
  cases run with
  | @split fs part remain w first next =>
    cases next with
    | finish final =>
      obtain ⟨m,_,ha,hb⟩ := choose_indices eq
      exact ⟨⟨⟨part,remain,w,eq,first,final⟩,m,rfl,(part_select xs m).trans ha,by simpa [part_rest] using hb⟩⟩
theorem picked {t xs w} (h : Marked t xs w) (b : Bool) {v} :
    v∈(if b then h.base.part else h.base.rest) ↔ ∃i<xs.length, xs.getD i 0=v ∧ h.mask.testBit i=b := by
  cases b
  · rw [if_neg (by decide),← h.others];exact part_occ
  · rw [if_pos rfl,← h.selected];exact part_occ
theorem groupBit {t xs w} (h : Marked t xs w) {i} (hi : i<xs.length) (unique : xs.count (xs.getD i 0)=1) :
    h.mask.testBit i = true ↔ xs.getD i 0 ∈ h.base.part := by
  have occur (b : Bool) (hb : h.mask.testBit i=b) : xs.getD i 0 ∈ (if b then h.base.part else h.base.rest) :=
    (picked h b).mpr ⟨i,hi,rfl,hb⟩
  constructor
  · exact fun q => occur true q
  · intro yes
    cases bit : h.mask.testBit i with
    | true => rfl
    | false =>
      have neg : xs.getD i 0 ∈ h.base.rest := occur false bit
      have posC := Multiset.count_pos.mpr yes
      have negC := Multiset.count_pos.mpr neg
      have eq : (xs : Bag).count (xs.getD i 0)=1 := by simpa using unique
      rw [h.base.split,Multiset.count_add] at eq
      omega
theorem unary_tree {part : Bag} {wire x : Nat} (tr : Tree part wire) (same : ∀y∈part,y=x) :
    part={x} ∧ wire=x := by
  induction tr with
  | leaf a => have h := same a (by simp);simp [h]
  | @merge l r a b op legal la rb il ir =>
    obtain ⟨_,rfl⟩ := il (fun y hy => same y (Multiset.mem_add.mpr (Or.inl hy)))
    obtain ⟨_,hb⟩ := ir (fun y hy => same y (Multiset.mem_add.mpr (Or.inr hy)))
    obtain ⟨strict,_,_,_⟩ := legal
    exfalso;apply strict;cases op <;> simp [bin,hb]
theorem rest_wire {t xs w} (h : Marked t xs w) : ∃i<xs.length,h.mask.testBit i = false := by
  by_contra! neg
  have empty : h.base.rest=0 := by
    by_contra bad
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero bad
    obtain ⟨i,hi,_,bit⟩ := (picked h false).mp hx
    simp_all
  have final := h.base.after
  rw [empty] at final
  obtain ⟨size,_⟩ := unary_tree (x:=h.base.wire) final (by simp)
  have := congrArg Multiset.card size
  simp at this
theorem tree_point {s w} (tr : Tree s w) (p : Nat) : ∃v∈s, v.testBit p=w.testBit p := by
  induction tr with
  | leaf x => exact ⟨_,by simp,rfl⟩
  | @merge l r a b op ok ta tb ia ib =>
    obtain ⟨x,hx,xe⟩ := ia; obtain ⟨y,hy,ye⟩ := ib
    have either : (bin op a b).testBit p=a.testBit p ∨ (bin op a b).testBit p=b.testBit p := by
      cases op <;> cases ha : a.testBit p <;> cases hb : b.testBit p <;> simp [bin,Nat.testBit_and,Nat.testBit_or,ha,hb]
    rcases either with eq|eq
    · exact ⟨x,Multiset.mem_add.mpr (Or.inl hx),xe.trans eq.symm⟩
    · exact ⟨y,Multiset.mem_add.mpr (Or.inr hy),ye.trans eq.symm⟩
end Unit124102.LastSem

namespace Unit124102.Frontier
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.Boundary Unit124102.Digits Unit124102.FastBank
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def keep (w : Nat) := ([(583082034,285884420), (649068586,34494513156), (583009458,286001220)] : List (Nat × Nat)).all (fun pn => (w &&& pn.1 != 0) && (w &&& pn.2 != pn.2))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def rawAt (i : Nat) := (0xe3fe3fe38e3fe38ff8e3fe38e38c3fc3fc30c3fc30ff0c3fc30c30a3fa3fa28a3fa28fe8a3fa28a28a28a3ffe8a28a3fa28a28a28fe8a28a28a2892493ffff92493ffe492493f93f92493f924924924fff924924fe492492493f9249249248a2fff8a28a2fe2fe28a2fe28a28a28bf8a28a28a2fe28a28a28a287f87f86187f861861861fff861861fe186183f83f82083f820fe083f82082082493fca082493f820824920fe0824920ca0824920820824820830824820828824820821824820820822c3f820822c20fe0822c20820822a2082082283f820822820fe0822820820820fff820820fe0fe0820fe0820820c3f820820c20fe0820c20820820a3f828820a20fe8820a20828820a2082082092082282092082182092082082083ffff82083ffe082083fca082083f83f82083f83082083f82282083f82182083f820820820fff820820ff0820820fe2820820fe0820820ca082082083f82082083082082082882082082282082082182082082063f61861853f51453f4fffd34d34ff4d34d34bffd24924bf49249247ffd145147f45145143ffd041043fc1241043fc1049043fc1041043f61041843f51041243f51041043f41241043f41141143f41049043f41043f43f41043043f41041243f410410430411410430410410414410418414410411414410410412610410412410410410c12410410c11410410c10490410c1041041061041841061041041051041241051041141051041041041241041041141141041049041041043041041041841041041241041041141041041033f30c33f2bffca28a2bf28a28a23ffc820823fa0820823f30820a23f30820823f20823f23f20822823f20820a23f20820822823f208228218208228209fc8228209208228208fc822820860822820820820c20821820c20820920c20820820a60820820a23f20820a208fc820a208208208a3f288208a3f208208a0afc8208a0a208208a09208208a08fc8208a08288208a0820820860820820830820a20830820920830820820823f28820823f22820823f20a20823f20920823f20820820afc820820a208208208fe8208208fca208208fc9208208fc820820828820820822820820821820820820a208208209208208208186fc61bf1861861bf17f14517f145fc517f13f10413f12413f50412413f104124114fc4124114104124105104124104fc412410450412410413f12410410410653f104106504fc410650413f10650410410630413f10630410410613f104106104fc410610413f106104104104fc413f10493f18410493f104104906fc4104906104104905104104904fc410490418410490413f10490410410453f104104504fc410450413f10450410410430413f10430410410413ffff10413f58410413f18410413f13f10413f12410413f11410413f10610413f10510413f104104106fc4104106104104104fff104104fe4104104fd4104104fc6104104fc41041045bf10410458410410418410410413f10410412410410411410410410c1041041061041041051041041040fffc30c30ff0c30c30c3fc30c30c30c30c30bffc20820bf0820820a2fd20820a2fc24820a2fc20820a20920820a20830820a20824820a2082082086fc2092086fc208a086fc208208608209208608208a086082083086082082082fc3083082fc20bf082fc20a2082fc2092082fc208a082fc20820828830820828820820824820820822820820821820830821820820820830830820820bf0820820a208208209208208208a08208208308208208207ffc104107f84104107f14104107f04304107f04107f07f04106107f04104307f041041061fc1041061051041061041fc1061041441061041041045fc1041045041051045041049045041041043fc1041043441041043241041043041fc1043041041041fc3041041fc107f041fc1061041fc1043041fc1041041843041041841fc10418410c1041841041041441041041241fc10412410410411410430411410410410c1041041043041041041fe1041041fc9041041fc3041041fc10410410c104104106104104105104104104904104104304104104103ffc000003f80200003f80100003f80008003f80000003f20000803f10000203f10000103f10000003f00200003f00100103f00008003f00003f03f00002003f00000203f00000103f000000020fd0000020fc1000020fc0400020fc000002003f40002003f000020010fc002001003f020010000020001fc002000103f020001000020000fc002000043f02000040002000003f020000000004fc0010004fc0008004fc0001004fc000000413f48000413f000004100fc00041004bf00410048000410003f00410000000403f01000403f00800403f00100403f000004000fd0004000fc8004000fc1004000fc0004000010004000008004000001004000000002fc000000243f000002400fc000240003f00240000000223f000002200fc000220003f00220000000203f000002000fc000200003f002000000001000fc0001000000000fc2000000fc1001000fc0080000fc003f000fc0020000fc0010000fc0008000fc0002000fc0001000fc000000083f08000083f000000802fc000080203f000802000000801fc000080103f000801000000800fc00008000bf00080008000080003f00080000000043f000000400fc000040003f00040000000023f00800023f000000200fc8000200fc000020003f00020000800020000000013f00200013f00100013f000000100fc2000100fc1000100fc0000100002000100001000100000000080000000040fc000004000000003ffff00003f48000003f08000003f03f00003f02000003f01000003f00800003f00200003f00100003f000000002fc000000203f000002000000001fc1000001001000000fff000000fe0000000fd0000000fc8000000fc2000000fc1000000fc00000004bf0000004800000000bf00000008000000003f000000020000000010000000008000000002000000001 >>> (36*i)) % 68719476736
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def codes4At (i : Nat) := (0x194599303b8c725c861141702c06 >>> (109*i)) % 649037107316853453566312041152512
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def fastStock : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,s => if s=0 then [] else rawAt (s % 1024-1) :: fastStock n (s>>>10)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def fastNode (xs : List Nat) (codes : Array Nat) : Node :=
  let ls := xs.eraseDups
  let weights := xs.map (fun x => 16^(ls.idxOf x))
  let es := codes.map (fun c => (Boundary.fromBits weights (c>>>21),rawAt ((c>>>11)%1024)))
  ⟨xs,ls,es,codes.map (· % 2048)⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def stock4 (i : Fin 1) := fastStock 16 (codes4At i.val)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def codes3At (i : Nat) := (0x194599303d0f431c972184505c0b00336cdacc981dc6392e4308a0b80c0067d9f599303b8c725c861140b01800ca2cc981dc639585610c0b8160300194599303b8d4350972181702c0600328b32607718e5f97e2282e0580c006516656d5b3b8c725c4505c0b01800ca2fcbf2607718e4b88a0b8160365194599303b8c725c861141702c06ca2cc981dc6398e4b90c2282e0580d94599303b8c725c862184505c0b01b28b32607718e4b90c2288a0b81603651664c0ee31c972184505c0b01806 >>> (119*i)) % 664613997892457936451903530140172288
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def stock3 (i : Fin 13) := fastStock 16 (codes3At i.val)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def codes2At (i : Nat) := (0xca2cc981f87e1e86392e4308a0b80000651664c104410f431c972184502c0000328b32607a1e8639585610c0b8160000194599303d0f4350d425c8605c0b00000ca2cc981e87a18e5f97e2282e05800006516656d5b3d0f431c971141702c0000328bf2fc981e87a18e4b88a0b8160065194599303d0f431c972184505c0b00328b32607a1e87a18e4b90c2282e0580194599303d0f431cc725c861141702c00ca2cc981e87a18e4b90c4308a0b81600651664c0f43d0c725c861144505c0b00000003aeebb3eb32606392e4308a0300000001dc7719f598ee31c9721845018000034ad2b3eb32607718e4b90c2280c000019b66d664c0ee350d425c8605c0600000cdb36bf2fc981dc6392e2282e030000074dd366d664c0c725c861141701800003a6e9b28b32606392e4308a0b80c0000194599303f0fc31c972184505c0600000ed3b4cdacc7718e4b90c2282e0300000769da651663b8c725c861141701800cdb36cdacc981dc6392e4308a0b80c0066d9b651664c0ee31c972184505c0600336cdacc981dc6398e4b90c2282e030019b66d664c0ee31c97218861141701800cdb36b32607718e4b90c2288a0b80c00651664c0ee31c972184505c110440600000cfb3eb32607718e5615843016030000067d9f599303b8d4350972180b018000033ecfacc981dc6397e5f88a0580c000019f67d7e5f9303b8c725c4502c0600000eabaacfacc9818e4b90c228160300000755d5651664c0c725c861140b0180000328b3260822086392e4308a0580c00001db76d9f598ee31c972184502c0600000edbb6ca2cc7718e4b90c22816030019f67d9f599303b8c725c861140b01800cfb3eca2cc981dc6392e4308a0580c0067d9f599303b8c731c972184502c060033ecfacc981dc6392e4310c22816030019f67d664c0ee31c97218451140b01800ca2cc981dc6392e4308a0e83a0580c00001945995b56cee350d425c1702c0600000ca2fcbf260771a86a12e0b8160300000651664c0ee3aceb3508605c0b0180000328b3260771d67598e4302e0580c0065194599303b8c72b0ac2181702c0600328b32607718e639585610c0b8160300194599303b8c72b0ac2b08605c0b01800ca328b3260771a86a12e4302e0580c00651664c0ee350d4350972181702c0600328b3260771a86a18e4b90c0b8160300194599303b8c72b0ac2188605c0b01800ca2cc981dc6a1a84b90c4302e0580c00001946318c5f9303b8c71141702c0600328ca2cc981dc6397e5f88a0b8160300194599303b8c731cbf2fc4505c0b01800ca2cc981dc6397e5f97e2282e0580c000019464d935f8ee31c971141702c0600328ca2ccadab67718e4b88a0b81603001945995b56d5b3b8c725c4505c0b01800ca328bf2fc981dc6392e2282e0580c006517e5f97e4c0ee31c971141702c0600328b32b6ad9dc6398e4b88a0b81603001945f97e4c0ee31cc725c4505c0b01800ca2cc981dc751d46390c2282e0580c00651664c0ee31cbf2fc861141702c0600328b32607718e561584308a0b8160300194599303b8d4350972184505c0b01800e8ba2ca2cc9818e4b90c2282e0580c00651664c0f43d0c725c861141702c06003b2ecb28b31dc6392e4308a0b81603001945995b56cee31c972184505c0b01800ca2fcbf2607718e4b90c2282e0580d9465194599303b8c725c861141702c06ca328b32607718e6392e4308a0b81603651664c0ee31cc731c972184505c0b01b28ca2cc981dc6392e4310c2282e0580d94599303b8c731c97218861141702c06ca2cc981dc6392e4310c4308a0b8160300194599303b8c72fcbf1144505c0b01800ca2ccadab67718e4b88a2282e0580c006517e5f9303b8c725c451141702c06ca328b32607718e4b90c2288a0b81603651664c0ee31cc725c861144505c0b01b28b32607718e4b90c4308a2282e0580d94599303b8c725c86114451141702c0600336cdacc981dc6392e4308a0b80c030019f67d664c0ee31c972184502c0601800ca2cc981dc639585610c0b8160300c00651664c0ee350d425c8605c0b0180600328b32607718e5f97e2282e0580c03001945995b56cee31c971141702c0601800ca2fcbf2607718e4b88a0b8160300d94651664c0ee31c972184505c0b01806ca2cc981dc6398e4b90c2282e0580c03651664c0ee31c97218861141702c0601b28b32607718e4b90c2288a0b8160300d94599303b8c725c861141702c0601806 >>> (129*i)) % 680564733841876926926749214863536422912
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def stock2 (i : Fin 100) := fastStock 16 (codes2At i.val)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def childCodesAt (i : Nat) := (0x427de2040a0d882067db91319ecdc1027de11318d8dc1027ddf2619ec880827dde440ba7701027ddc0819f6701007de30209e7302027ddb0809f7682027dd92808ef4d0223aca1208c9742027dd8210875510121c49050851800060841001820e4006081c44081f70282065a0412078411426620412077c08481de0461178813066624413ab7010481dc082a067010081e20209e6f420481db0812076820481d92808fb108223d454088eaec484345d08120760842204620887b1d0121c3a0510578000a0e1c441037702840c5a12a1bf742a86f5e130a3cdc2c28e381d230d80348afe015230b80348486005211f8012847610409e6d42685c5944a15b702a8565a05819d8514287341c82e384b20d5611482dd84920d3e10482578428679890961576010279b400a1576c20279b30809e6c815051e00aa1bb651486b5c0c8a30b518287311d02e380b40d5600d028580540b7e02503518030679880a61a76020279ae1220e774288395e04a0e37c22838590b08d4e04c235370a88d4b8322352d1108b2dc2422ab80488a2b510824dc0a208d6827061d844c181702b05fda0581b57d142912b0d0a30a8520bcdf2483777c120965f0a19e61c2705f590409e6ac0305f5b0809e6a820279a912416f744a06e5d0a81b7792829127520a44945828c23260a30889228510148a1044e30c35818c2bd61310ae5c1a42b768680bd5e2a037978280b25e18c2b564580a95d28c30961510bfdc2a42fd68c80dedd28c2fb6450679860209e69c08279a62419e614410ad5b0409e68c630485808c11b61110445c0a410f6820279a10809e680202799f448135702a04bda0a81b36429066d8450195722429115190a3052222870f3842e361610d5584c02677068098da2882f164a10b6d85402d370a80b3da48837565210d3584a032b69100e8dc0a025b68220955908422d60102799b0409e66810279981819e60d000c9db0801e76c20279970801e76840279960809e65420079d91009e65040279934108eaad2023aa75008ea960423a950a88d44852235112488d4404a2350d1200c17414228aa1208a28c88228a20908a25020279920409e644202798f0801e760402798d1009e6310421c34420870c60221c0f20886840422171105004b810820a3c111812dc88604a242080f2cccce13713320adcc4cd1b72013491c8c48ad423122718944a5d425129318884eb462413b718804d2461330dedc924abc52413b714804d2452113ad10a4494d329124f1098c82a262334688804d2440a13ad00284edc30a13b308284e93f0813490d10ceb8a1003ad5d484eb3d2013ad0c840eb554213acf8484e93d08133508804eb424213acf5124944a449248ed1148a49445220e9184824b04120d0510c810b4611faf010c7d8a4431f428204d2401003b759504edbd2013b700880edd54413b6f8504ecbd081334fc804edbf4413b6f5224acca4892aaed214a54948528ce92849fcb48327c2d2849d3c4832702900cd28a20034955404d23d401348f8404cd3d401348f5104eb3c4813b6f1004d23c4413aced204edbb401348eca0440534090ff28a043f442090f7150243c3b4413ace9204edba401348e884421d44050852484420c620907d1d0141dba08520ce40140fb90030382d00c0d8b28a1cb4ccc4e03733137edc4c48fb729231150c44dc37311332dc8484954201334d9004cd34214151510a8724a4251ac2d324e02d0c9232b5184883123021f5030c7c0854335620524a6ad4a128cc4940a2d414326e20a40b9d4449368b510ccd8821039d51884cd310121a749104e9310121a73d204ecb10121a73509869c9401334c5004cd30401334bd004cd2d2821054d02840ca1110b4dc2442b380490a4b508825cb4050922c804cd2c4912aaac544a6aa4813b2ad004cd2b4891769ca105d531291628ca2070d364938040110bed24213a49548492252902474c9848ca22492164090c7c852a03c74c804cd280442fb3d004cd272a02a94d430c3c95243032d424bf8b62136889824d71060333814a00f05370133495884cca20842fb35430beca40133495004cd244013348903048c94241152d024440b40133485004cd20831176550605cca0b116251004cd1f8291523d05053c982313e1028c4e834111342d0a0704a4013347909068c94211942c280e94f1413a46c504ec9d92938035104e98b2003a549480e94c4203a534404cd1d8833a610800e951c413a461004e91d4203a532104e9188912485512090ca19123252224880f44421b2420c7d841071f6001007dd08831f41060c7c030811f670104798b4411e42e84cd5814883bb28800eccf5403b331100eccd1013346c800eccec813b261004ec9b4403b332204ec984013346a444aa954882a728a44a69490928c3d210a24990327010a0c9b834812662d004cd195082f729410b9495012d22e244da148833360d080e5cb40838929010d8c940133a2d000cd4dc033341200cce8440033532004cd184403a52e204e9171031f60d200eccb9013b25d000cd4b8013345e004cd164403a52a204e9151031f609200ecca9013b255000cd4a80133456004cd148013344d0443c2b4810f09d4043c258110f054a003b534080e928144292a1210a48c88429220910a451004cd104403a526204e90f1031f605200ecc99013b23d000cd498013343e004cd0e80133436004cd0c411076d10841db18090763c8401cd440406f242087dc80030202800c08090030201c00c08060030201000c08030030200800c08010020212100c078a80301e1010c06080830180ca287344332382dc4c8903729231318c48dcb72121291882849c74351b028808cf3620233cd50685ebb42a15ef1054568a2181a51d2a8e0ae452228d08a088c752535825248a53424828f1ca20ba4742533e24820e3c761233cd002855c34423a8d0214818900a15701208ed3400a156f905855ba40233cd1008cf3340233cc8850554642a1c8ed0946b0a4ca382b43288d2d462228c48c089460c520021514d60814a29cb5288a531250291185149e882902eb19128daad44534020840e7c662233cc404869c34423a8c404869c04823b4c404869be4261a6e9008cf3140233cc1008cf2f40233cb9008cf2d2821091082841c540a102ec4482db70920aee012829ad42209af0128264141509829014248a51930428808cf2c41c188e90b0613c4191802886071454aa38249148942b22824b143488d2a2482ad14a20be4545236aa9094cf8720839315848cf2b00c17d0d108ea2b0852061c0305f4000c17cf90705f3b40233cad008cf2a40233ca4a105e442881c711928e0900442fb0d088ea2552225094a40934426223488928861024520214a80f24420233ca0110bec040233c9ca80ac4450c30ee9490c1bc5092fe29888daa260a35e41814d0852803c311c08cf250842faf9430bebb40233c95008cf2440233c8903048ba424118f013045c141911629024440a058199050c4660a40233c85008cf20418172ed008cf1f41414ee90444d0a4281c0ed008cf1e4241a2e9084650a0a03a900508ea1b1423b4764a8e08d4413aa28800ea435203a8f5080ea3e10233c76214ea842003a90b108ea184023a875080ea3d8423a8622489415448242ec6488d1488a2283d11086ba0852061042c81800402070621481041852000c208819c0411e629104790aa1535805220ef3b2003b501500ed3d4403b4f8408cf1b2003b4ff208ed184023b46d100ed3d8823b461008cf1a9122b255220a9bb29229c52428a50f484288ea4149f0428527a0d204998a40233c65420bdbb5042e4e9404b48a89236a52214d003420398f1020e2bb404364e9004d10a40033cfb014cf0480534411000cf3d80233c61100ea3c8823a85c41481834803b4f2408ed1740033cf2008cf1780233c59100ea3b8823a85441481824803b4ee408ed1540033cee008cf1580233c52008cf134120fead2083fa75020fe960483f952800f9108203cc54080e8ec14829aa1220a68c88829a20920a651008cf1240233c41100ea3a8823a83c41481814803b4ea408ed0f40033cea008cf0f80233c3a008cf0d80233c310482134422084c6028210f21007f188201e4740406ee80b02639034116e41906639084206e40140e090050381c0140e06005038100140e03005038080140e01004038e60140d84045030202140c03114320dc210ad361042fad803069ac0441a6a845059b7094164e125072275141c8948a46a851291a818ac0df3833037cdc4c08eb70b0236e0d24c3084a42c0c4524ad881902eee0a40db380902c6e0530ad2d15029edd490c3b12492fc20c40dbb724c2fab44b069910141a69c05069a622c1a640410ad300241a68d05048b4424122c4524480804910e200a443090581d8b40a075310541d47808075360481d4c005069a10541d45c2b0750e0201d4d411075210481d4bc25075160441a6820d05e950b416850160582d82915a102a456034301a2d018463894a837cb914086b43212e225484d509490288d1440b93442132825040e3340501d4cc0a062ae02115c24050559e0141567420479890141566c05055980ac15638050559701415659000c9b204018cc808055b242814ec41444b888541c8561246b044c837cb43208bad46021ac430477883412e221504d508148298b5280a23114126220920bb2d5202e4c4904b388448366b5104ca8842039ac4120742d0241a674090699b0241a66809069980c91a60d000c9b00401a6c011069970401a6bc21069960501d4b42907514024156540905594020156b811069950401a6b421069940441564c2106993414102ad21040a75041029605040950540b8a84902e232240b8882502e141100b0dc2402a380480a0b6024248420909014424238608908c0c0a42287048316a08a0c7a221831840420c5a521831664400c5ac20831690420ad212082fa84820c5a28381883e0c460040b117e0d0c0702b06118e1d2a0df12450242ac3408baa4902a6ac540a62a5102f6ac940bb2a450366a9084ca07410390ac14075aa02818a48084608701817c74204798701817c6c0605f1a01817c640605f180b817c500605f1701817c59000c9a904018ca40805f294881729d4205ca51281608c8a058220181564406055904901c09d44070250281a6448a0681012819e44884648512119019520df110482b475920df100882fa7528090a7520242945808ba326022e8892084900411e618904788563130c05500f12514032494a20c919100324a0220be9b24032492460b00f9112b810a44ad835802f69cc80bb233082e044c04b4065203668d420d49150132c19200ee271202c48c420b0911012ba18220ad190882b460a60ad1440032698400ad265402a694a80a62228828640a049905a1830e3e844bf844912fc0d880d9a260835a41804cb855003be94880c6a220831440420be984982fa51000c9a42002fa90a00c9221082b45c400ad232082fa5c800bea22082b459020be968181223c8c448018111101024443830501d478840c5990b01d6502a0750e0501d25c10074a10901d2581a0628d03017c540c05f1402017c820c05c950b0160500a0558f02815638080559f82814e3e0844d040a112e0e14070150481a63c100699e8481a23e10465041403a06e4a0df0d8813a211000e81d8403a062240909519022e52220868f0811e610200799c8811e410604778328032465844b881a1135406440ee154003b06e200ec181102b454400ad1a9102a654a40a6149082883e40499842812620c840be952002fa66840bd954902ec52820b90fa012d211204b38389036652204ca838403945e040e1958083603e004cc048003266024073940881a63820465838803a05c40479839003b05c840ad144102fa52000c99780032658200631602812a3408444820a01d2501805f1304815634220698d8803a05440479829003b054880ad134202fa4e000c9958003265020063148003264c200631302010a4d0403a2b4800e89d4003a258100e854140282a1200a08c88028220900a0500442501210316400c05f0f03017c380805f1228032440440ad0f1002b444840be8f2002fa40840ad0e0a01d2381805f0d05015630240698c8803a03c40479819003b03c880ad0d4202fa36000c98f80032638200630e80032634200630d02010a341805f0c2202b431080be8c80032630200630c02010a30040220c41006ed10801bb180806e3d108eb0a4823b629008d20a4403a42e208e9041061f601200ec8b9023b211000cd0b80233412008cd038023340a008cd0100602001010cf0940433c1d100ea0a8843a81042881804803b42a410ed0440033c2a010cf0480433c0e010cf0280433c040280e000a81d40c0a055840281560c0805589048156080c05f0403017c0c0805f071102b410400ad062102b40c280748306017c0814055818803a01040879809003b010880ad0280032612000c98308018c0e000c98208018c08080428206017c04880ad0180032604080428101008806010cd0080833c00140558006017c00880ad0080032600200630002010a00040220000200a01100025c4010082d004020a8010081028000da0410022020400830409f7800827ddd04d1b18810481e01463058808481dd0209e6e008279b70409e6d814097600409e6c404869db0809e6c020279af0809e6b404279ac1203237408279a80209e69408279a42042fb6c10279a20809e67810279990409e640402798e0432062c804cd370831f62010c7d850030202000c080520233cdc1686c4108520620530c141045206141b06c39234304e40140e0800503814440c7370141a6a005069a50141a690810beb00241a6881046b880811e62009069990281a640104798520130015040be8e40233421008cd0540433c21010cf050281a6180a069850501d42012069840401a62022069830881a608840c58528032414840be842002fa15040be830901a605080be824202fa0420063010901a601080be80 >>> (30*i)) % 1073741824
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def stock1 (i : Fin 1341) :=
  let c := childCodesAt i.val
  let ws := stock2 ⟨(c % 128)%100,Nat.mod_lt _ (by decide)⟩
  let w := rawAt ((c>>>7)%1024)
  ins w (ins w (IndexedFork.rest ws (c>>>17)))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def block (n : Node) (j : Nat) := (List.range' (8*j) 8).all (rowCheck n.xs n.ls n.bank)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem blocks_ok {n : Node} {b : Nat} (hsize : n.bank.size ≤ 8*b) (checks : ∀ j : Fin b, block n j.val = true) :
    verifiedRows (hits n.bank) (profile n.xs n.ls) n.bank.toList = true := by
  apply verified_of_rows;intro i
  let j : Fin b := ⟨i.val/8, by have := i.isLt;omega⟩
  exact List.all_eq_true.mp (checks j) i.val (List.mem_range'_1.mpr ⟨by dsimp [j];omega,by dsimp [j];omega⟩)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def Valid {k : Nat} (n : Node) (positive : 0<k) (next : Fin k → List Nat) :=
  base n.xs n.ls n.bank = true ∧
  verifiedRows (hits n.bank) (profile n.xs n.ls) n.bank.toList = true ∧
  validLinks positive keep n next = true
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_0 := fastNode (stock2 ⟨0,by decide⟩) #[0x802853,
0x1005000,0x1808087,0x200b000,0x280e07a,0x4022054,0x8042855,0x1004b000,0x1104e000,0x1405585a,0x1805f059,
0x20063056,0x24069801,0x40076800,0x4087986a,0x4107b800,0x4187d88f,0x41c7db87,0x4207f000,0x42881882,0x42c81a80,
0x80097800,0x8109a800,0x8209d800,0x880ad058,0x1000b2800,0x1080be800,0x2000c9857,0x2010cd05c,
0x2020cf05b]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_1 := fastNode (stock2 ⟨1,by decide⟩) #[0x402854,
0x805000,0xc0832a,0x100b000,0x140e21e,0x402205d,0x44250b8,0x804285e,0x1004b000,0x1084e000,0x1405586c,0x1805f061,
0x20063002,0x24069805,0x40076800,0x404798a8,0x4087b800,0x40c7db3f,0x4107f000,0x41481a36,0x80097800,0x8089a800,
0x8109d800,0x84416800,0x84c18000,0x85419000,0x880ad060,0x8c44811e,0x1000b2800,0x1080be803,0x1844b88f6,
0x18c4c3151,0x2000c985f,0x2008cd088,0x2010cf07b,0x2844d50f5,0x284cd5b80,
0x2854d6279]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_2 := fastNode (stock2 ⟨2,by decide⟩) #[0x402855,
0x805000,0xc0832b,0x100b000,0x140e21f,0x202205e,0x8042862,0x84448d0,0x1004b000,0x1084e000,0x12055875,0x1805f06d,
0x20063063,0x2206980b,0x40076800,0x404798ca,0x4087b800,0x40c7db53,0x4107f000,0x41481a4c,0x80097800,0x8089a800,
0x8109d800,0x880ad068,0x1000b2800,0x1080be804,0x2000c9864,0x2008cd089,
0x2010cf07c]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_3 := fastNode (stock2 ⟨3,by decide⟩) #[0x402856,
0x805000,0xc0832c,0x100b000,0x140e220,0x2022002,0x4042863,0x804b000,0x884e000,0xa055877,0xc05f073,0x20063065,
0x2040084c,0x204658da,0x20c06325,0x2140c21a,0x2206980c,0x22423193,0x2444391c,0x2807486e,0x2844b909,0x28c4eba2,
0x2a075079,0x2a4561e2,0x2c45f985,0x324699b1,0x40076800,0x404798d8,0x4087b800,0x40c7db5b,0x4107f000,0x41481a54,
0x604778f8,0x60679c83,0x60c7c384,0x6148027d,0x80097800,0x8089a800,0x8109d800,0x840ad06f,0xa04988eb,0xa0c9bb6e,
0xa149ea67,0xa44ad948,0x1000b2800,0x1040be806,0x1204b38e4,0x1244bf131,0x2000c9866,0x2008cd08a,0x2010cf07d,
0x2204ca8e2,0x220ccdb67,
0x2214d0260]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_4 := fastNode (stock2 ⟨4,by decide⟩) #[0x402857,
0x805000,0xc0832d,0x100b000,0x140e221,0x202205f,0x4042864,0x804b000,0x884e000,0xa055878,0xc05f074,0x10063066,
0x1206980e,0x20076800,0x204798fb,0x2087b800,0x20c7db88,0x2107f000,0x21481a81,0x40097800,0x4089a800,0x4109d800,
0x440ad071,0x800b2800,0x840be808,0x2000c9867,0x20040204f,0x2004cc0de,0x2008cd08b,0x200c07b27,0x200cceb60,
0x2010cf07e,0x20140da1c,0x2014d1259,0x202424996,0x20444411d,0x20844d10a,0x208c4fba3,0x20a4569e3,0x20c460186,
0x210465104,0x21246b1c6,0x2200e806b,0x2204790f9,0x2204e8901,0x220679c83,0x2208e9090,0x220c7d385,0x220ce9b93,
0x2210ea083,0x22148127e,0x2214eaa8c,0x2400ec069,0x2404998ec,0x2408ec88d,0x240c9c36f,0x2410ed080,0x24149f268,
0x2444ae149,0x2804b48e5,0x2844bf932,0x300ccd361,
0x3014cf25a]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_5 := fastNode (stock2 ⟨5,by decide⟩) #[0x402800,
0x805000,0xc0802c,0x100b000,0x140e023,0x2022003,0x404b000,0x8063006,0xa069810,0x10076800,0x10479818,0x1087b800,
0x10c7d82e,0x1107f000,0x11481827,0x20097800,0x800be807,0x80401800,0x804c0017,0x80c07000,0x8140d000,0x82424195,
0x840c580a,0x8444c800,0x8846495e,0x8a46aa10,0x90478952,0x90679ca7,0x90c7cbc2,0x91480ab9,0xa00c9009,0xa0499134,
0x1000c9808,0x1008cd014,0x1010cf012,0x1804cb92e,0x180cce3b7,
0x1814d0aae]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_6 := fastNode (stock2 ⟨6,by decide⟩) #[0x402858,
0x805000,0xc0832e,0x100b000,0x140e222,0x2022060,0x404b000,0x484e000,0x806306f,0xa069811,0x10076800,0x10479953,
0x400ad070,0x40401000,0x404ae93d,0x40c06800,0x4140c800,0x42423994,0x4444c000,0x44c4f000,0x4846415d,0x4a46a20f,
0x50478000,0x50679caa,0x800b2800,0xc04b4144,0x1000c9871,
0x1404cb141]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_7 := fastNode (stock2 ⟨7,by decide⟩) #[0x402859,
0x805000,0xc0832f,0x100b000,0x140e223,0x2022061,0x805f072,0x8400000,0x8460976,0x8c05800,0x940b800,0xa422992,
0x10063073,0x18463983,0x20076800,0x20479974,0x2107f000,0x21481ac9,0x28477000,0x28679cc7,0x2947f800,0x40097800,
0x4089a800,0x48498000,0x48c9b000,0x800b2800,0x884b3000,0x1000c9874,0x1010cf085,0x1084ca17a,
0x1094cface]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_8 := fastNode (stock2 ⟨8,by decide⟩) #[0x402801,
0x805000,0xc0802d,0x100b000,0x140e024,0x204280b,0x404b000,0x1006980d,0x1040084d,0x1046b81c,0x10c06326,
0x1140c21b,0x124439f5,0x1407500f,0x1444b9c8,0x20076800,0x2047981b,0x2087b800,0x20c7d82f,0x2107f000,0x21481829,
0x304779c2,0x30679ce0,0x30c7c3ee,0x314802fb,0x40097800,0x4089a800,0x4109d800,0x420ad011,0x50416800,0x504989bd,
0x50c18000,0x50c9bbe9,0x51419000,0x5149eaf6,0x524481f6,0x524ada08,0x800b2800,0x820be810,0x904b39ba,0x924bf201,
0xd04b89c1,0xd24c320a,0x1000c980e,0x1008cd015,0x1010cf013,0x1104ca9b8,0x110ccdbe6,0x1114d02f3,0x1504d51c0,
0x150cd5bed,
0x1514d62fa]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_9 := fastNode (stock2 ⟨9,by decide⟩) #[0x40285a,
0x805000,0xc08330,0x100b000,0x140e224,0x2042875,0x8055876,0x8400000,0x84571d5,0x8c05800,0x940b800,0xa4431f4,
0x10063077,0x184639e0,0x20076800,0x204799d2,0x2107f000,0x21481b0a,0x28477000,0x28679cf0,0x2947f800,0x40097800,
0x4109d800,0x48416800,0x48498000,0x49419000,0x4949e000,0x800b2800,0x884b3000,0xc84b89dd,0x1000c9878,0x1010cf086,
0x1084ca1d9,0x1094cfb0f,0x1484d51dc,
0x1494d6313]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_10 := fastNode (stock2 ⟨10,by decide⟩) #[0x40285b,
0x805000,0xc08331,0x102207b,0x204287c,0x404b000,0x5055886,0x605f085,0x806307d,0x9069813,0x10076800,0x10479a7b,
0x1087b800,0x10c7dc30,0x20097800,0x2089a800,0x400b2800,0x420be812,0x1000cf07f,0x100402050,0x1004d125c,
0x1008d2092,0x100c07b28,0x100cd2c1c,0x101424adc,0x1024442a2,0x104408800,0x10444d29a,0x1054262dd,0x105456b18,
0x106445aa3,0x1064602d7,0x108465296,0x10946b300,0x10c4662a0,0x10d46c31d,0x1100ea084,0x11047927a,0x1104eaa91,
0x1108eb094,0x110c7d42f,0x110cebc42,0x1200ed081,0x120499a66,0x1208ed893,0x120c9c41d,0x1404b4a62,0x1424bfab1,
0x1444b5800,
0x1464c12db]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_11 := fastNode (stock2 ⟨11,by decide⟩) #[0x40285c,
0x80b000,0xc0e401,0x1022088,0x2042889,0x404b000,0x806308a,0x9069815,0x10076800,0x10479b82,0x1087f000,0x10c81831,
0x20097800,0x2089d800,0x400b2800,0x420be814,0x1000cd08c,0x100402051,0x1004ceb63,0x100c0dc00,0x101424bd3,
0x1024443ac,0x10444d3a1,0x10846539d,0x10946b3f3,0x1100e9091,0x110479381,0x1104e9b98,0x110c81432,0x1200ec88e,
0x120499b6d,0x120c9f41f,0x1404b4b69,
0x1424bfbba]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_12 := fastNode (stock2 ⟨12,by decide⟩) #[0x20285d,
0x405000,0x80b000,0x4022098,0x8042899,0x1004b000,0x1044e000,0x140558ab,0x1805f09e,0x2006309a,0x240698aa,
0x40076800,0x40279c67,0x4047b800,0x4087f000,0x80097800,0x8049a800,0x8089d800,0x880ad09d,0x1000b2800,0x1080be89c,
0x2000c989b,0x2004cd338,
0x2008cf22f]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_13 := fastNode (stock2 ⟨13,by decide⟩) #[0x20285e,
0x405000,0x80b000,0x2022099,0x804289f,0xa04a8d1,0x1004b000,0x1044e000,0x120558cd,0x1805f0ac,0x1a062914,
0x200630a0,0x220698cc,0x40076800,0x40279c68,0x4047b800,0x4087f000,0x4a034800,0x4a235472,0x4a436800,0x4a837000,
0x80097800,0x8049a800,0x8089d800,0x880ad0a6,0x1000b2800,0x1080be8a5,0x2000c98a1,0x2004cd339,0x2008cf230,
0x24a0df102,0x24a4e0399,
0x24a8e0a92]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_14 := fastNode (stock2 ⟨14,by decide⟩) #[0x202802,
0x405000,0x80b000,0x202209a,0x40428a0,0x804b000,0x844e000,0xa05590d,0xc05f0b5,0x200630a2,0x22011000,0x220698db,
0x280748ad,0x2a050800,0x2a075118,0x2b0559cf,0x2b0751ec,0x40076800,0x40279832,0x4047b800,0x4087f000,0x80097800,
0x8049a800,0x8089d800,0x840ad0ae,0x1000b2800,0x1040be816,0x2000c98a3,0x2004cd33a,
0x2008cf231]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_15 := fastNode (stock2 ⟨15,by decide⟩) #[0x20285f,
0x405000,0x80b000,0x202209b,0x40428a1,0x804b000,0x844e000,0xa05590e,0xc05f0b6,0x100630a3,0x12069907,0x20076800,
0x20279c6a,0x2047b800,0x2087f000,0x40097800,0x4049a800,0x4089d800,0x440ad0b2,0x800b2800,0x840be8b0,0x2000c98a4,
0x2004cd33b,0x2008cf232,0x20201b895,0x2020d80df,0x20221c464,0x20241db35,0x20282122c,0x20604891f,0x20a05390b,
0x20a454ba5,0x20b0559cf,0x20e062187,0x212068905,0x2130699b1,0x2200e80a9,0x2204e9340,0x2208ea237,0x2220868fc,
0x222287496,0x22248838a,0x22288a283,0x2400ec0a7,0x2404ecb3d,0x2408ed234,0x2420a20ed,0x2424a3371,0x2428a526a,
0x2460b014a,0x2820b90e6,0x2860c3933,0x3024cd361,
0x3028cf25a]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_16 := fastNode (stock2 ⟨16,by decide⟩) #[0x202803,
0x405000,0x80b000,0x202209c,0x404b000,0x6055964,0x8063016,0xa069819,0x10076800,0x10279833,0x1047b800,0x1087f000,
0x20097800,0x800be8af,0x82019800,0x820c512b,0x8221a463,0x8241a800,0x8281b000,0x840c58b7,0x86053000,0x860c618f,
0x8a068160,0x8b0699fb,0x92034800,0x92084954,0x92235473,0x922854ba,0x92436800,0x92485bc3,0x92837000,0x928862ba,
0xa00c90b3,0xa20a1935,0x1000c98b0,0x1004cd342,0x1008cf239,0x1820d692f,0x1824d73b8,0x1828d7aaf,0x1920df15a,
0x1924e03c9,
0x1928e0ac0]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_17 := fastNode (stock2 ⟨17,by decide⟩) #[0x202860,
0x405000,0x80b000,0x202209d,0x404b000,0x444e000,0x6055965,0x80630ae,0xa069961,0x10076800,0x10279c6b,0x400ad0b1,
0x42016000,0x420b093e,0x42217462,0x42417800,0x42818800,0x46052000,0x46452800,0x4a06795f,0x4b0699fe,0x52034800,
0x52083800,0x52235474,0x522844b9,0x800b2800,0xc20b8145,0x1000c98b2,0x1420d4942,
0x1520df15c]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_18 := fastNode (stock2 ⟨18,by decide⟩) #[0x202861,
0x405000,0x80b000,0x202209e,0x805f0b4,0xa010000,0xa062977,0xa410800,0x100630b5,0x20076800,0x20279c6c,0x2087f000,
0x2a034800,0x2a235475,0x2a837000,0x40097800,0x4049a800,0x800b2800,0x1000c98b6,0x1008cf23a,0x12a0df182,
0x12a8e0ad5]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_19 := fastNode (stock2 ⟨19,by decide⟩) #[0x202862,
0x405000,0x80b000,0x102209f,0x80428c1,0x1004b000,0x1044e000,0x110559a3,0x1805f0ce,0x200630c2,0x210699a2,
0x40076800,0x40279c7a,0x4047b800,0x4087f000,0x80097800,0x8049a800,0x8089d800,0x880ad0c8,0x1000b2800,0x1080be8c7,
0x2000c98c3,0x2004cd34d,
0x2008cf246]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_20 := fastNode (stock2 ⟨20,by decide⟩) #[0x202863,
0x405000,0x80b000,0x10220a0,0x40428c2,0x804b000,0x844e000,0x90559a8,0xc05f112,0x200630c4,0x210699a4,0x240280b9,
0x240738dc,0x24228c6d,0x24429343,0x24829a3b,0x2502e19a,0x280748cf,0x290751aa,0x2c05810f,0x2c075919,0x2c458ba7,
0x2d05a1e5,0x2e05f16f,0x350699b1,0x40076800,0x40279c7b,0x4047b800,0x4087f000,0x6408b8fd,0x6428c497,0x6448cb8b,
0x6488d284,0x80097800,0x8049a800,0x8089d800,0x840ad0d6,0xa40a60ee,0xa44a6b72,0xa48a726b,0xa60ad13a,0x1000b2800,
0x1040be8d5,0x1240bb0e7,0x1260be929,0x2000c98c5,0x2004cd34e,0x2008cf247,0x2240d98e3,0x2244da368,
0x2248daa61]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_21 := fastNode (stock2 ⟨21,by decide⟩) #[0x202864,
0x405000,0x80b000,0x10220a1,0x40428c3,0x804b000,0x844e000,0x90559a9,0xc05f113,0x100630c5,0x110699a6,0x20076800,
0x20279c7d,0x2047b800,0x2087f000,0x40097800,0x4049a800,0x4089d800,0x440ad0f1,0x800b2800,0x840be8ea,0x2000c98c6,
0x2004cd34f,0x2008cf248,0x20403a0bd,0x2040e18e0,0x20423ac76,0x20443c349,0x20483fa42,0x20504099e,0x20c05c910,
0x20c45dba9,0x20d05e9e6,0x20e05f16f,0x214070108,0x2150721c7,0x2200e80cb,0x2204e9354,0x2208ea24d,0x2240908fe,
0x224291498,0x22449238d,0x224894286,0x2400ec0c9,0x2404ecb51,0x2408ed24a,0x2440a98ef,0x2440ee0f4,0x2444aab74,
0x2448aca6d,0x2460ad13a,0x2840bd8e8,0x2860be929,0x3044cd361,
0x3048cf25a]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_22 := fastNode (stock2 ⟨22,by decide⟩) #[0x202865,
0x405000,0x80b000,0x10220a2,0x20428c4,0x404b000,0x444e000,0x50559cd,0x605f16d,0x200630d2,0x210699ac,0x24074915,
0x250751e8,0x350751ec,0x40076800,0x40279c7e,0x4047b800,0x4087f000,0x80097800,0x8049a800,0x8089d800,0x820ad121,
0x1000b2800,0x1020be920,0x2000c98d3,0x2004cd356,
0x2008cf24f]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_23 := fastNode (stock2 ⟨23,by decide⟩) #[0x202866,
0x405000,0x80b000,0x10220a3,0x20428c5,0x404b000,0x444e000,0x50559ce,0x605f16e,0x100630d3,0x110699ae,0x14074917,
0x150751ed,0x20076800,0x20279c80,0x2047b800,0x2087f000,0x40097800,0x4049a800,0x4089d800,0x420ad125,0x800b2800,
0x820be923,0x2000c98d4,0x2004cd357,0x2008cf250,0x2100e50e1,0x2200e80d9,0x2204e935c,0x2208ea255,0x2400ec0d7,
0x2404ecb59,
0x2408ed252]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_24 := fastNode (stock2 ⟨24,by decide⟩) #[0x202867,
0x405000,0x80b000,0x10220a4,0x20428c6,0x404b000,0x444e000,0x50559d0,0x605f170,0x80630d4,0x90699b2,0x10076800,
0x10279c84,0x1047b800,0x1087f000,0x20097800,0x2049a800,0x2089d800,0x220ad13b,0x400b2800,0x420be92a,0x2000c98dd,
0x2004cd35e,0x2008cf257,0x2100e80ff,0x2104e938e,0x2108ea287,0x2200ec0f2,0x2204ecb76,0x2208ed26f,0x3104e9391,
0x3108ea28a,0x3204ecb79,
0x3208ed272]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_25 := fastNode (stock2 ⟨25,by decide⟩) #[0x202804,
0x405000,0x80b000,0x10220a5,0x20428c7,0x404b000,0x605f171,0x80630d5,0x906981a,0x10076800,0x10279834,0x1047b800,
0x1087f000,0x20097800,0x220ad13c,0x800be8e9,0x840c591a,0x860c598d,0xa00c90f7,0xa20c914e,0x1000c98ea,0x1004cd36c,
0x1008cf265]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_26 := fastNode (stock2 ⟨26,by decide⟩) #[0x202868,
0x405000,0x80b000,0x10220a6,0x20428c8,0x404b000,0x444e000,0x605f172,0x80630d6,0x90699b3,0x10076800,0x10279c85,
0x1047b800,0x1087f000,0x400ad0f0,0x800b2800,0x820be93c,0x1000c98f1,0x1004cd375,
0x1008cf26e]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_27 := fastNode (stock2 ⟨27,by decide⟩) #[0x202869,
0x405000,0x80b000,0x10220a7,0x20428c9,0x404b000,0x444e000,0x50559d1,0x605f173,0x80630d7,0x90699b4,0x10076800,
0x10279c86,0x1047b800,0x1087f000,0x200b2800,0x220be94c,0x400c98f2,0x404cd37b,0x408cf274,0x500e8103,0x504e939b,
0x508ea294,0x1000ec0f3,0x1004ecb78,
0x1008ed271]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_28 := fastNode (stock2 ⟨28,by decide⟩) #[0x20286a,
0x405000,0x608522,0x80b000,0xa0e508,0x10220a8,0x20428ca,0x404b000,0x444e000,0x50559d2,0x605f174,0x80630d8,
0x906981b,0x200798fa,0x2047db83,0x2067dd31,0x20881a7c,0x20a81d17,0x40097800,0x4049a800,0x4089d800,0x420ad153,
0x800b2800,0x820be818,0x1000c98fb,0x1004cd382,
0x1008cf27b]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_29 := fastNode (stock2 ⟨29,by decide⟩) #[0x20286b,
0x405000,0x80b000,0x10220a9,0x20428cb,0x404b000,0x444e000,0x50559d3,0x605f175,0x80630d9,0x90699b5,0x10097800,
0x1049a800,0x1089d800,0x120ad15b,0x200b2800,0x220be959,0x400c98ff,0x404cd394,0x408cf28d,0x500ec103,0x504ecb9a,
0x508ed293,0x1000e8100,0x1004e9390,
0x1008ea289]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_30 := fastNode (stock2 ⟨30,by decide⟩) #[0x202805,
0x405000,0x80b000,0x10220aa,0x20428cc,0x404b000,0x50559d4,0x10069906,0x1407511b,0x150751f1,0x20076800,
0x20279835,0x2047b800,0x2087f000,0x40097800,0x4049a800,0x4089d800,0x420ad161,0x800b2800,0x820be819,0x1000c9907,
0x1004cd39f,
0x1008cf298]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_31 := fastNode (stock2 ⟨31,by decide⟩) #[0x20286c,
0x405000,0x80b000,0x10220ab,0x20428cd,0x805590c,0x1006310d,0x110699d4,0x20076800,0x20279c9e,0x2047b800,
0x2087f000,0x40097800,0x4049a800,0x4089d800,0x420ad165,0x800b2800,0x820be964,0x1000c990e,0x1004cd3a6,
0x1008cf29c]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_32 := fastNode (stock2 ⟨32,by decide⟩) #[0x20286d,
0x405000,0x80b000,0x10220ac,0x20428ce,0x805f111,0x10063112,0x110699e7,0x20076800,0x20279c9f,0x2047b800,
0x2087f000,0x40097800,0x4049a800,0x420ad172,0x800b2800,0x820be971,0x1000c9913,0x1004cd3aa,
0x1008cf29e]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_33 := fastNode (stock2 ⟨33,by decide⟩) #[0x20286e,
0x405000,0x80b000,0x10220ad,0x20428cf,0x4063115,0x50699ee,0x10074916,0x110751ea,0x20076800,0x20279ca0,
0x2047b800,0x2087f000,0x40097800,0x4049a800,0x4089d800,0x420ad18a,0x800b2800,0x820be989,0x1000c9917,0x1004cd3ab,
0x1008cf29f]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_34 := fastNode (stock2 ⟨34,by decide⟩) #[0x202806,
0x405000,0x80b000,0x1022016,0x204b000,0x8063120,0x906981d,0xa074989,0x10076800,0x10279836,0x1047b800,0x1087f000,
0x20097800,0x800be922,0x820c5988,0x880280ba,0x880c692c,0x88228c6e,0x88404000,0x88429344,0x88604c5e,0x88829a3c,
0x88c0f000,0x8902e19b,0x8a058166,0x8a0c7990,0x8d0699fb,0x9808b955,0x9828c4bb,0x9847a800,0x9848cbc4,0x9867b535,
0x9888d2bb,0x98c82c4a,0xa00c9126,0xa80a6136,0x1000c9923,0x1004cd3af,0x1008cf2a7,0x1880d9930,0x1884ccbb4,
0x1884da3b9,0x1888daab0,
0x188cd1c49]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_35 := fastNode (stock2 ⟨35,by decide⟩) #[0x20286f,
0x405000,0x80b000,0x10220ae,0x204b000,0x244e000,0x8063121,0x90699f9,0xa07498a,0x10076800,0x10279ca5,0x400ad124,
0x480280bb,0x480b113f,0x48228c6f,0x48429345,0x48829a3d,0x4902e19c,0x4a058167,0x4a458bcb,0x4d0699fe,0x5808b956,
0x5828c4bc,0x800b2800,0xc80bb146,0x1000c9925,
0x1480d9943]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_36 := fastNode (stock2 ⟨36,by decide⟩) #[0x202807,
0x405000,0x80b000,0x10220af,0x204b000,0x4063122,0x506981f,0x8076800,0x8279838,0x847b800,0x887f000,0x10097800,
0x800be927,0x820c598b,0x900c914b,0x1000c9928,0x1004cd3b0,
0x1008cf2a8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_37 := fastNode (stock2 ⟨37,by decide⟩) #[0x202808,
0x405000,0x80b000,0x10220b0,0x204b000,0x4063123,0x5069820,0x8076800,0x8279839,0x847b800,0x887f000,0x10097800,
0x400be928,0x420c598e,0x500c914f,0x1000c992a,0x1004cd3b1,0x1008cf2a9,0x1080e8159,0x1084e93c7,0x1088ea2be,
0x1100ec14c,0x14003a0be,0x1400ef92d,0x14023ac77,0x14043c34a,0x14083fa43,0x14104099f,0x14205c968,0x144070162,
0x145072211,0x148090957,0x1482914bd,0x1484923c6,0x1488942bd,0x1500a9937,0x1500f1150,0x1c04cd3b5,
0x1c08cf2ac]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_38 := fastNode (stock2 ⟨38,by decide⟩) #[0x202870,
0x405000,0x80b000,0x10220b1,0x204b000,0x244e000,0x4063124,0x50699fc,0x8076800,0x8279ca8,0x400ad138,0x800b2800,
0x1000c9939]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_39 := fastNode (stock2 ⟨39,by decide⟩) #[0x202871,
0x405000,0x80b000,0x10220b2,0x204b000,0x244e000,0x4063125,0x50699fd,0x8076800,0x8279ca9,0x200ad139,0x400b2800,
0x1000c993b,0x1004cd3be,0x1008cf2b5,0x1080e815b,0x12003a0bf,0x1200ee140,0x12023ac78,0x12043c34b,0x12083fa44,
0x1210409a0,0x12205c969,0x12245dbcd,0x124070163,0x125072212,0x128090958,0x1282914be,
0x1600bd947]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_40 := fastNode (stock2 ⟨40,by decide⟩) #[0x202809,
0x405000,0x80b000,0x10220b3,0x204b000,0x4063126,0x5069821,0x8076800,0x827983a,0x847b800,0x887f000,0x100be94b,
0x120c5991,0x400c914d,0x800c994f,0x804cd3c0,
0x808cf2b7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_41 := fastNode (stock2 ⟨41,by decide⟩) #[0x202872,
0x405000,0x80b000,0x10220b4,0x805f16a,0x1006316b,0x20076800,0x20279cc2,0x2087f000,0x40097800,0x4049a800,
0x800b2800,0x1000c996c,
0x1008cf2c3]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_42 := fastNode (stock2 ⟨42,by decide⟩) #[0x202873,
0x405000,0x80b000,0x10220b5,0x405f16b,0x1006316d,0x11069a15,0x140280bc,0x14075978,0x14228c70,0x14429346,
0x14829a3e,0x1502e19d,0x20076800,0x20279cc3,0x2087f000,0x3408b980,0x3428c4cb,0x3488d2d2,0x40097800,0x4049a800,
0x540a617e,0x544a6bd0,0x800b2800,0x940bb17c,0x1000c996e,0x1008cf2c4,0x1140d997b,
0x1148daacf]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_43 := fastNode (stock2 ⟨43,by decide⟩) #[0x202874,
0x405000,0x80b000,0x10220b6,0x405f16c,0x806316e,0x10076800,0x10279cc5,0x1087f000,0x20097800,0x2049a800,
0x400b2800,0x1000c9970,0x1004cd3ce,0x1008cf2c5,0x10403a0c0,0x1040e4179,0x10423ac79,0x10443c34c,0x10483fa45,
0x1050409a1,0x10c070184,0x1100e8175,0x1108ea2ca,0x114090981,0x1142914cc,0x1148942d4,0x1200ec173,0x1204ecbcf,
0x1240a997f,0x1244aabd1,0x1440bd97d,
0x1848cf2cc]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_44 := fastNode (stock2 ⟨44,by decide⟩) #[0x20280a,
0x405000,0x80b000,0x10220b7,0x2063188,0x3069a16,0x4076800,0x427983c,0x447b800,0x487f000,0x8097800,0x100be98b,
0x180c9191,0x400c598c,0x800c998e,0x804cd3d2,
0x808cf2da]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_45 := fastNode (stock2 ⟨45,by decide⟩) #[0x20280b,
0x405000,0x80b000,0x20429a2,0x404b000,0x605f1e7,0x100699a5,0x12028197,0x120741b6,0x12228cd3,0x124293d5,
0x12829ae0,0x140751ab,0x160581e4,0x160761f3,0x20076800,0x2027983d,0x2047b800,0x2087f000,0x32034800,0x3208b9c4,
0x322354d6,0x3228c4e7,0x32436800,0x3248cbf1,0x32837000,0x3288d2fe,0x40097800,0x4049a800,0x4089d800,0x420ad1b3,
0x520a61bf,0x524a6bec,0x528a72f9,0x530ad204,0x800b2800,0x820be81a,0x920bb1bc,0x930be9ff,0x1000c99a6,0x1004cd3da,
0x1008cf2e6,0x1120d99b9,0x1124da3e7,0x1128daaf4,0x1320df1c5,0x1324e03f2,
0x1328e0aff]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_46 := fastNode (stock2 ⟨46,by decide⟩) #[0x202875,
0x405000,0x80b000,0x20429a3,0x80559a7,0xa027000,0xa0629d6,0xa427800,0x100631a8,0x20076800,0x20279cde,0x2087f000,
0x2a034800,0x2a2354d7,0x2a837000,0x40097800,0x4089d800,0x800b2800,0x1000c99a9,0x1008cf2e7,0x12a0df1df,
0x12a8e0b16]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_47 := fastNode (stock2 ⟨47,by decide⟩) #[0x20280c,
0x405000,0x80b000,0x10429a4,0x204b000,0x244e000,0x305f215,0x40631ac,0x60749ee,0x100699ad,0x120751e9,0x160751f1,
0x20076800,0x2027983e,0x2047b800,0x2087f000,0x40097800,0x4049a800,0x4089d800,0x410ad1f9,0x800b2800,0x810be81d,
0x1000c99ae,0x1004cd3db,
0x1008cf2e8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_48 := fastNode (stock2 ⟨48,by decide⟩) #[0x20280d,
0x405000,0x80b000,0x10429a5,0x204b000,0x100699af,0x120751ef,0x20076800,0x2027983f,0x2047b800,0x2087f000,
0x40097800,0x4049a800,0x4089d800,0x410ad1fa,0x800b2800,0x810be81e,0x1000c99b0,0x1004cd3dc,
0x1008cf2e9]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_49 := fastNode (stock2 ⟨49,by decide⟩) #[0x20280e,
0x405000,0x80b000,0x10429a6,0x204b000,0x80699b0,0xa0751f2,0x10076800,0x10279841,0x1047b800,0x1087f000,
0x20097800,0x2049a800,0x2089d800,0x210ad1fd,0x400b2800,0x410be820,0x1000c99b2,0x1004cd3dd,0x1008cf2ea,
0x10801b896,0x1080e69b7,0x10821c465,0x10841db36,0x10882122d,0x1090489f7,0x10a0539c9,0x1100e81b5,0x1104e93e2,
0x1108ea2ef,0x1180869c3,0x1182874e6,0x1184883f0,0x11888a2fd,0x1200ec1b4,0x1204ecbe0,0x1208ed2ed,0x1280a21be,
0x1284a33eb,0x1288a52f8,0x1290b0209,0x1480b91bb,0x1490c3a02,0x1884cd3e4,
0x1888cf2f1]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_50 := fastNode (stock2 ⟨50,by decide⟩) #[0x202876,
0x405000,0x80b000,0x10429a7,0x80559ca,0x100631cb,0x20076800,0x20279ceb,0x2087f000,0x40097800,0x4089d800,
0x800b2800,0x1000c99cc,
0x1008cf303]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_51 := fastNode (stock2 ⟨51,by decide⟩) #[0x202877,
0x405000,0x80b000,0x10429a8,0x40559cb,0x100631cd,0x14011000,0x140751d7,0x20076800,0x20279cec,0x2087f000,
0x40097800,0x4089d800,0x800b2800,0x1000c99ce,
0x1008cf304]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_52 := fastNode (stock2 ⟨52,by decide⟩) #[0x202878,
0x405000,0x80b000,0x10429a9,0x40559cc,0x80631ce,0x10076800,0x10279cee,0x1087f000,0x20097800,0x2089d800,
0x400b2800,0x1000c99d0,0x1004cd3f6,0x1008cf305,0x10401b897,0x1040e31d8,0x10421c466,0x10441db37,0x10482122e,
0x1050489f8,0x10c0689e1,0x1100e81d3,0x1108ea30b,0x1140869de,0x1142874f6,0x11488a315,0x1200ec1d1,0x1208ed308,
0x1240a21db,0x1248a5312,0x1440b91da,
0x1848cf30d]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_53 := fastNode (stock2 ⟨53,by decide⟩) #[0x202879,
0x405000,0x80b000,0x10429aa,0x20631e8,0x80751eb,0x10076800,0x10279cfb,0x1087f000,0x20097800,0x2089d800,
0x400b2800,0x800c99ed,
0x808cf31b]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_54 := fastNode (stock2 ⟨54,by decide⟩) #[0x20280f,
0x405000,0x80b000,0x10429ab,0x20699ef,0x80751f0,0x10076800,0x10279843,0x1047b800,0x1087f000,0x20097800,
0x2049a800,0x2089d800,0x210ad218,0x400b2800,0x410bea17,0x800c99f2,0x804cd3f7,
0x808cf31c]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_55 := fastNode (stock2 ⟨55,by decide⟩) #[0x202810,
0x405000,0x80b000,0x104b000,0x406981e,0x5075217,0x8076800,0x8279844,0x847b800,0x887f000,0x10097800,0x400be81f,
0x410c5a16,0x4402c199,0x440c7022,0x4422ccd5,0x44404000,0x4442d3d7,0x44604c5f,0x4482dae2,0x44c0f000,0x45059a14,
0x450c8219,0x4c034800,0x4c08ea0c,0x4c2354d8,0x4c28f503,0x4c435800,0x4c436800,0x4c47a800,0x4c48fbfc,0x4c636537,
0x4c67b539,0x4c837000,0x4c890322,0x4cc37c51,0x4cc82c5b,0x500c9021,0x540a7a03,0x800c9820,0x804cd030,0x808cf02b,
0xc40dba00,0xc44ccbf9,0xc44dc3fa,0xc48dcb20,0xc4cd1c5a,0xcc0df20d,0xcc4dfbfd,0xcc4e03fe,0xcc8e0b23,
0xccce145c]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_56 := fastNode (stock2 ⟨56,by decide⟩) #[0x202811,
0x405000,0x80b000,0x104b000,0x40699fa,0x5075218,0x8076800,0x8279845,0x200ad1fc,0x2402a198,0x240b1a05,0x2422acd4,
0x2442b3d6,0x2482bae1,0x25059213,0x2c034800,0x2c08da0b,0x2c2354d9,0x2c28e502,0x400b2800,0x640bba07,0x800c99fd,
0xa40db206,
0xac0df20e]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_57 := fastNode (stock2 ⟨57,by decide⟩) #[0x20287a,
0x405000,0x608523,0x100e21d,0x140fc02,0x202221e,0x4042a1f,0x804b000,0x844e000,0x9008800,0x9409000,0xa055a24,
0xb026228,0xc05f223,0xd045a27,0x10063220,0x12069824,0x19066226,0x1b06c026,0x20076800,0x20279d08,0x2047b800,
0x2067dd3a,0x21081a25,0x21483403,0x40097800,0x4049a800,0x440ad222,0x800b2800,0x840be823,0x890b5800,0x8d0c1025,
0x1000c9a21,
0x1004cd401]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_58 := fastNode (stock2 ⟨58,by decide⟩) #[0x20287b,
0x405000,0x102222f,0x2042a30,0x404b000,0x5055a9c,0x605f23a,0x8063231,0x9069a98,0x10076800,0x1047b800,0x20097800,
0x2049a800,0x400b2800,0x420bea39,0x1000cf233,0x1004d2409,0x10101ba29,0x1010d925d,0x10121c50a,0x10141dc04,
0x103048aa6,0x105053a9b,0x105855b06,0x1070622d9,0x109068a97,0x109869aeb,0x1100ea238,0x1104eb40b,0x111086a82,
0x111488435,0x1200ed235,0x1204edc0a,0x1210a2269,0x1214a3421,0x1410b9263,
0x1430c3ab3]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_59 := fastNode (stock2 ⟨59,by decide⟩) #[0x20287c,
0x405000,0x822230,0x2042a46,0x404b000,0x4855ae7,0x605f29e,0x8063247,0x8869ae6,0x10076800,0x1047b800,0x20097800,
0x2049a800,0x220ad26e,0x400b2800,0x420bea65,0x1000cf249,0x1004d2411,0x10203a23f,0x1020e2a5e,0x10223ad0f,
0x10243c40c,0x102840ae3,0x10605ca9d,0x10685eb1a,0x10705f2c6,0x10a070299,0x10a872301,0x1100ea24e,0x1104eb413,
0x112090a85,0x112492437,0x1200ed24b,0x1204edc12,0x1220a9a6c,0x1220ef278,0x1224aac23,0x1420bda64,
0x1430beaaa]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_60 := fastNode (stock2 ⟨60,by decide⟩) #[0x20287d,
0x405000,0x822231,0x1042a47,0x204b000,0x2855b04,0x305f2c4,0x806324f,0x8869ae8,0xa074a9f,0xa87531b,0x10076800,
0x1047b800,0x20097800,0x2049a800,0x400b2800,0x410beaa7,0x1000cf251,0x1004d2414,0x108009800,0x1080e625f,
0x10820a460,0x10840a800,0x108826adf,0x1090462a5,0x10a050000,0x10a857b19,0x10b0612d8,0x10c869aeb,0x1100ea256,
0x1104eb416,0x11807e000,0x11847ec31,0x1200ed253,0x1204edc15,0x12809c800,0x12849d41e,0x1480b6000,
0x1490c1ab2]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_61 := fastNode (stock2 ⟨61,by decide⟩) #[0x20287e,
0x405000,0x822232,0x1042a48,0x204b000,0x2855b05,0x305f2c5,0x4063250,0x4869aea,0x8076800,0x8279d15,0x847b800,
0x10097800,0x1049a800,0x110ad2b5,0x200b2800,0x210beaa9,0x400c9a57,0x404cd418,0x480e828d,0x484e943c,0x500ec274,
0x504ecc28,0x1000cf258,0x1004d2417,0x1080ea288,0x1084eb439,0x1100ed270,0x1104edc25,0x1404d241a,0x1480ea28f,
0x1484eb440,0x1500ed276,
0x1504edc2c]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_62 := fastNode (stock2 ⟨62,by decide⟩) #[0x20287f,
0x405000,0x822233,0x1042a49,0x204b000,0x2855b07,0x305f2c7,0x4063251,0x4869aec,0x8076800,0x847b800,0x10097800,
0x1049a800,0x200b2800,0x210beaab,0x1000cf25b,0x1004d2419,0x1080ea28e,0x1084eb43d,0x1100ed275,0x1104edc29,
0x1884eb440,
0x1904edc2c]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_63 := fastNode (stock2 ⟨63,by decide⟩) #[0x202880,
0x405000,0x822234,0x1042a4a,0x204b000,0x2855b08,0x4063252,0x4869aed,0x8076800,0x847b800,0x100b2800,0x200c9a6f,
0x204cd427,0x280e8293,0x284e9444,0x800ed273,
0x804edc26]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_64 := fastNode (stock2 ⟨64,by decide⟩) #[0x202881,
0x405000,0x822235,0x1042a4b,0x204b000,0x2855b09,0x305f2c8,0x4063253,0x4869aee,0x8076800,0x847b800,0x100b2800,
0x110beab6,0x200cf275,0x204d242e,0x280ea295,0x284eb447,0x800ed277,
0x804edc2b]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_65 := fastNode (stock2 ⟨65,by decide⟩) #[0x202882,
0x405000,0x608524,0x822236,0x1042a4c,0x204b000,0x2855b0a,0x305f2c9,0x4063254,0x4869829,0x10081a7f,0x10483433,
0x12008800,0x128262de,0x13045aa4,0x160662a1,0x1686c02a,0x20097800,0x2049a800,0x400b2800,0x410be827,0x520b5800,
0x530c1028,0x800c9a81,
0x804cd031]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_66 := fastNode (stock2 ⟨66,by decide⟩) #[0x202883,
0x405000,0x822237,0x1042a4d,0x204b000,0x2855b0b,0x305f2ca,0x4063255,0x4869aef,0x8097800,0x849a800,0x100b2800,
0x110beabe,0x200c9a87,0x204cd43b,0x280ec294,0x284ecc45,0x800ea28b,
0x804eb43a]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_67 := fastNode (stock2 ⟨67,by decide⟩) #[0x202884,
0x405000,0x822238,0x1042a4e,0x204b000,0x2855b0c,0x305f2cb,0x4063256,0x4869af0,0x8097800,0x849a800,0x100b2800,
0x110beabf,0x200cf28e,0x204d2443,0x280ed295,0x284edc46,0x800ea290,
0x804eb43f]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_68 := fastNode (stock2 ⟨68,by decide⟩) #[0x202812,
0x405000,0x822239,0x104b000,0x20632a7,0x286982b,0x4076800,0x447b800,0x8097800,0x200beaa8,0x210c5ada,0x280c92b7,
0x800cf2ab,0x804d2448,0x840ea2bf,0x844eb44d,0x880ed2b6,0xa003e241,0xa00f0aad,0xa023ed11,0xa043f40e,0xa08422e5,
0xa105e2c2,0xa2071ac1,0xa2873324,0xa40932bc,0xa4493c4b,0xa80ac2b4,
0xa80f22b8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_69 := fastNode (stock2 ⟨69,by decide⟩) #[0x202885,
0x405000,0x82223a,0x205f2c3,0x40632c4,0x8076800,0x10097800,0x1049a800,0x200b2800,0x800cf2c7,0x804d244e,
0x8203ca40,0x820e4acd,0x8223d510,0x8243dc0d,0x82841ae4,0x860712d6,0x880ea2cb,0x8a092ad3,0x900ed2c8,0x904edc4f,
0x920ab2d1,0x924abc50,
0xa20be2d0]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_70 := fastNode (stock2 ⟨70,by decide⟩) #[0x202813,
0x405000,0x842ae6,0x104b000,0x4069ae9,0x507531c,0x8076800,0x847b800,0x10097800,0x1049a800,0x200b2800,0x208be82b,
0x800cf2ec,0x804d2452,0x8401fa2b,0x840e7af2,0x8422050c,0x84420c06,0x8484a31f,0x85055302,0x880ea2f0,0x884eb454,
0x8c0892fc,0x8c489c57,0x900ed2ee,0x904edc53,0x940a42f7,0x944a4c55,0xa40baaf5,
0xa48c4b21]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_71 := fastNode (stock2 ⟨71,by decide⟩) #[0x202886,
0x405000,0x842ae7,0x2055b03,0x4063304,0x8076800,0x10097800,0x200b2800,0x800cf307,0x804d2459,0x8201e22a,
0x820e3b0e,0x8221ed0b,0x8241f405,0x82849b1e,0x86069317,0x880ea30c,0x8a088b14,0x900ed309,0x920a3b11,
0xa20ba310]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_72 := fastNode (stock2 ⟨72,by decide⟩) #[0x202887,
0x808329,0x100b000,0x120e523,0x202232a,0x4042b2b,0x804b000,0xa055b30,0xc05f32f,0x1006332c,0x1206982d,0x20076800,
0x20279d22,0x2087db32,0x2107f000,0x21281d24,0x40097800,0x4109d800,0x440ad32e,0x800b2800,0x840be82c,0x1000c9b2d,
0x1010cf331]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_73 := fastNode (stock2 ⟨73,by decide⟩) #[0x202888,
0x40b000,0x1022338,0x2042b39,0x404b000,0x5055ba6,0x806333a,0x9069b9f,0x10076800,0x1047f000,0x20097800,
0x2049d800,0x400b2800,0x420beb42,0x1000cd33c,0x10101bb33,0x1010d8b64,0x10121c526,0x101421407,0x103048bae,
0x105053ba4,0x109068b9e,0x109869bde,0x1100e9341,0x111086b89,0x11148a436,0x1200ecb3e,0x1210a2370,0x1214a5422,
0x1410b936a,
0x1430c3bbc]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_74 := fastNode (stock2 ⟨74,by decide⟩) #[0x202889,
0x40b000,0x822339,0x2042b4d,0x404b000,0x605f3aa,0x806334e,0x8869bda,0x10076800,0x1047f000,0x20097800,0x2049d800,
0x220ad375,0x400b2800,0x420beb6c,0x1000cd350,0x10203a347,0x1020e2365,0x10223ad2a,0x10243fc0f,0x102840bd8,
0x10605cba8,0x10a0703a0,0x10a8723f4,0x1100e9355,0x112090b8c,0x112494438,0x1200ecb52,0x1220a9b73,0x1220eeb7f,
0x1224acc24,0x1420bdb6b,
0x1430bebb2]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_75 := fastNode (stock2 ⟨75,by decide⟩) #[0x20288a,
0x40b000,0x82233a,0x1042b4e,0x204b000,0x8063356,0x8869bdb,0xa074bab,0x10076800,0x1047f000,0x20097800,0x2049d800,
0x400b2800,0x410bebaf,0x1000cd358,0x108003000,0x1080e5b66,0x108203c5d,0x10840e800,0x108825bd4,0x1090453ad,
0x10a04d800,0x10c869bde,0x1100e935d,0x11807a000,0x118482434,0x1200ecb5a,0x12809a000,0x12849fc20,0x1480b5000,
0x1490c0bbb]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_76 := fastNode (stock2 ⟨76,by decide⟩) #[0x20288b,
0x40b000,0x82233b,0x1042b4f,0x204b000,0x2855bf6,0x305f3ce,0x4063357,0x4869bdd,0x8076800,0x8279d2f,0x847f000,
0x10097800,0x1049d800,0x110ad3be,0x200b2800,0x210bebb1,0x400c9b5e,0x404cf418,0x480e8394,0x484ea43b,0x500ec37b,
0x504ed427,0x1000cd35f,0x1080e938f,0x1100ecb77,0x1480e9396,
0x1500ecb7d]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_77 := fastNode (stock2 ⟨77,by decide⟩) #[0x20288c,
0x40b000,0x82233c,0x1042b50,0x204b000,0x4063358,0x4869bdf,0x8076800,0x847f000,0x10097800,0x1049d800,0x200b2800,
0x210bebb3,0x1000cd362,0x1080e9395,
0x1100ecb7c]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_78 := fastNode (stock2 ⟨78,by decide⟩) #[0x20288d,
0x40b000,0x82233d,0x1042b51,0x204b000,0x305f3cf,0x4063359,0x4869be0,0x8076800,0x847f000,0x100b2800,0x200c9b76,
0x204cf428,0x280e839a,0x284ea445,
0x800ecb7a]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_79 := fastNode (stock2 ⟨79,by decide⟩) #[0x20288e,
0x40b000,0x82233e,0x1042b52,0x204b000,0x406335a,0x4869be1,0x8076800,0x847f000,0x100b2800,0x110bebbf,0x200cd37c,
0x280e939c,
0x800ecb7e]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_80 := fastNode (stock2 ⟨80,by decide⟩) #[0x20288f,
0x40b000,0x60e53a,0x82233f,0x1042b53,0x204b000,0x406335b,0x486982f,0x1007db86,0x20097800,0x2049d800,0x400b2800,
0x410be82e,0x800c9b88,
0x804cf430]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_81 := fastNode (stock2 ⟨81,by decide⟩) #[0x202890,
0x40b000,0x822340,0x1042b54,0x204b000,0x406335c,0x4869be2,0x8097800,0x849d800,0x100b2800,0x110bebc7,0x200c9b8e,
0x204cf43c,0x280ec39b,0x284ed444,
0x800e9392]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_82 := fastNode (stock2 ⟨82,by decide⟩) #[0x202891,
0x40b000,0x822341,0x1042b55,0x204b000,0x406335d,0x4869be3,0x8097800,0x849d800,0x100b2800,0x110bebc8,0x200cd395,
0x280ecb9c,
0x800e9397]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_83 := fastNode (stock2 ⟨83,by decide⟩) #[0x202814,
0x40b000,0x822342,0x104b000,0x20633af,0x2869830,0x4076800,0x447f000,0x8097800,0x200bebb0,0x210c5bd2,0x280c93c0,
0x800cd3b3,0x840e93c8,0x880ecbbf,0xa003b348,0xa00f03b6,0xa023bd2b,0xa0440410,0xa08413d9,0xa105d3cc,0xa2070bca,
0xa2872bff,0xa4091bc5,0xa4494c4c,0xa80aa3bd,
0xa80f1bc1]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_84 := fastNode (stock2 ⟨84,by decide⟩) #[0x202815,
0x40b000,0x842bda,0x104b000,0x4069bdc,0x50753f7,0x8076800,0x847f000,0x10097800,0x1049d800,0x200b2800,0x208be830,
0x800cd3df,0x8401cb34,0x840e73e5,0x8421d527,0x84421c08,0x848493f8,0x850543f5,0x880e93e3,0x8c087bef,0x8c48ac58,
0x900ecbe1,0x940a2bea,0x944a5c56,0xa40b9be8,
0xa48c43fb]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_85 := fastNode (stock2 ⟨85,by decide⟩) #[0x202892,
0x422409,0x842c11,0x104b000,0x1455c59,0x185f44e,0x2063414,0x2469c52,0x4076800,0x8097800,0x100b2800,0x108bec48,
0x200cf419,0x240ea443,0x280ed42e,0x800d241b,0x840eb43e,
0x880edc2a]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_86 := fastNode (stock2 ⟨86,by decide⟩) #[0x202893,
0x42240a,0x842c12,0x104b000,0x185f44f,0x2063415,0x2469c53,0x4076800,0x80b2800,0x100cf429,0x140ea446,
0x400edc2d]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_87 := fastNode (stock2 ⟨87,by decide⟩) #[0x202894,
0x42240b,0x842c13,0x104b000,0x2063416,0x2469c54,0x4097800,0x80b2800,0x88bec4d,0x100cf43d,0x140ed447,
0x400eb441]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_88 := fastNode (stock2 ⟨88,by decide⟩) #[0x205000,
0x40b000,0x1022467,0x2042c68,0x404b000,0x5055c9e,0x605f46c,0x8063032,0x9069835,0x20079c69,0x2027dd28,0x20481d0d,
0x21011800,0x2108b487,0x21213000,0x21414800,0x23046ca3,0x25051000,0x25855cef,0x27061cd0,0x29066c9a,0x29869cdf,
0x40097800,0x420ad46b,0x61016800,0x610a0000,0x630484a4,0x630af4b7,0x800b2800,0x820be833,0xa10b6c90,0xa30c24af,
0xe10b8c95,0xe30c34b8,0x1000c9c6a,0x1210d348c,
0x1610d5494]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_89 := fastNode (stock2 ⟨89,by decide⟩) #[0x205000,
0x40b000,0x822468,0x2042c7a,0x404b000,0x4855cde,0x605f49f,0x806347b,0x886983d,0x20079c7c,0x2027dd2c,0x20481d12,
0x2202e800,0x22095488,0x22230800,0x22432800,0x228384da,0x2605a800,0x2685c4fa,0x2705f4c6,0x2a06cc9b,0x2a86ece9,
0x40097800,0x420ad485,0x620a8000,0x630ad4b1,0x800b2800,0x820be834,0xa20bc491,0xa30becab,0x1000c9c7d,
0x1220dd48d]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_90 := fastNode (stock2 ⟨90,by decide⟩) #[0x205000,
0x40b000,0x822032,0x1042c7b,0x204b000,0x2855cec,0x305f4c3,0x806347e,0x886983e,0xa074ca0,0xa8754fb,0x20079c7f,
0x2027dd2d,0x20481d13,0x2800084e,0x28096c89,0x28206520,0x2840c506,0x288234d1,0x29043ca1,0x2a04bc9c,0x2a8564f8,
0x2b05fcce,0x2c869cdf,0x40097800,0x410ad4a5,0x68098c92,0x690adcb5,0x800b2800,0x810be836,0xa80b3c8e,0xa90bf4ad,
0x1000c9c80,
0x1280cac8b]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_91 := fastNode (stock2 ⟨91,by decide⟩) #[0x205000,
0x40b000,0x822469,0x1042c7c,0x204b000,0x2855ced,0x305f4c4,0x406347f,0x4869840,0x20079c81,0x2027dd2e,0x20481d14,
0x40097800,0x410ad4a6,0x800b2800,0x810be837,
0x1000c9c82]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_92 := fastNode (stock2 ⟨92,by decide⟩) #[0x205000,
0x40b000,0x82246a,0x1042c7d,0x204b000,0x2855cee,0x305f4c5,0x4063480,0x4869841,0x10079c82,0x1027dd32,0x10481d18,
0x20097800,0x210ad4a9,0x400b2800,0x410be839,0x1000c9c84,0x1002cd52f,0x1004cf515,0x110002052,0x1100e8c8a,
0x110207d21,0x1102e9d33,0x11040dd07,0x1104ead19,0x110824cd2,0x1110444a2,0x11204d49d,0x112856cf9,0x1130604cf,
0x114065499,0x11486b4e8,0x1200ec486,0x130099c93,0x1310ae4b6,0x1500b4c8f,
0x1510bfcae]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_93 := fastNode (stock2 ⟨93,by decide⟩) #[0x205000,
0x40b000,0x822033,0x104b000,0x2063036,0x2869844,0x8079837,0x827d84a,0x8481846,0x10097800,0x400be838,0x410c583c,
0x48030471,0x480c883b,0x48232529,0x4843450e,0x48839cdd,0x4905bcc1,0x4a06e4c0,0x4a86fd05,0x500c903a,0x580a94b0,
0x800c9839,
0xc80decac]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_94 := fastNode (stock2 ⟨94,by decide⟩) #[0x205000,
0x40b000,0x82246b,0x104b000,0x20634a5,0x2869845,0x8079ca6,0x827dd34,0x8481d1c,0x200ad4a8,0x2802f800,0x280b24b2,
0x28231800,0x28433800,0x288394dc,0x2905b000,0x2a06dcbf,0x2a86f504,0x400b2800,0x680bd4b4,0x800c9ca9,
0xa80de4b3]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_95 := fastNode (stock2 ⟨95,by decide⟩) #[0x205000,
0x40b000,0x82246c,0x205f4c2,0x40634c3,0x10079cc4,0x1027dd36,0x10481d1d,0x1202f000,0x120964c8,0x12231000,
0x12433000,0x12838cdb,0x1606d4cd,0x20097800,0x320a8800,0x400b2800,0x520bccca,0x800c9cc5,
0x920ddcc9]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_96 := fastNode (stock2 ⟨96,by decide⟩) #[0x205000,
0x40b000,0x84283d,0x104b000,0x406983f,0x5075043,0x10079840,0x1027d84b,0x10481848,0x14012c61,0x14097042,
0x14214525,0x14415d09,0x14847cfd,0x15051cea,0x20097800,0x208ad045,0x34016800,0x340a14e3,0x348484fe,0x348afd00,
0x400b2800,0x408be844,0x540b7ce2,0x548c2cff,0x740b8ce5,0x748c3501,0x800c9841,0x940d44e1,
0xb40d54e4]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_97 := fastNode (stock2 ⟨97,by decide⟩) #[0x205000,
0x40b000,0x842cde,0x2055ceb,0x40634ec,0x10079ced,0x1027dd38,0x10481d1f,0x12012000,0x12095cf1,0x12213800,
0x12415000,0x128474fc,0x160674f7,0x20097800,0x32016800,0x320a0800,0x400b2800,0x520b74f3,0x720b8cf5,0x800c9cee,
0x920d3cf2,
0xb20d54f4]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_98 := fastNode (stock2 ⟨98,by decide⟩) #[0x205000,
0x42250d,0x842d12,0x104b000,0x1455d1f,0x185f51d,0x2063513,0x2469848,0x4079d14,0x427dd3c,0x10081d16,0x1028353b,
0x11008800,0x1142651e,0x11845d1b,0x1306651a,0x1346c049,0x20097800,0x208ad51c,0x400b2800,0x408be846,0x510b5800,
0x518c1047,
0x800c9d18]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n2_99 := fastNode (stock2 ⟨99,by decide⟩) #[0x20b000,
0x422528,0x842d2c,0x104b000,0x1455d38,0x185f536,0x206352d,0x246984b,0x4079d2e,0x4281d3c,0x1007dd30,0x20097800,
0x208ad534,0x400b2800,0x408be84a,
0x800c9d32]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def nodes2 : Array Node := #[n2_0,
n2_1,
n2_2,
n2_3,
n2_4,
n2_5,
n2_6,
n2_7,
n2_8,
n2_9,
n2_10,
n2_11,
n2_12,
n2_13,
n2_14,
n2_15,
n2_16,
n2_17,
n2_18,
n2_19,
n2_20,
n2_21,
n2_22,
n2_23,
n2_24,
n2_25,
n2_26,
n2_27,
n2_28,
n2_29,
n2_30,
n2_31,
n2_32,
n2_33,
n2_34,
n2_35,
n2_36,
n2_37,
n2_38,
n2_39,
n2_40,
n2_41,
n2_42,
n2_43,
n2_44,
n2_45,
n2_46,
n2_47,
n2_48,
n2_49,
n2_50,
n2_51,
n2_52,
n2_53,
n2_54,
n2_55,
n2_56,
n2_57,
n2_58,
n2_59,
n2_60,
n2_61,
n2_62,
n2_63,
n2_64,
n2_65,
n2_66,
n2_67,
n2_68,
n2_69,
n2_70,
n2_71,
n2_72,
n2_73,
n2_74,
n2_75,
n2_76,
n2_77,
n2_78,
n2_79,
n2_80,
n2_81,
n2_82,
n2_83,
n2_84,
n2_85,
n2_86,
n2_87,
n2_88,
n2_89,
n2_90,
n2_91,
n2_92,
n2_93,
n2_94,
n2_95,
n2_96,
n2_97,
n2_98,
n2_99]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def node2 (j : Fin 100) := nodes2.getD j.val default
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n3_0 := fastNode (stock3 ⟨0,by decide⟩) #[0x402800,
0x805000,0xc08048,0x100b000,0x140e039,0x2022001,0x4042802,0x804b000,0x884e000,0xa055809,0xc05f007,0x10063003,
0x12069808,0x20076800,0x2047981c,0x2087b800,0x20c7d850,0x2107f000,0x21481841,0x40097800,0x4089a800,0x4109d800,
0x440ad006,0x800b2800,0x840be805,0x1000c9804,0x1008cd00b,
0x1010cf00a]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n3_1 := fastNode (stock3 ⟨1,by decide⟩) #[0x202801,
0x405000,0x80b000,0x202200c,0x404280d,0x804b000,0x844e000,0xa05581f,0xc05f012,0x1006300e,0x1206981e,0x20076800,
0x20279858,0x2047b800,0x2087f000,0x40097800,0x4049a800,0x4089d800,0x440ad011,0x800b2800,0x840be810,0x1000c980f,
0x1004cd049,
0x1008cf03a]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n3_2 := fastNode (stock3 ⟨2,by decide⟩) #[0x202802,
0x405000,0x80b000,0x102200d,0x4042813,0x804b000,0x844e000,0x905582e,0xc05f020,0x10063014,0x1106982d,0x20076800,
0x20279859,0x2047b800,0x2087f000,0x40097800,0x4049a800,0x4089d800,0x440ad01a,0x800b2800,0x840be819,0x1000c9815,
0x1004cd04a,
0x1008cf03b]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n3_3 := fastNode (stock3 ⟨3,by decide⟩) #[0x202803,
0x405000,0x80b000,0x102200e,0x2042814,0x404b000,0x444e000,0x5055833,0x605f02a,0x10063016,0x1106982f,0x14074821,
0x15075035,0x20076800,0x2027985a,0x2047b800,0x2087f000,0x40097800,0x4049a800,0x4089d800,0x420ad023,0x800b2800,
0x820be822,0x1000c9817,0x1004cd04b,
0x1008cf03c]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n3_4 := fastNode (stock3 ⟨4,by decide⟩) #[0x202804,
0x405000,0x80b000,0x102200f,0x2042815,0x404b000,0x444e000,0x5055834,0x605f02b,0x8063017,0x9069831,0x10076800,
0x1027985c,0x1047b800,0x1087f000,0x20097800,0x2049a800,0x2089d800,0x220ad027,0x400b2800,0x420be825,0x1000c9818,
0x1004cd04c,0x1008cf03d,0x1100e801d,0x1104e9051,0x1108ea042,0x1200ec01b,0x1204ec84e,
0x1208ed03f]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n3_5 := fastNode (stock3 ⟨5,by decide⟩) #[0x202805,
0x405000,0x80b000,0x1022010,0x204b000,0x4063022,0x5069837,0x8076800,0x827985d,0x847b800,0x887f000,0x10097800,
0x400be824,0x420c582c,0x500c9028,0x800c9825,0x804cd053,
0x808cf044]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n3_6 := fastNode (stock3 ⟨6,by decide⟩) #[0x202806,
0x405000,0x80b000,0x1022011,0x204b000,0x244e000,0x4063023,0x5069838,0x8076800,0x827985e,0x200ad026,0x400b2800,
0x800c9827]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n3_7 := fastNode (stock3 ⟨7,by decide⟩) #[0x202807,
0x405000,0x80b000,0x1022012,0x405f029,0x806302a,0x10076800,0x1027985f,0x1087f000,0x20097800,0x2049a800,
0x400b2800,0x800c982b,
0x808cf045]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n3_8 := fastNode (stock3 ⟨8,by decide⟩) #[0x202808,
0x405000,0x80b000,0x104282d,0x204b000,0x8069830,0xa075036,0x10076800,0x10279860,0x1047b800,0x1087f000,
0x20097800,0x2049a800,0x2089d800,0x210ad038,0x400b2800,0x410be837,0x800c9831,0x804cd054,
0x808cf046]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n3_9 := fastNode (stock3 ⟨9,by decide⟩) #[0x202809,
0x405000,0x80b000,0x104282e,0x4055832,0x8063033,0x10076800,0x10279861,0x1087f000,0x20097800,0x2089d800,
0x400b2800,0x800c9834,
0x808cf047]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n3_10 := fastNode (stock3 ⟨10,by decide⟩) #[0x20280a,
0x405000,0x82203a,0x104283b,0x204b000,0x2855847,0x305f045,0x406303c,0x4869846,0x8076800,0x847b800,0x10097800,
0x1049a800,0x200b2800,0x210be844,0x800cf03e,0x804d2055,0x880ea043,0x884eb057,0x900ed040,
0x904ed856]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n3_11 := fastNode (stock3 ⟨11,by decide⟩) #[0x20280b,
0x40b000,0x822049,0x104284a,0x204b000,0x406304b,0x4869854,0x8076800,0x847f000,0x10097800,0x1049d800,0x200b2800,
0x210be853,0x800cd04d,0x880e9052,
0x900ec84f]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n3_12 := fastNode (stock3 ⟨12,by decide⟩) #[0x205000,
0x40b000,0x822058,0x1042859,0x204b000,0x2855861,0x305f05f,0x406305a,0x4869860,0x1007985b,0x1027d863,0x10481862,
0x20097800,0x210ad05e,0x400b2800,0x410be85d,
0x800c985c]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def nodes3 : Array Node := #[n3_0,
n3_1,
n3_2,
n3_3,
n3_4,
n3_5,
n3_6,
n3_7,
n3_8,
n3_9,
n3_10,
n3_11,
n3_12]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def node3 (j : Fin 13) := nodes3.getD j.val default
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def n4_0 := fastNode (stock4 ⟨0,by decide⟩) #[0x202800,
0x405000,0x80b000,0x1022001,0x2042802,0x404b000,0x444e000,0x5055809,0x605f007,0x8063003,0x9069808,0x10076800,
0x1027980c,0x1047b800,0x1087f000,0x20097800,0x2049a800,0x2089d800,0x220ad006,0x400b2800,0x420be805,0x800c9804,
0x804cd00b,
0x808cf00a]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def nodes4 : Array Node := #[n4_0]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def node4 (j : Fin 1) := nodes4.getD j.val default
end Unit124102.Frontier

namespace Unit124102.Triangle
open Unit124102.FastBank Unit124102.Digits Unit124102.FiniteModel Unit124102.Packed
theorem gate_comm (op : Bool) (a b : Wire) : gate op a b = gate op b a := by
  cases op <;> simp [gate,bin,Nat.or_comm,Nat.and_comm]
theorem accept_comm (fn m out) (a b : Wire) (op : Bool) : accept fn m out a b op = accept fn m out b a op := by
  simp only [accept,gate_comm op b a]
  rw [Bool.or_comm ((gate op a b).raw == a.raw) ((gate op a b).raw == b.raw)]
theorem symmetric (fn ps) (a b : Row) : pair fn ps a b = pair fn ps b a := by
  unfold pair
  rw [Nat.add_comm b.bits a.bits]
  cases hs : scan ps (a.bits+b.bits) with
  | none => simp [hs]
  | some v => simp only [hs]; rw [accept_comm fn _ _ b.signal a.signal false,accept_comm fn _ _ b.signal a.signal true]
theorem diagonal (fn ps) (a : Row) : pair fn ps a a = true := by
  unfold pair
  cases h : scan ps (a.bits+a.bits) <;> simp [h,accept,gate,bin]
def check (f : Row → Row → Bool) : List Row → Bool
  | [] => true
  | a::xs => xs.all (f a) && check f xs
theorem complete {f : Row → Row → Bool} (sym : ∀ a b, f a b = f b a) (diag : ∀ a, f a a=true)
    (xs : List Row) (ok : check f xs=true) : xs.all (fun a => xs.all (f a))=true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    apply List.all_eq_true.mpr
    intro e he
    apply List.all_eq_true.mpr
    intro v hv
    rcases List.mem_cons.mp he with rfl|h
    · rcases List.mem_cons.mp hv with rfl|m
      · exact diag _
      · exact List.all_eq_true.mp head v m
    · rcases List.mem_cons.mp hv with rfl|m
      · rw [sym]; exact List.all_eq_true.mp head e h
      · exact List.all_eq_true.mp (List.all_eq_true.mp (ih tail) _ h) _ m
theorem verified {fn ps bank} (ok : check (pair fn ps) (bank.map rowOf) = true) :
    verifiedRows fn ps bank = true :=
  complete (symmetric fn ps) (diagonal fn ps) _ ok
end Unit124102.Triangle
namespace Unit124102.Frontier
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.Boundary Unit124102.Digits Unit124102.FastBank
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_0 : Valid n2_0 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_1 : Valid n2_1 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_2 : Valid n2_2 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_3 : Valid n2_3 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_4 : Valid n2_4 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_5 : Valid n2_5 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_6 : Valid n2_6 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_7 : Valid n2_7 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_8 : Valid n2_8 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_9 : Valid n2_9 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_10 : Valid n2_10 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_11 : Valid n2_11 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_12 : Valid n2_12 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_13 : Valid n2_13 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_14 : Valid n2_14 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_15 : Valid n2_15 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_16 : Valid n2_16 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_17 : Valid n2_17 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_18 : Valid n2_18 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_19 : Valid n2_19 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_20 : Valid n2_20 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_21 : Valid n2_21 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_22 : Valid n2_22 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_23 : Valid n2_23 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_24 : Valid n2_24 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_25 : Valid n2_25 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_26 : Valid n2_26 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_27 : Valid n2_27 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_28 : Valid n2_28 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_29 : Valid n2_29 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_30 : Valid n2_30 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_31 : Valid n2_31 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_32 : Valid n2_32 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_33 : Valid n2_33 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_34 : Valid n2_34 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_35 : Valid n2_35 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_36 : Valid n2_36 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_37 : Valid n2_37 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_38 : Valid n2_38 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_39 : Valid n2_39 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_40 : Valid n2_40 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_41 : Valid n2_41 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_42 : Valid n2_42 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_43 : Valid n2_43 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_44 : Valid n2_44 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_45 : Valid n2_45 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_46 : Valid n2_46 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_47 : Valid n2_47 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_48 : Valid n2_48 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_49 : Valid n2_49 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_50 : Valid n2_50 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_51 : Valid n2_51 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_52 : Valid n2_52 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_53 : Valid n2_53 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_54 : Valid n2_54 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_55 : Valid n2_55 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_56 : Valid n2_56 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_57 : Valid n2_57 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_58 : Valid n2_58 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_59 : Valid n2_59 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_60 : Valid n2_60 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_61 : Valid n2_61 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_62 : Valid n2_62 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_63 : Valid n2_63 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_64 : Valid n2_64 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_65 : Valid n2_65 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_66 : Valid n2_66 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_67 : Valid n2_67 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_68 : Valid n2_68 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_69 : Valid n2_69 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_70 : Valid n2_70 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_71 : Valid n2_71 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_72 : Valid n2_72 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_73 : Valid n2_73 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_74 : Valid n2_74 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_75 : Valid n2_75 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_76 : Valid n2_76 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_77 : Valid n2_77 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_78 : Valid n2_78 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_79 : Valid n2_79 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_80 : Valid n2_80 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_81 : Valid n2_81 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_82 : Valid n2_82 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_83 : Valid n2_83 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_84 : Valid n2_84 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_85 : Valid n2_85 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_86 : Valid n2_86 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_87 : Valid n2_87 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_88 : Valid n2_88 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_89 : Valid n2_89 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_90 : Valid n2_90 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_91 : Valid n2_91 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_92 : Valid n2_92 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_93 : Valid n2_93 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_94 : Valid n2_94 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_95 : Valid n2_95 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_96 : Valid n2_96 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_97 : Valid n2_97 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_98 : Valid n2_98 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok2_99 : Valid n2_99 (by decide) stock1 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok3_0 : Valid n3_0 (by decide) stock2 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok3_1 : Valid n3_1 (by decide) stock2 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok3_2 : Valid n3_2 (by decide) stock2 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok3_3 : Valid n3_3 (by decide) stock2 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok3_4 : Valid n3_4 (by decide) stock2 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok3_5 : Valid n3_5 (by decide) stock2 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok3_6 : Valid n3_6 (by decide) stock2 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok3_7 : Valid n3_7 (by decide) stock2 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok3_8 : Valid n3_8 (by decide) stock2 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok3_9 : Valid n3_9 (by decide) stock2 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok3_10 : Valid n3_10 (by decide) stock2 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok3_11 : Valid n3_11 (by decide) stock2 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok3_12 : Valid n3_12 (by decide) stock2 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem ok4_0 : Valid n4_0 (by decide) stock3 := by
  exact ⟨by decide +kernel,Triangle.verified (by decide +kernel),by decide +kernel⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem all2 (j : Fin 100) : Valid (node2 j) (by decide) stock1 := by
  fin_cases j
  · exact ok2_0
  · exact ok2_1
  · exact ok2_2
  · exact ok2_3
  · exact ok2_4
  · exact ok2_5
  · exact ok2_6
  · exact ok2_7
  · exact ok2_8
  · exact ok2_9
  · exact ok2_10
  · exact ok2_11
  · exact ok2_12
  · exact ok2_13
  · exact ok2_14
  · exact ok2_15
  · exact ok2_16
  · exact ok2_17
  · exact ok2_18
  · exact ok2_19
  · exact ok2_20
  · exact ok2_21
  · exact ok2_22
  · exact ok2_23
  · exact ok2_24
  · exact ok2_25
  · exact ok2_26
  · exact ok2_27
  · exact ok2_28
  · exact ok2_29
  · exact ok2_30
  · exact ok2_31
  · exact ok2_32
  · exact ok2_33
  · exact ok2_34
  · exact ok2_35
  · exact ok2_36
  · exact ok2_37
  · exact ok2_38
  · exact ok2_39
  · exact ok2_40
  · exact ok2_41
  · exact ok2_42
  · exact ok2_43
  · exact ok2_44
  · exact ok2_45
  · exact ok2_46
  · exact ok2_47
  · exact ok2_48
  · exact ok2_49
  · exact ok2_50
  · exact ok2_51
  · exact ok2_52
  · exact ok2_53
  · exact ok2_54
  · exact ok2_55
  · exact ok2_56
  · exact ok2_57
  · exact ok2_58
  · exact ok2_59
  · exact ok2_60
  · exact ok2_61
  · exact ok2_62
  · exact ok2_63
  · exact ok2_64
  · exact ok2_65
  · exact ok2_66
  · exact ok2_67
  · exact ok2_68
  · exact ok2_69
  · exact ok2_70
  · exact ok2_71
  · exact ok2_72
  · exact ok2_73
  · exact ok2_74
  · exact ok2_75
  · exact ok2_76
  · exact ok2_77
  · exact ok2_78
  · exact ok2_79
  · exact ok2_80
  · exact ok2_81
  · exact ok2_82
  · exact ok2_83
  · exact ok2_84
  · exact ok2_85
  · exact ok2_86
  · exact ok2_87
  · exact ok2_88
  · exact ok2_89
  · exact ok2_90
  · exact ok2_91
  · exact ok2_92
  · exact ok2_93
  · exact ok2_94
  · exact ok2_95
  · exact ok2_96
  · exact ok2_97
  · exact ok2_98
  · exact ok2_99
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem initial2 (j : Fin 100) : (node2 j).xs = stock2 j := by fin_cases j <;> rfl
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem lower2 (j : Fin 100) (h : possible keep 2 (stock2 j : Bag)) :
    ∃ z : Fin 1341, possible keep 1 (stock1 z : Bag) := by
  have valid := all2 j
  rw [←initial2 j] at h
  exact descend (by decide) valid.1 valid.2.1 valid.2.2 h
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem all3 (j : Fin 13) : Valid (node3 j) (by decide) stock2 := by
  fin_cases j
  · exact ok3_0
  · exact ok3_1
  · exact ok3_2
  · exact ok3_3
  · exact ok3_4
  · exact ok3_5
  · exact ok3_6
  · exact ok3_7
  · exact ok3_8
  · exact ok3_9
  · exact ok3_10
  · exact ok3_11
  · exact ok3_12
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem initial3 (j : Fin 13) : (node3 j).xs = stock3 j := by fin_cases j <;> rfl
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem lower3 (j : Fin 13) (h : possible keep 3 (stock3 j : Bag)) :
    ∃ z : Fin 100, possible keep 2 (stock2 z : Bag) := by
  have valid := all3 j
  rw [←initial3 j] at h
  exact descend (by decide) valid.1 valid.2.1 valid.2.2 h
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem all4 (j : Fin 1) : Valid (node4 j) (by decide) stock3 := by
  fin_cases j
  · exact ok4_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem initial4 (j : Fin 1) : (node4 j).xs = stock4 j := by fin_cases j <;> rfl
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem lower4 (j : Fin 1) (h : possible keep 4 (stock4 j : Bag)) :
    ∃ z : Fin 13, possible keep 3 (stock3 z : Bag) := by
  have valid := all4 j
  rw [←initial4 j] at h
  exact descend (by decide) valid.1 valid.2.1 valid.2.2 h
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem reach (h : possible keep 4 (start : Bag)) : ∃ j : Fin 1341, possible keep 1 (stock1 j : Bag) := by
  have source : stock4 0 = start := by decide +kernel
  obtain ⟨a,ha⟩ := lower4 0 (source.symm ▸ h)
  obtain ⟨b,hb⟩ := lower3 a ha
  exact lower2 b hb
end Unit124102.Frontier

namespace Unit124102.Frontier
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.Boundary Unit124102.Digits Unit124102.FastBank
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def dictionary : Nat := 0x2944451ba0008ca2058a622f400031c87e15428e43f1ae000847203aa02504218a5497a25800088e31959071178c00046b30ed76527237400101430151a09c7d9000160243c000b55b2aa94d96f8e58a70b7c70002250c64774b79f64c9a9a2f182942138960001603055d5cb4e154ba894118a1572d38140004038c04330f7a000aa894108629525389600016eb855d55b4e35c5003411080d52538140ee96e3ec8000b5d31ebb29b91ba00719f8010ed10e3ec8000b5131e2ba5b903428719f8991438cfc4b1a5027e258000fb410300070321a8003829cd5465272068000fa81033452c27c10a80514650d14809f0429a13f18e30520278000004d0c04d14909f0460a484f003031828c5326a48c48150c909f040001283015001827c12e29013e08000254602a86304f82000097180ae28c13e09d0c60a314d06404f006431827c13401014219631246240e8a40510868018288434384fc4c9941845f34e8a3051087452c28840e29613e08d0cf09f040011067a10007c33cd8a20514651701208b14b8090440a0001810808003c2a26400023060260a88430068520288400004c8c04a0c60a210386304f825052027c11428c1442070530a31428213f18e1c51827c10000c3840400066820260a58430000025a083800043921d700608b14a803044867401822c500016a042dd0c908b146b413cfb26833c27803a29c13c01a3427e264b289411201440a28d00a084fc66970120911460030470a3053827801829e13c01d1510a10cd0a704f003032427801800c1462850027a33060a584f006507117cd326308be6963534624000098a129000454085ba19e12228d68271f64000d8292b000181487b253033e3800061182ac8e90d114694092615320a41421991d22e2280001329010c009e8550aa04f46b9714b09e0022813d12c1c01824c106084fc2a855027e35c000f3410115a09c8dd2c00c1442170060a3140b41249b211409f8963a0241462800025d30600013ae0900085408380004eb61c100279f64a829850862832428840003e1923c70c909f04000132d872801827042a02413618000259306c8e99711400008c3c386084fc2c840427e2640011064950000996009419213820c0cf09800e88c0518a1540938d700004ba40570530a31460a884f0000079408082d04f3ec9a0427e164d0213f13215a09e8dd3a29613c01d14b0a10c2b41431ba15a0a28dd0000450c0400022890eb8290518a7401828c500004aa60d900609f04e8648518a64a60b7c72a00c1421835027a154a86484f0054148284306a04fc2a9d0180a3140010b29ab00018d2cc8004638c6450021a3303b4138fb20004ca25580026204a40020653520009861290d409385500044a1c84001169c42000fb471b29409389600044a1054001f6881e0b4138fb24140938960000cb263c001f5986600102cc355194dc81a2c60c8c481a5494e050000fa871b0004564cd8003ea103d930645f3422812712c0002da70ab4ab69c0a000223062a5183231200007833cc8003e00c3c00021c602380304f820002d64c78003e60c3c730645f34c94e16f8e58748b88a1400c1442170120a3140011003155874cb88a00004aa40550120a10c606784f00
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def wordPool : Nat := 0x12c4060886710958687c304e1000a9810612c4060886710958687c304e1000a9810612c4060886710958687c304e1000a983266104344236208000062032e1a1a0c12220b0221210000941056104344236208000064032e1a100c0c2208c322a100009410559046d4216208000073033088230c8b86840301210000931052e1a100c0c2208c321210000741052e1a100c0c2208c321210000941052e1a100c0c2208c321210000941052e1a100c0c2208c321210000a41052e1a100c0c22050321210000841052e1a100c0c2208c321210000a4105565a2708933208c322018000a91052e1a100c0c2208c321210000a51055a84110221208000085032e1a100c0c220503212100009610580434c221208000085032e1a100c12220b0221210000a530580418c22fc08000085032e1a100c0c22050321210000963058043482212080000850312c4060886710958687c304e1000a98326f8812c5052881b08940689c3024100ba985472e1a100c0c2208c321210000a63252e1a100c0c22050321210000963252e1a100c0c2205032121000096325161a030c10a21e422101000094105161a030c10a21e422101000084305161a030c0b2207c32101000094105161a030c0b2207c32101000093105161a030c0b2207c32101000084105565a2708913207c32061800087105161a030c0b2207c32101000074105161a030c0b2207c32101000094105161a030c0b2207c32101000094105161a030c0b2207c321010000a4105161a030c0b2205032101000084105161a030c0b2207c321010000a4105565a2708913207c320618000a9105161a030c0b2207c321010000a51052a04110226e0800008503161a030c0b2205032101000085105161a030c0b22050321010000961052a0434c226e0800008503161a030c10a21e4221010000a530538418c22100800008503161a030c10a208022101000085305161a030c0b220503210100009630538434822100800008503161a030c0b2207c321010000a6305161a030c0b2205032101000096305161a030c0b22050321010000963053f047f71ae41108b204032e2180087510637047e0e2fa0d08c2040420e20007521061da13100c852202423d8100007310538418c23d6080000730335c47c51afa110532024326e1800432106384348221008000073037c88be055ef13f6118522024226e100854310738418c2210080000750338434822100800008503161a030c052202422101000085105f08f78583ae2671508c20684206200a932107161a030c052202422101000085105161a030c052202422101000085105161a030c0522024221010000851051ea1af30888b206832061800083105161a030c0522024221010000841051e85af308853202432101800043105161a030c0522024221010000641051e85af308853202432101800043105161a030c052202422101000074105161a030c052202422101000094105161a030c052202422101000084105161a030c052202422101000085105161a030c052202422101000095105161a030c0522024221010000a510537847e51a671108b206832061800ba2106161a030c0522024221010000a61053843482210080000850337047e0e2e10d08c2040420e2000863106dc16788cbc257c223cd1108d2040520e289863210838418c23d6080000840338418c221008000084033bc35ae23d41105320243210180054210638418c221008000064033843482210080000840335835dc23d4110532024321018005421063843482210080000740338418c221008000084036e08d9c55c82bd40d08c2040420e2009862107161a030c0522024221010000a61052a0434c226e0800008503161a030c052202422101000085105161a030c052205422101000085105161a030c05220242210100009610538418c221008000075033884344226e0800007503161a030c05220242210100008610538418c221008000086031da13100c852202423d8100008510538418c23d6080000850338418c23d60800009603161a030c052202422101000096105161a030c052202422101000096105161a030c052205422101000085105161a030c052205422101000085105161a030c0522054221010000851051d45ae80888b204032061800083105161a030c052205422101000084105161a090888b2040320618000841051d21ae808853205432101800043105161a030c052205422101000074105161a030c052205422101000094105161a030c052205422101000084105161a030c052205422101000085105161a030c052205422101000095105161a030c0522054221010000a5105504456a3270d08c204042062000a92106161a030c0522054221010000a61052a0434c226e080000850339c45cc1cdb0d08c204042a820008621065045b823e30d08c204042062000862106161a030c0522024221010000841052a04110226e0800008403161a090888b204032061800084105161a090888b2040320618000841052a04110226e0800008403161a030c0522024221010000841056b88d2c55c82ce3110532024326e1808542107161a030c052202422101000084105161a030c052202422101000084105161a030c052202422101000084105d711f28a92c65c834e311053202432101896542108161a030c052202422101000074105161a030c052202422101000094105161a030c0522024221010000841052a0434c226e080000840335c47c51ae1110532024326e18005431066b88c9c55c02cdb110532024326e18065421076a88c9c55c02cdb110532024326e18065421072a0434c226e08000074036b88c9c55c02cdb110532024326e1806542107161a030c052202422101000084105161a030c052202422101000094105161a030c0522024221010000a41052a04110226e0800008403161a030c0522024221010000a41055035bc234b1108b204032061800ba2106161a030c052202422101000086105161a030c052202422101000096105161a030c052202422101000096105161a030c052202422101000096105504456a3270d08c204042062000a92106161a030c0522024221010000a6105161a030c0522024221010000a6105161a030c052202422101000096105161a030c0522024221010000961055045b823db0d08c20404206200097210637c35bc23dd1108b204032061800a921065045b823db0d08c204042062000972106161a030c052202422101000095105161a090888b204032061800095105161a030c0522024221010000951058035ae23d411053202432101800653106161a030c052202422101000075105161a030c052202422101000095105161a030c05220242210100009510536835b223d811053202432101800a531068035ae23d4110532024321018006531068035ae231b1105320243210180065310635835aa23d411053202432101800653106161a030c052202422101000085105161a030c052202422101000085105161a030c052202422101000085105161a030c052202422101000085105504456a3270d08c204042062000a92106161a030c0522024221010000a5105161a030c0522024221010000a5105161a030c052202422101000085105161a030c0522024221010000a5105161a030c052202422101000095105161a030c052202422101000095105161a030c0522024221010000a5105161a030c0522024221010000b5105504456a3270d08c204042062000a92106504456a3270d08c204042062000ba2106504456a3270d08c204042062000ba2106161a030c0522024221010000a6105161a030c0522024221010000b6105504456a3270d08c204042062000ba2106161a030c0522024221010000b7105161a030c052205422101000096105161a030c0522024221010000961052a04110226e0800009603161a030c0522024221010000a7105161a030c052205422101000086105161a030c0522024221010000861052a04110226e0800008603161a030c0522024221010000971052a0434c226e0800009603161a090888b204032061800096105161a090888b204032061800096105161a090888b204032061800096105161a090888b2040320618000a7105161a030c0522054221010000a6105161a030c0522024221010000a5105161a030c0522024221010000a6105161a030c0522024221010000b6105161a030c0522024221010000b7105161a030c0522024221010000b7105161a030c05220242210100009610538418c22100800009603161a030c0522024221010000a71052a04110226e0800009603161a030c05220242210100009610538434822100800009603161a030c0b220503210100009630561043442362080000742359046d4216208000085233088140c8b8684030fc100009632566186a0d2784704210008000321056618320d2784704200008000521056618320d27847042100080004210519841a08820089d068d8301810007641066618320d27846f8218e08000632056618320d60046fc2100080006320513c18630d278467c2188080007320514218630d5e846f021000800073205183104202d1081044cc210008007652061a1119e43cd0c9f08a844100100065210630a1a1119c43cd0c81088cc4100100765210766186a0d2784704200008000543055b841182370080000320319888140caa86a84316e100006410518419888270c9d068043072100076410643104202d1086844302100080074320643168208d11068466c218e08007632064316620b2110684430210008007632064315e208d1127846b4200008007632064315e204411278472c210008006532064408e88271086868303100100053210618408e882310868683031881000543106284408e8814108686a80318e1000543106284408e881f108686a80318e100054310618408e88231086868303188100054310688018508e8827108686830318e1006543107168460821300800007303860184104282d14868443021000807654307860184104282d1486844302100080765430788018508e88271086868303100100654310788018508e88271086868303100100654310788018508e88271086868303100100654310788018508e88271086868303100100654310788018508e8827108686830318e100654310788018508e88271086868303100100654310788018508e88271086868303100100654310786278400a28c815068466c218e080987430786018410428811486844302100080987430786278413a28c815068466c218e080987430786018410428811486844302100080987430786278400a28ca162784724218e080987430712c4060886710958687c304e1000a9821686018411228c8150684430218e08098743078601841042881148684430210008098743072693132880d0d63028b03330100004320686018411028811486844302100080987430718408e881410868683031881000643106284408e8814108686a8031001000643106284408e8814108686a803100100064310618408e881410868683031001000643106284408e8814108686a8031001000643106284408e8814108686a8031001000643106284408e8814108686a803100100064310618408e88141086868303188100064310618408e881410868683031061000643106284408e8814108686a8031001000643106278300a209c11068466c218808009843062843186208110868468021000800984306278313a209c11068466c218808009843062843186208110868468021000800984306278300a20aa11a7847142188080098430618408e8814108686830318810008431062843186208110868468021000800984306284408e8814108686a803100100084310616846082130080000830388018508e88271086868303100100764310788018508e88271086868303100100764310788018508e88271086868303100100764310788018508e88271086868303100100764310788018508e882710868683031001007643107183104202d108104404210008008763068e88140c9f06a843100100007310518408e88270c810680431001000873106860184104282d14868443021000808765407284408e8814108686a803100100075410688018508e88271086868303100100875410743146204411068466c2000080087540686278400a289c15068466c2000080a9865074300c2044110684430210008008754061c841182284080000540386018410428811486844302100080a986507860184104282d1486844302100080876540728440d088200c8686a80310010007543068801850d088200c8686830310010087543076618320d278467c2000080007540586278413a289c15068466c2000080a9865076618320d0684430210008000754051a110c081b060d43268080007540586018410428811486844302100080a98650712c4060886710958687c304e1000a98326f8812c5052881b08940689c3024100ba985477c4052881b08940689c3024100098743688018508e88271086868303000100986530751880f0501e81c21081068cc3000100876210766186a0d5d846e82000080004320566186a0d2784704200008000432056618320d60046fc200008000632056618320d278467c200008000532056618320d5d846e8200008000532056618320d2784704200008000532056618320d278467c20000800075405158c1100c9e86a7830661000087105e8346c18661055a04242218100087510619840c823740800007503278307820aa1181044cc2000080098730618401e81101081068cc3000100087310666186a0d5d846e8200008000543056618320d60046fc200008000743056618320d60046fc200008000743056618320d27846f820000800074305308014501e81101081068043000100987310713c18630d5d846e82090080006430514218630d5e846f02000080008430514218630d5e846f02000080008430513c18630d278467c2000080008430514401e81100c9f06a84300010009831066618320d278467c200008000643056618320d5d846e820000800064305278401e811010810680430001000763106278401e81101081068cc300010007631066618320d5d846e820000800064305278401e81101081068cc3000100076310618401e81101081068cc300010007631061e81100c9f06a78300010000731051e81100c9f06a8430001000073105278401e81101081068cc30001000873106278307820aa1181044cc2000080098730618401e81101081068cc30001000873106278401e81101081068cc30001000983106278401e811010810680430001000983106278401e81101081068cc3000100098410643146204411068466c2000080087540686278400a289c15068466c2000080a9865076618320d068443020000800075405104300c2063110684430200008008754066618320d06844302000080008650586278400a28aa1627846b42000080a98650788018501e81090c8686830300010098651071568109089d06804313610000531055b8411823700800004303288236e10a10c5c8810c43700800984306aa1aa10c55a0454236e10000751051841568115089d068043072100087510622846d82018080000750316018440c9d04404213608000875051830702040111d046d8201808009875065188014501e81b51081068043000100987310743160205111068466c200008006543064401e81090c8686a6c300010005431064401e81090c8686830300010005431064316620b21106844302000080087430643168204411068466c20000800874306862cc400a283f160684430200008098743074316620b21106844302000080087430688014501e81090c8686830300010097431071e81090c8686a6c300010000431051e81090c8686a6c300010000431051e81090c8686a6c3000100004310518401e81090c86868303000100084310614618440d068466c200008000843054313a209c11068466c2000080096430688014501e81b10ca786ab4300010096431074401e81090c868683030001000643106882c0501e81090c8686a6c3000100764310743160204411068466c200008007643064401e81090c8686a6c300010006431064401e81090c8686a6c3000100064310643160204411068466c200008007643064315e20441127846b8200008007643064401e81090c8686a6c300010006431064300a209c11068466c200008009643064401e81090c8686830300010006431064401e81090c8686a6c300010006431068e88270c81068043000100007320586278413a289c15068466c2000080a98650786278400a28aa1627846b42000080a98650788018501e81090c868683030001009865107158c1100c9e86a783002100009810527841568109089d068043136100098610630801451568109089d068043018100a986107278300a209c109d0440421360800a9860630801451568109089d068043018100a98610727841568109089d068043136100098610630801451568109089d068043018100a986107278300a209c109d0440421360800a98606e8340218061055a042422181000986106144158c1100c9e8681830021000a98106e83402189e1055a042423361000986106278300a20aa11810440420000800a98406278401e81101081068cc30001000984106278309220aa11810440420000800a9840618401e811010810680430001000984106278401e81090c8686a6c3000100065410618401e81090c868683030001000654106284401e81090c8686a803000100065410688278501e81090c8686a6c3000100765410729d314c810d0d52828243348100005410688278501e81090c8686a6c3000100765410788278501e81090c8686a6c3000100765410788278501e81090c8686a6c3000100765410788018501e81090c868683030001007654107269314c810d0d52828243348100005410688018501e81090c86868303000100765410788018501e81090c86868303000100765410788018501e81090c86868303000100765410788018501e81090c86868303000100765410788018501e81090c868683030001007654107110030a014601e81090c8686830300010a985410886278400a289c15068466c2000080a985407110030a014601e81090c8686830300010a9854108110030a0c4601e81090c8686830300010a985410886278413a289c15068466c2000080a9854073088230c8b86840301210000952153088230c8b86840301210000952153088230c8b86840301210000a5215110030a2a4601e81090c8686830300010a9854108308014501e81101081068043000100a9841072e1a100c0c2208c321210000a52153088140c8b8684030121000095215860184150289c1506844302000080a985407278414c81090c8686a6c30901000754106278401e81090c8686a6c30001000754106278401e81090c8686a6c30001000754106278401e81090c8686a6c30001000754106278401e81090c8686a6c3000100075410618401e81090c868683030001000754106284401e81090c8686a8030001000754106284401e81090c8686a803000100075410618401e81090c868683030001000754106284401e81090c8686a8030001000754106284401e81090c8686a8030001000754106278401e81090c8686a6c300010009541065088014501e81090c8686a803000100a954107278300a209c11068466c20000800a954065088014501e81090c8686a803000100a95410750880c4501e81090c8686a803000100a954107278313a209c11068466c20000800a95406284401e81090c8686a803000100095410614401e81100c9f06a8430001000a9410618401e81090c8686830300010009541064401e81090c8686a6c300010007541064300a209c11068466c20000800a754064313a209c11068466c20000800a754064401e81090c86868303000100075410688278501e81090c8686a6c30001008754107278401e811010810680430001000874106278401e81101081068043000100087410688278501e81090c8686a6c3000100875410788278501e81090c8686a6c3000100875410729d314c810d0d52828243348100005410688278501e81090c8686a6c3000100875410788278501e81090c8686a6c30001008754107269314c810d0d52828243348100005410688018501e81090c86868303000100875410788018501e81090c868683030001008754107278401e81101081068043000100087410618401e8110108106804300010008741064cc8230c959689c222018000a92151e81100c9f06a78300010000841051e81100c9f06a8430001000084105278401e81101081068043000100098410618401e811010810680430001000984106278401e811010810680430001000a9410688278501e81090c8686a6c3000100876510788018501e81090c8686830300010087651073088230c8b86840301210000a6215278401e81090c8686a6c30001000865106284401e81090c8686a803000100086510688278501e81090c8686a6c3000100986510788018501e81090c868683030001009865107278401e811010810680430001000a9510688278501e81090c8686a6c3000100a9761071c84118228408000065038218450d0684430200008000865054300c204411068443020000800986506110030a014601e81090c8686830300010ba97610843146204411068466c2000080098650686278400a289c15068466c2000080ba9760751044e420021806101d8a10c5284080a9865072086018407028401586844302000080a98650786018400a283f1606844302000080a986507110030a014601e81090c8686830300010ba9761084401e81090c8686a6c3000100075410688278501e81090c8686a6c3000100876510788018501e81090c86868303000100876510748882c088b86840301210000a6415278401e81090c8686a6c30001000865106284401e81090c8686a803000100086510688278501e81090c8686a6c3000100986510788018501e81090c868683030001009865107278401e811010810680430001000a9510688278501e81090c8686a6c3000100a97610788278501e81090c8686a6c3000100a9761071a110c081b060d4326808000865056618320d068443020000800086505110030a0c4601e81090c8686830300010ba9761086618320d278467c2000080008650586278413a289c15068466c2000080ba976073088230c8b86840301210000a63259a704cb403446362a29a8890a4b04530180765430825d90ce219609960465441281800b97406124c84b0cbe16848232618000b8405f85a1908c93212c332218000b74052e1a100c0c2208c321210000a74354a131208933208c322018000b94352e1a100c0c2208c321210000b84352e1a100c12220b0221210000b86352e1a100c0c2208c321210000b854588018508e88271086868303100100986530788018501e81090c86868303000100a976307308014501e81101081068043000100a985307308014501e81101081068043000100ba9630718310420811081044cc2100080087620666186a0d0684430210008000432056618320d0684430200008000632056618320d0684430210008000532056618320d0684430210008000532056618320d0684430210008000754051a110c081b060d43268080007540578188b0d1e8456c206608000876058c1070c9e86818306610000871058c1030c9e86998306c1000087105e8226c10660c328822842180800987506e8226c10660c328822c46180800987506e8346c1866100720420221810008751061b040d4226808000073031a110c081b061bc326808000543056c18350c8684430206808000743051a110c081b060d4326808000743051a110c0833061b032da08000643051a110c0833061b0326808000843051a110c0833061b0326808000843051a110c081b060d432680800064305e834b8185b102d2042022b21000764106e8346c1866100720420221810007641061a110c081b060d432680800064305e8346c186610072042022181000765106e8346c186610072042022181000765106161a030c10a21e422101000095215aa1a660c072042022181000075105aa1a660c072042022181000075105e8346c186610072042022181000875106e8226c10660c328822842180800987506e8346c1866100720420221810008751068c1030c9e86998306c1000098105e8346c18661007204202218100098610619840c82218080000750318310420811081044cc2100080098730618400901071081068cc3000100087310666186a0d0684430210008000543056618320d0684430200008000743056618320d0684430200008000743056618320d0684430210008000743053080145009010710810680430001009873107c18630d068443021000800064305c18630d068443021060800084305c18630d068443021060800084305c18630d068443021000800084305144008c1070c9f06818310610009831066618320d0684430210008000643056618320d06844302100080006430518400901071081068043100100076310618400901071081068cc310010007631066618320d06844302100080006430518400901071081068cc3100100076310618400901071081068cc310010007631068c1070c9f06818310010000731058c1070c9f068183106100007310518400901071081068cc3100100087310618310420811081044cc2100080098730618400901071081068cc3100100087310618400901071081068cc31001000983106184009010310810680431001000983106e8346c18661007204202218100098610618400901071081068cc310010009841064300c2044110684430210008008754061c841182308080000540386018410428811486844302100080a9865076618320d068443020000800075405104300c2063110684430200008008754066618320d06844302000080008650586018410428811486844302100080a986507161a030c10a21e422101000085415e82202105b0c028822842b2080098750688018501cc1080c86868303000100986510774115c08248622832b208000853051c8137089d0680430181000053105e8220210060c1d8822842720800987506183076208b119d0440420720800987506e8340218061007204202272100087510618300a208b118104404210808009873062e844e42084080000430348044e4211e080000430323044e4211c08000043038601840762843148684430208408098743071c84118230808000043031c841182308080000430388018501cc10314868683030841007643107e834b8185b102d2042022b2100076410618401c8108089d06804307210007641061c841182284080000430318401c8108089d068043072100076510618401c8108089d0680430721000765106161a030c0b2207c32101000095215aa1a060c07204202272100007510518401c8108089d0680430721000875106e8220210060c1d882284272080098750618401c8108089d06804307210008751068c1030c9e8681830021000098105e83402180610072042022721000986106c18440c9d04404201808000875051831042081108104404210008009873064300c2051110684430210008006543064401cc1370c8686830310010005431064401cc1370c8686830310010005431064300c208d110684430200008008743064300c20441106844302100080087430686018400a283f160684430200008098743074300c208d1106844302000080087430688014501cc1370c8686830300010097431071cc1370c8686830310010000431051cc1370c8686830310010000431051cc1370c86868303100100004310518401cc1080c868683031001000843106c18440d06844302100080008430543104208110868443021000800964306431042081108684430210008009643064401cc1370c86868303000100064310688018501cc103148686830310010076431074300c2044110684430210008007643064401cc1370c8686830310010006431064401cc1370c8686830310010006431064300c2044110684430210008007643064401cc1370c868683031001000643106431042081108684430210008009643064401cc1370c8686830310010006431064401cc1370c8686830310010006431068e88270c81068043100100007320586018410428811486844302100080a98650786018410428811486844302100080a986507161a030c0b2207c3210100008521516c3092208a109d0457020b2080098750688018501cc1080c8686830300010098651071181a1208913207c3206180008621592188b0d1e8456c20b808000987058c1030c9e868183002100009810518401c8108089d0680430181000986106e8220210060c410822842180800a98606e83402180610072042022181000986106e8220210060c410822842180800a98606e83402180610072042022181000986106183104208110810440421000800a9840618400901071081068cc31001000984106183104208110810440421000800a9840618400901031081068043000100098410618401cc1080c86868303100100065410618401cc1080c86868303100100065410618401cc1080c86868303106100065410688018501cc1080c868683031001007654107161a030c0b220503210100007521588018501cc1080c86868303100100765410788018501cc1080c86868303100100765410788018501cc1080c86868303100100765410788018501cc1080c868683031001007654107161a030c0b2207c3210100007521588018501cc1080c86868303100100765410788018501cc1080c86868303100100765410788018501cc1080c86868303100100765410788018501cc1080c86868303100100765410788018501cc1080c868683031001007654107110030a014601cc1080c8686830300010a985410886018410428811486844302100080a985407110030a014601cc103148686830300010a9854108110030a0c4601cc1080c8686830300010a985410886018410428811486844302100080a985407161a030c0b2207c32101000095215161a030c0b2207c32101000095215161a030c0b2207c321010000a5215110030a224601cc1080c8686830300010a9854108308014500901031081068043000100a984107161a030c0b2207c321010000a5215161a030c0b22050321010000952158601841102881148684430210e080a98540718401cc1080c86868303100100075410618401cc1080c86868303100100075410618401cc1080c86868303100100075410618401cc1080c86868303100100075410618401cc1080c86868303100100075410618401cc1080c86868303100100075410618401cc1080c86868303106100075410618401cc1080c86868303106100075410618401cc1080c86868303106100075410618401cc1080c86868303100100075410618401cc1080c86868303106100075410618401cc1080c868683031001000954106308014501cc1080c86868303106100a954107183104208110868443021000800a95406308014501cc1031086868303106100a9541073080c4501cc1080c86868303106100a954107183104208110868443021000800a9540618401cc1080c868683031061000954106144008c1030c9f0681831061000a9410618401cc1080c8686830310c10009541064401cc1370c86868303100100075410643104208110868443021000800a7540643104208110868443021000800a754064401cc1080c86868303000100075410688018501cc1031486868303100100875410718400901031081068043100100087410618400901031081068043100100087410688018501cc1080c86868303100100875410788018501cc1080c868683031001008754107161a030c0b220503210100008521588018501cc1080c86868303100100875410788018501cc1080c868683031001008754107161a030c0b2207c3210100008521588018501cc1080c86868303100100875410788018501cc1080c868683031001008754107184009010310810680431001000874106184009010310810680431001000874106565a2708913207c320618000a92158c1030c9f06818310010000841058c1030c9f0681831061000084105184009010310810680431001000984106184009010310810680431001000984106184009010310810680431001000a9410688018501cc1080c86868303100100876510788018501cc1080c868683031001008765107161a030c0b2207c321010000a621518401cc1080c86868303100100086510618401cc1080c86868303106100086510688018501cc1080c86868303100100986510788018501cc1080c868683031001009865107184009010310810680431001000a9510688018501cc1080c86868303100100a9761071c841182200080000650310a18450d0684430200008000865054300c204411068443020000800986506110030a014601cc1080c8686830300010ba9761084300c2044110684430210008009865061c841182308080000650386018410428811486844302100080ba9760786018407628431486844302084080a9865072086018407028401586844302000080a98650786018400a283f1606844302000080a986507110030a014601cc103148686830300010ba97610818401c8108089d06804307210009861064401cc1370c86868303100100075410688018501cc1080c86868303100100876510788018501cc1080c868683031001008765107161a030c10a21e4221010000a641518401cc1080c86868303100100086510618401cc1080c86868303106100086510688018501cc1080c86868303100100986510788018501cc1080c868683031001009865107184009010310810680431001000a9510688018501cc1080c86868303100100a97610788018501cc1080c86868303100100a9761071a110c081b060d4326808000865056618320d068443020000800086505110030a0c4601cc1080c8686830300010ba9761086618320d0684430210008000865051a110c081b060d43268080008650586018410428811486844302100080ba976072c46062021683c869fc321018009652162c46062016680f889f8321018009632164c38241a22880f889f442062000973216161a030c0b2207c321010000a6315161a030c10a21e4221010000a7415161a030c0b2207c321010000a7415f85a1908bdb212c32f418000b7405161a030c0b2207c321010000a741526131208913207c320618000b9415161a030c0b2207c321010000b8415161a030c10a21e4221010000b8615161a030c0b2207c321010000b851588018501cc1080c86868303000100a976107308014500901071081068043000100a985107308014500901031081068043000100ba961071e1841c817608af08cf040661800953106c01a380c022041c220c10000a91051dc841c817608af08cf040661800a731061d48608c1740caf088f040661000a76106ec4008c1030c9e8681830021000ba910619840c82218080000750320841cc221808000075033080f05009010710b8069c8300010098731073080f0500901711081068cc30001009873107f040d0583f1181044cc20000800987306f04008c1070c9f068183090100098310682186a0d06844302000080005430566186a0d0684430200008000543056618320d068443020000800074305104300c2063110684430200008008743067818690d068443020900800084305c18630d068443020000800084305e04008c1070c9f06818300010009831061043070206911068443020000800964306104300c206311068443020000800764306e04008c1070c9f0681830001000a93106c18630d0684430200008000843051830782069110684430200008009843066618320d06844302000080006430514408e50320d0106404300008009643066618320d0684430200008000643056618320d0684430200008000643051830702040113804504200008009873068c1070c9f0681830001000093105e04008c1070c9f0681830001000ba3106183078203f1181044cc20000800987306e04008c1070c9f0681830001000ba3106e04008c1030c9f0681830001000ba31061a110c081b060d4326808000865056618320d068443020000800086505c18630d068443020900800086505308014500901071081068043000100a9851071d0697030b62049142d2042022b2100a986107f04008c1070c9e8681830661000a981068c1070c9e8681830661000098105f04008c1070c9e8681830661000a98106f04008c1070c9e8681830661000ba9106f04008c1070c9e8681830661000ba9106f04008c1070c9e8681830661000ba91068c1030c9e86998306c10000981051944008c1030c9e86998306c1000a981061944008c1030c9e86998306c1000ba91061944008c1030c9e86998306c1000ba9106144008c1030c9e8681830021000ba91061944008c1030c9e86998306c1000ba9106f04008c1070c9e8681830661000ba91061d068d830cc20651407204202218100a9861071d068d830cc206514072040c4218100a98610719840c822180800008603e8346c1866100720420221810009861061944008c1030c9e86998306c1000a981061b040d42268080000840312440a0c1030c9e8696c30b81000a981061a110c081b061bc326808000654051a110c081b060d4326808000854051a110c0832861b832da08000954051a110c0833061b032da08000754051a110c0833061b0326808000954051a110c081b060d432680800075405e834b8185b102d2042022b21000875106e8346c1866100720420221810008751061944008c1030c9e86998306c1000ba91061d068d830cc20651407204202218100ba97107aa1a030c872042022d610000a7105f04008c1070c9e8681830661000ba9106e8346c186610072042022181000876106161a030c0522024221010000a6215aa1a660c072042022181000086105e8346c1866100720420221810009861061d068d830cc20651407204202218100a9861078c1030c9e86998306c10000a91051944008c1030c9e86998306c1000cba106e8346c186610072042022181000a971061944008c1030c9e86998306c1000cba1061d068d830cc20651407204202218100cba810719840c822180800008603f04008c1070c9e8681830661000a981063080f0500901071081068cc3000100a98410718400901071081068cc3000100098410666186a0d0684430200008000654056618320d0684430200008000854056618320d068443020000800085405308014500901071081068043000100a9841077818690d068443020900800095405c18630d068443020900800075405c18630d068443020000800095405c18630d068443020000800095405144008c1070c9f0681830001000a941066618320d0684430200008000754056618320d0684430200008000754051440d0886710810680430001000a743066618320d06844302000080007540518400901071081068043000100087410618400901071081068cc300010008741063080f0500901071081068cc3000100ba9410718400901071081068cc300010008741068c1070c9f0681830001000084105f04008c1070c9f0681830001000ba410618400901071081068cc300010009841063080f0500901071081068cc3000100a98410718400901071081068cc30001000a941063080f0500901071081068cc3000100cba4107184009010310810680430001000a94106308014500901031081068043000100cba4107308014500901031081068043000100cba4107f04008c1070c9e8681830661000ba91061944008c1030c9e86998306c1000ba9106e8346c186610072042022181000a971061944008c1030c9e86998306c1000cba1061d068d830cc20651407204202218100cba810718400901071081068cc30001000a951063080f0500901071081068cc3000100cba5107308014500901031081068043000100cba51071d068d830cc20651407204202218100cba81073080f0500901071081068cc3000100cba61071c8411822000800006503218450d0684430200008000865054300c204411068443020000800986506110030a014601cc1080c8686830300010ba976108604190228408000065032086018407028401586844302000080a98650786018400a283f1606844302000080a986507110030a014601cc103148686830300010ba9761086618320d068443020000800086505104300c2063110684430200008009865066618320d06844302000080009760588018501cc1080c86868303000100a97610788014501cc1370c86868303000100a865107308014501cc1080c86868303090100a965107308014500901031081068043000100ba961071d0680430b62062142d2042022b2100a986107c21a050c07204dc221810000a4105be882708af06814300210000a6305e8340218051007204dc22181000a64106741a010c07204dc22181000064105e8340218051007204dc22181000a64106e8340218051007204dc22181000b64106e8340218051007204dc22181000b64106c01a380c022040c220c10000ba105be882708af06814300210000b8305be882708af06814300210000b73053080ec501c8108089d068043072100a986107e83402180610072042022721000986106ec4008c1030c9e8681830021000a98106106804300c200514024040c4200100a98410712440a0c1030c9e8696c30b81000a981062e844e42084080000540323044e42000080000540386018407628431486844302084080a9854071c841182200080000540334221810060c1d8810c42840800a954061c841182200080000540334221810010c1d8810c42840800a7540688018501cc10314868683030841008754107e834b8185b102d2042022b21000875106e83402180610072042022721000875106ec4008c1030c9e8681830021000ba91061d06804300c203b1407204202272100ba97107120206215809840455c40ac1800a9710618401c8108089d0680430721000876106161a030c0522054221010000a6215aa1a060c07204202272100008610514401c810808aa8681830181000ba610614401c8137089d0680430181000b86106e834021806100720420227210009861061d06804300c203b1407204202272100a9861078c1030c9e86818300210000a9105ec4008c1030c9e8681830021000cba106e83402180610072042022721000a97106ec4008c1030c9e8681830021000cba1061d06804300c203b1407204202272100cba81078411422180800008603c18440c9d0440420180800098605e8228210060c1c0810044180800a9860618300a203f119d0440420180800a98606154340c183810072042022181000ba610614401c8137089d0680430181000b86106308014500901031081068043000100a984107308014500901541081068043000100a984107e04008c1070c9f0681830001000ba410618300a203f11810440420000800a98406183070204011298290420000800a9840614408e88270c810680430001000a84306144008c1030c9f0681830901000a941068218520d06844302000080006540518401cc1080c8686830300010008541064300c2051110684430200008007654064401cc1370c868683030001000654106218450d0684430200008000854054300c2044110684430200008009854062086018407028401586844302000080a98540786018400a283f1606844302000080a9854074300c204411068443020000800985406161a030c0522024221010000a521588014501cc1370c86868303000100a85410714401cc1370c8686830309010009541061cc1370c8686830300010000541051cc1370c86868303000100005410514401cc1370c868683030001000a5410614401cc1370c868683030001000b541061cc1370c86868303000100005410514401cc1370c868683030001000b541063080e0501cc1080c86868303000100a95410718401cc1080c868683030001000954106e04008c1030c9f0681830001000a94106218450d0684430200008000754051043070204011868443020000800a754068218450d06844302000080007540514401cc1080c868683030901000a541062088018501cc103148686830300010087541078218450d06844302000080007540518401cc1080c86868303090100085410618401cc1080c868683030001000854106e04008c1030c9f0681830001000ba41063080e0501cc1080c86868303000100ba541071420206214f0d0406538409a1000a5410614401cc1370c868683030001000b5410618401cc1080c8686830300010009541063080e0501cc1080c86868303000100a95410718401cc1080c868683030001000a541063080e0501cc1080c86868303000100cb54107c18440d06844302000080009540518300a203f11868443020000800a95406c18440d06844302000080009540514401cc1370c868683030001000a5410688130501cc1370c86868303000100a7541074401cc1370c86868303000100075410614408e88270c810680430001000a7430688018501cc103148686830300010087541074300c2044110684430200008008754064401cc1370c8686830300010007541064401cc1370c86868303000100075410614408e88270c810680430001000b7430688014501cc1370c86868303000100b7541074401cc1370c86868303000100075410688014501cc1370c86868303000100a7541074401cc1370c86868303000100075410688014501cc1370c86868303000100c7541078e884b0ca506814300010000b43058c1030c9f06818300010000a4105e04008c1030c9f0681830001000cb41068e88270c81068043000100008430514408e88270c810680430001000c84306e04008c1030c9f0681830001000cb410614408e88270c810680430001000c94306110030a0c4601cc1080c8686830300010ba976108308014501cc1080c86868303090100a97610788018501cc1080c86868303000100a976107308014500901031081068043000100ba96107f04008c1070c9e8681830661000ba9106e8340218051007204dc22181000b75106144008c1030c9e8681830021000ba9106144008c1030c9e8681830021000ba91068c1030c9e86818300210000a9105144008c1030c9e8681830021000cba106144008c1030c9e8681830021000cba1061d06804300c20051407204202218100ba97107e83402180610072042022181000a97106144008c1030c9e8681830021000cba106308014501c8108089d068043018100cba81071d06804300c20051407204202218100ba971071d06804300c200514072040c4218100ba97107e83402180610072042022181000a97106144008c1030c9e8681830021000cba1061d06804300c20051407204202218100cba81071d06804300c20051407204202218100ba97107e83402180610072042022181000a97106144008c1030c9e8681830021000ba9106308014500901031081068043000100ba9510718400901071081068cc30001000a951063080f0500901071081068cc3000100cba5107308124500901031081068043000100ba95107184009010310810680430001000a9510618401cc1080c86868303000100076510688018501cc1080c868683030001008765107161a030c05220242210100008621588018501cc1080c86868303000100876510788018501cc1080c868683030001008765107110030a014601cc1080c8686830300010ba965108110030a014601cc103148686830300010ba965108110030a0c4601cc1080c8686830300010ba965108161a030c0522024221010000a6215161a030c0522024221010000b621588018501cc1080c86868303000100a965107308014500901031081068043000100ba9510714401cc1370c868683030001000b6510614401cc1080c868683030901000a6510618401cc1080c86868303090100086510618401cc1080c86868303000100086510618401cc1080c86868303000100086510618401cc1080c86868303000100086510618401cc1080c868683030001000a65106308014501cc1080c86868303000100cb65107308014501cc1080c86868303000100ba65107308014501cc1031086868303000100ba651073080c4501cc1080c86868303000100ba6510718401cc1080c868683030001000a65106144008c1030c9f0681830001000ba51064401cc1370c86868303000100086510688014501cc1370c86868303000100c86510788014501cc1080c86868303000100b86510788014501cc1080c86868303000100b865107880c4501cc1080c86868303000100b8651074401cc1080c86868303000100086510614408e88270c810680430001000b8530688018501cc1031486868303000100986510718400901031081068043000100098510618400901031081068043000100098510688018501cc1080c86868303000100986510788018501cc1080c868683030001009865107161a030c05220242210100009621588018501cc1080c868683030001009865107308014500901031081068043000100cba5107308014500901031081068043000100cba51075044261c120d08c204042062000b93216184009010310810680430001000985106504456a3270d08c204042062000ba32168c1030c9f0681830001000095105144008c1030c9f0681830001000cb510614408e88270c810680430001000c95306184009010310810680430001000a95106184009010310810680430001000ba5106308014500901031081068043000100dcb5107110030a014601cc1080c8686830300010cba87108161a030c0522024221010000b8215144008c1030c9e8681830021000cba106308014501c8108089d068043018100cba8107308014501c8108089d068043018100cba81073080f0500901071081068cc3000100cba610788018501cc1080c868683030001009876107161a030c0522024221010000b721518401cc1080c868683030001000976106308014501cc1080c86868303000100cb7610788014501cc1370c86868303000100c97610788018501cc1080c86868303000100a976107184009010310810680430001000ba6106308014500901031081068043000100dcb610788018501cc1080c86868303000100ba87107308014500901031081068043000100dcb7107110030a014601cc1080c8686830300010dcb981081c8411822000800007603218450d0684430200008000976054300c204411068443020000800a97606110030a014601cc1080c8686830300010cba8710868443020021806101d8a10c5284080ba976072086018407028401586844302000080ba9760786018400a283f1606844302000080ba97607110030a014601cc103148686830300010cba87108161a030c0522024221010000b8215e8340218051007204dc22181000b75106e83402180610072042022721000a97106ec4008c1030c9e8681830021000cba1063080ec501c8108089d068043072100cba810714401cc1370c868683030001000b6510618401cc1080c868683030001000a651063080e0501cc1080c86868303000100cb651074401cc1370c86868303000100086510688014501cc1370c86868303000100c865107e04008c1030c9f0681830001000cb5106144008c1030c9e8681830021000cba106308014501c8108089d068043018100cba81071d06804300c20051407204202218100cba81073080f0500901071081068cc3000100cba610788018501cc1080c868683030001009876107161a030c0522024221010000b721518401cc1080c868683030001000976106308014501cc1080c86868303000100cb7610788014501cc1370c86868303000100c97610788018501cc1080c86868303000100a976107184009010310810680430001000ba6106308014500901031081068043000100dcb610788018501cc1080c86868303000100ba87107308014500901031081068043000100dcb7107110030a014601cc1080c8686830300010dcb981083080ec501c8108089d068043072100cba81073080e0501cc1080c86868303000100cb7610788014501cc1370c86868303000100c97610788018501cc1080c86868303000100ba87107308014500901031081068043000100dcb7107110030a014601cc1080c8686830300010dcb98108110030a014601cc1080c8686830300010dcb981081a110c081b060d4326808000976056618320d068443020000800097605110030a0c4601cc1080c8686830300010cba87108308417a78bb345a322c0c958b08c504e208765432852881b08950685030241000076325504052881b08940689c302410008763263088140c8b86840301210000863252e1a100c0c2208c321210000863253088230c8b86840301210000a63253088140c8b86840301210000863252e1a100c0c22050321210000863253088140c8b86840301210000963252e1a100c0c22050321210000963254cc8140c9284c48222018000a83253088140c8b86840301210000a7325488820088b86840301210000a75252e1a100c0c2208c321210000b8545161a030c10a208022101000096325161a030c0b2205032101000096325161a030c0b2205032101000086325161a030c0b2207c32101000086325161a030c0b2207c321010000a6325161a030c0b2205032101000086325161a030c0b2205032101000086325161a030c0b2205032101000096325161a030c0b2205032101000096325261312089132050320618000a8325161a030c0b22050321010000a7325161a030c10a2080221010000a7525161a030c0b2207c321010000b8525f0ac4c4a3aea1b1108d20685206280a854327161a030c0522024221010000a73254c3838e21b0d08c206842062000b94326161a030c0522024221010000b8325161a030c0522024221010000b8325161a030c0522054221010000a73255044261c120d08c204042062000b94326161a030c0522054221010000b8325161a030c0522024221010000a6325161a030c0522024221010000b63255044261c190d08c204042062000b843265044261c120d08c204042062000b94326161a030c0522024221010000b8325161a030c0522024221010000b8325161a030c052202422101000097325161a030c0522024221010000b7325161a030c052202422101000097325161a030c0522024221010000b7325161a030c0522024221010000a73255044261c120d08c204042062000b943265044261c120d08c204042062000ca4326161a030c0522024221010000b83255044261c120d08c204042062000ca4326161a030c0522024221010000c9325161a030c0522054221010000b8325161a030c0522024221010000b7325161a030c0522024221010000b8325161a030c0522024221010000c9325161a030c0522024221010000c93253088140c8b86840301210000a7435161a030c0b22050321010000a7435161a030c0522024221010000b8435161a030c0522054221010000b8435161a030c0522024221010000b7435161a030c0522024221010000b84355044261c120d08c204042062000ca5436161a030c0522024221010000c9435161a030c0522024221010000c9435161a030c0522024221010000c9545161a030c0522024221010000a732588018501e81090c86868303000100a97632788018501cc1080c86868303000100a97632788018501cc1080c86868303000100ba87327161a030c0522024221010000a7325308014500901071081068043000100ba96327308014500901031081068043000100cba7327
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def wordOffsets : Nat := 0x9dce9dac9d8a9d689d539d369d219d049cef9cd29cb59c989c7b9c5e9c419c249c079bea9bd59bb89ba49b879b739b569b429b209afb9ade9ac19aa49a879a6a9a4d9a309a1399f699d999bc999f998299659948992b990e98f998dc98bf98aa988d9879985c983f982b980e97f197d497b297909772975e973c9728970296ee96da96bd9698967b965e96419623960695e895cb95ad9590957395569539951c94ff94dd94c094ac948a9460944c94389416940293ee93cc93b893a4937e9361934c932f931292f592e192cc92af929b927d926992559238921b91fe91e191c491a69189916c914e9131911490f790da90bd90a0907f9062904d902b900a8fed8fd88fbb8f9e8f898f6c8f468f298f0c8eef8ec58ea88e8b8e6e8e598e378e118deb8dd68db08d938d768d598d448d278d068ce98ccc8caf8c928c718c548c378c1a8bfd8bdc8bba8b998b7c8b5f8b428b218b048ae78aca8aa88a878a668a448a278a0a89ed89d089af899289758958893b891e890188e488c788a6888588648847882a880987ec87cf87b2879d8780876387468731871486ff86e286c586a8868b866e86518634861785fa85dd85c085ac858f857a855d8549852c8517850284e584c884ab848e846c844f8432841483f683d583b3838e8371835c833e831d82fd82dd82bd829d827d825d823c821a81f881d781b3819e817a81568132810e80ea80c680a2807e805a803680127fee7fca7fa67f847f607f3c7f1a7ef67ed57eb37e917e707e4e7e2c7e0a7de97dc87da67d847d627d407d1e7cfc7cdb7cb97c977c827c5e7c3a7c167bf27bce7bad7b907b6f7b4b7b297b057ae57ac17aa17a8c7a687a447a2279fe79e179bd79a07983795f793d791878f778d378ad7890787378567839781c77ff77e277c477a3778e776c774b772e771176f476d776b2769476767658763a761975fc75df75bd759b757e755c753b751e750174df74bd749c747a74587436741673f273d573b373967372734e7330731b72f972dc72bb72a67288726772417221720171e171c171a1717d715d7139711c70ff70e270c170a37083705f703f701b6ffb6fdb6fbb6f9b6f7b6f5b6f3b6f1b6efb6ede6eba6e966e726e546e326e0d6deb6dc66da46d7f6d5d6d3c6d1b6cfa6cd86cb66c946c736c516c306c0e6bea6bc86ba46b806b5c6b386b166af26ace6aaa6a866a626a396a1569ec69c3699f698269656948691f68fa68dd68c0689c687a68586836681467f267d167af678d676c674a6728670666e066be669866726650662e660d65ec65cc65ac658c656c65486526650464e064bc649a647664526430640c63e863c663a56388636b634e632c630b62e962c562a1628462626240621c61f861d661b2619d618061606137611760f360cd60a76083605a603a60165ff25fd55fb35f915f6d5f495f275f035edf5ec25ea55e7c5e5f5e3b5e1e5df45dd25db45d975d7a5d5d5d405d235d065ce25cbe5c995c745c535c365c195bfc5bdf5bc25ba55b885b6c5b505b2f5b0e5aed5ad85abb5a9e5a815a645a475a2a5a0d59ec59cb59ae598d596c594f5932591558f458d358b2589658755860583f581e580157e457c757aa57855769574d5731571556f456d756ba56995678565b563a561955fd55e155c0559f557e555d553c551b54fa54da54c554a15484546254455421540453e353bf53a25385536453435322530152ec52d752c2529e528952745250522f520e51f951d851b7519a517d515c513b511a50fe50dd50c150a0508050605040502050004fdc4fbc4f984f7b4f5e4f414f204f044ee44ec44ea44e804e604e404e204e004de04dc04da04d804d634d3f4d1b4cfe4cdc4cb84c9a4c7d4c614c404c1f4bfe4bdd4bbc4b9b4b7a4b594b384b174af64ad54ab14a944a704a4c4a284a0449e749c3499f497b49574933490a48e648bd4894487048534836481947f047cb47ae4791476d474c472b470a46e946c846a74686466546444623460245e145bc459b457645514530450f44ee44cd44ad448d446d444d4429440843e743c3439f4382435e433a431d42f942d542b442934276425a423e421d41fc41db41b74193417641554134411040ec40cb40a7409240744054402b400b3ff63fd23fae3f883f643f3b3f1a3efa3ed63eb23e953e743e533e2f3e0b3dea3dc63da23d853d683d3f3d223d053ce13cc03c9f3c7e3c613c443c273c0a3bed3bd03bb33b963b793b553b303b0b3ae93acc3aaa3a883a673a523a3d3a1839f339d239b139943977395a3938391b38ff38de38bc389a3879385d383c381f37fe37e137c437a33787376637453724370336e636c936ad3688366236413625360435e335c235a1358535633541351f34fe34dc34bb3495346f345a34393417340233e033c333a63389336c334f3332331132f032ce32a8328b326a3249322c320f31ee31c831ac318a316931473121310c30eb30c630a53088306b304e3029300c2ff02fd42fb82f972f7a2f5d2f3c2f1f2efe2edd2eb82e972e7b2e5a2e392e142df32dce2dad2d882d632d422d202cff2cdd2cb72c962c712c4c2c262c012bec2bd02bb02b872b732b4d2b292b002ae32ac12aa42a802a5c2a372a1229ec29cf29b22991297429532932291128f428d728ba289528742853282e280c27f727e227be27a9278827732752272e270d26ec26cb26a52684266326462629260825e725c625a0258425632542252124fb24e824cc24ab248a24682447242223fd23dc23bb239a23792358233b231a22fa22da22be229e227822542234221721f321d221b52198217721562139211820f320d220b12095207320562035200f1ff21fd11fb01f8f1f6a1f481f271f061ee11ec01e9b1e7f1e5e1e421e211dfd1ddd1dbc1d981d781d581d381d171cf31cd31caf1c8f1c6b1c4e1c321c111bf41bd31bb21b911b681b431b1f1afa1ad91ab81a971a761a5a1a391a1819f219d119b0198b1965193f191e18fd18d718b11890186f184a1829180417df17be179d1779175c1738171416eb16c21699167c165f163b161615f515d415b3159215711550152f150a14e514c0149b147a14591439141513f113cd13a91389136813441323130212de12ba129d12791254122f120e11ed11cc11b0118f116e114d112c110710de10c110a0107b10561031100d0ff00fcf0faa0f860f620f410f1c0ef80ed30eaa0e950e790e590e300e0b0de50dc10d980d7b0d5a0d390d180cf30cd20cb10c8c0c6c0c480c270c060be10bbb0b960b720b550b340b0f0aeb0ac70aa60a810a5d0a380a0f09ea09c509a1097d0958092f090608e908cc08a30879085c083b081e080107e407c707aa078d077007530736071906fc06df06c206a50688066b064e0631061405f705da05bd05a00583055e05410520050304e604c904a8048b046e04510430040f03f203d503b8039b037e036103440323030202e502c402a7028a026d02500233021601f901dc01bf01a2018501680147012a010d00f000d300af008b0067004a00250000
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def wordAt (i : Nat) :=
  let a := (wordOffsets >>> (16*i)) % 65536
  let b := (wordOffsets >>> (16*(i+1))) % 65536
  (wordPool >>> (4*a)) % (2^(4*(b-a)))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def easyNat (j : Nat) :=
  if h : j<1265 then
    OneFork.packedCheck goal (stock1 ⟨j+76, by omega⟩) dictionary (wordAt j)
  else true
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
def easy (i : Fin 1265) := OneFork.packedCheck goal (stock1 ⟨i.val+76, by have := i.isLt;omega⟩)
  dictionary (wordAt i.val)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batches (j : Fin 80) : (List.range' (16*j.val) 16).all easyNat = true := by fin_cases j <;> decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem easies (i : Fin 1265) : easy i = true := by
  let j : Fin 80 := ⟨i.val/16,by have := i.isLt;omega⟩
  have yes := List.all_eq_true.mp (batches j) i.val (List.mem_range'_1.mpr ⟨by dsimp [j];omega,by dsimp [j];omega⟩)
  simpa only [easyNat,dif_pos i.isLt,easy] using yes
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem noCounterexample
    (hard : ∀ i : Fin 76, ¬ possible keep 1 (stock1 ⟨i.val,by have := i.isLt;omega⟩ : Bag)) :
    ¬ possible keep 4 (start : Bag) := by
  intro h
  obtain ⟨j,hj⟩ := reach h
  by_cases lt : j.val < 76
  · exact hard ⟨j.val,lt⟩ hj
  · let i : Fin 1265 := ⟨j.val-76,by have := j.isLt;omega⟩
    obtain ⟨w,_,g⟩ := one hj
    have eq : (⟨i.val+76,by have := i.isLt;omega⟩ : Fin 1341) = j := by apply Fin.ext;dsimp [i];omega
    apply OneFork.packed_sound (easies i) w
    simpa only [eq] using g
end Unit124102.Frontier

namespace Unit124102.FinalGate
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.ForkProjection Unit124102.Boundary
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem sameStock (i : Fin 76) :
    Frontier.stock1 ⟨i.val,by have := i.isLt;omega⟩ = LastEndgame.lastPool i.val := by
  fin_cases i <;> decide +kernel
theorem hardWithLabels
    (labels : ∀ i : Nat, i < 76 → ∀ w : Nat, AllLabels.allowed w = true →
      Grouped goal [w] (LastEndgame.lastPool i : Bag) → w ∈ LastEndgame.lastLabels i)
    (i : Fin 76) :
    ¬ possible Frontier.keep 1 (Frontier.stock1 ⟨i.val,by have := i.isLt;omega⟩ : Bag) := by
  intro h
  obtain ⟨w,aw,g⟩ := one h
  rw [sameStock] at g
  exact LastEndgame.lastLabelNoTree i.isLt (labels i.val i.isLt w aw g) g
end Unit124102.FinalGate

namespace Unit124102.TinySAT.Fast
open Unit124102.TinySAT
structure Mask where
  pos : Nat
  neg : Nat
def collect (b : Bool) : Clause → Nat
  | [] => 0
  | l::ls => if l.sense=b then 2^l.key ||| collect b ls else collect b ls
def compile (c : Clause) : Mask := ⟨collect true c,collect false c⟩
theorem collected {b k c} (h : (⟨k,b⟩ : Lit)∈c) : (collect b c).testBit k=true := by
  induction c with
  | nil => simp at h
  | cons l ls ih =>
    rcases List.mem_cons.mp h with eq|tail
    · subst l
      simp [collect,Nat.testBit_or,Nat.testBit_two_pow]
    · by_cases test : l.sense=b <;> simp [collect,test,Nat.testBit_or,ih tail]
def remaining (mask excluded : Nat) := mask ^^^ (mask &&& excluded)
theorem retained {b k c f s} (match_ : Matches f s) (inside : (⟨k,b⟩ : Lit)∈c) (yes : f k=b) :
    (remaining (collect b c) (s.onSide (!b))).testBit k=true := by
  have include_ := collected inside
  have none : (s.onSide (!b)).testBit k=false := by
    cases bit : (s.onSide (!b)).testBit k with
    | false => rfl
    | true =>
      have contra := (side match_ bit).symm.trans yes
      cases b <;> simp_all
  simp [remaining,Nat.testBit_xor,Nat.testBit_and,include_,none]
def leftMask (m : Nat) (b : Bool) : Need :=
  if m = 2^m.log2 then .unit ⟨m.log2,b⟩ else .free
theorem known {f : Val} {m k : Nat} {b : Bool} (hit : m.testBit k=true) (yes : f k=b) :
    (leftMask m b).good f := by
  unfold leftMask
  split
  · rename_i eq
    have same : m.log2=k := by
      have h' : (2^m.log2 : Nat).testBit k=true := eq ▸ hit
      simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using h'
    change f m.log2=b
    simpa [same] using yes
  · trivial
def look (s : Partial) (c : Mask) : Need :=
  let pos := remaining c.pos s.no
  let neg := remaining c.neg s.yes
  if pos=0 then if neg=0 then .clash else leftMask neg false
  else if neg=0 then leftMask pos true else .free
theorem look_good {s f} (m : Matches f s) {c : Clause} (hold : Holds f c) :
    (look s (compile c)).good f := by
  obtain ⟨⟨k,b⟩,member,yes⟩ := hold
  have hit := retained m member yes
  cases b with
  | true =>
    change (remaining (collect true c) s.no).testBit k=true at hit
    have nz : remaining (collect true c) s.no ≠ 0 := fun zero => by rw [zero] at hit; simp at hit
    by_cases z : remaining (collect false c) s.yes=0
    · simpa only [look,compile,nz,ite_false,z,ite_true] using (known hit yes)
    · simp only [look,compile,nz,ite_false,z];trivial
  | false =>
    change (remaining (collect false c) s.yes).testBit k=true at hit
    have nz : remaining (collect false c) s.yes ≠ 0 := fun zero => by rw [zero] at hit; simp at hit
    by_cases z : remaining (collect true c) s.no=0
    · simpa only [look,compile,nz,ite_false,z,ite_true] using (known hit yes)
    · simp only [look,compile,nz,ite_false,z];trivial
def pass : List Mask → Partial → Option Partial
  | [],s => some s
  | c::cs,s => match look s c with
    | .clash => none
    | .free => pass cs s
    | .unit l => pass cs (s.mark l)
def Good (f : Val) (c : Mask) := ∀ s, Matches f s → (look s c).good f
theorem pass_sound {f} (cs : List Mask) (hs : ∀c∈cs,Good f c) (s : Partial) (m : Matches f s) :
    ∃r, pass cs s=some r ∧ Matches f r := by
  induction cs generalizing s with
  | nil => exact ⟨s,rfl,m⟩
  | cons c cs ih =>
    have hv := hs c (by simp) s m
    have more := ih (fun a h => hs a (by simp [h]))
    cases flag : look s c with
    | clash => rw [flag] at hv;exact False.elim hv
    | free => simpa [pass,flag] using more s m
    | unit l =>
      rw [flag] at hv
      simpa [pass,flag] using more _ (mark_ok m hv)
def finish (cs : List Mask) : Nat → Partial → Option Partial
  | 0,s => some s
  | n+1,s => match pass cs s with
    | none => none
    | some r => if r==s then some r else finish cs n r
theorem finish_sound {f} (cs : List Mask) (hs : ∀c∈cs,Good f c) (n : Nat) (s : Partial) (m : Matches f s) :
    ∃r, finish cs n s=some r ∧ Matches f r := by
  induction n generalizing s with
  | zero => exact ⟨s,rfl,m⟩
  | succ n ih =>
    obtain ⟨r,hr,ok⟩ := pass_sound cs hs s m
    by_cases eq : (r==s)=true
    · exact ⟨r,by simp [finish,hr,eq],ok⟩
    · simpa [finish,hr,eq] using ih r ok
def reject (cs : List Mask) (fuel : Nat) : Hints → Partial → Bool
  | .leaf,s => (finish cs fuel s).isNone
  | .split k n y,s => match finish cs fuel s with
    | none => true
    | some r => reject cs fuel n (r.mark ⟨k,false⟩) && reject cs fuel y (r.mark ⟨k,true⟩)
theorem reject_sound {f} (cs : List Mask) (hs : ∀c∈cs,Good f c) (fuel) (h : Hints)
    (s : Partial) (m : Matches f s) : reject cs fuel h s = false := by
  induction h generalizing s with
  | leaf => obtain ⟨r,hr,ok⟩ := finish_sound cs hs fuel s m; simp [reject,hr]
  | split k n y ni yi =>
    obtain ⟨r,hr,ok⟩ := finish_sound cs hs fuel s m
    cases a : f k with
    | false => simp [reject,hr,ni _ (mark_ok ok (l:=⟨k,false⟩) a)]
    | true => simp [reject,hr,yi _ (mark_ok ok (l:=⟨k,true⟩) a)]
theorem unsat {f} (cs : List Clause) (hs : ∀c∈cs,Holds f c) (fuel) (h : Hints)
    (yes : reject (cs.map compile) fuel h ⟨0,0⟩ = true) : False := by
  have no := reject_sound (f:=f) (cs.map compile) (by
    rintro _ hx;obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hx
    exact fun _ follows => look_good follows (hs _ mem)) fuel h ⟨0,0⟩ (by intro i;simp)
  rw [yes] at no; contradiction
end Unit124102.TinySAT.Fast

namespace Unit124102.LastSem
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.OneFork Unit124102.TinySAT
def assignment {t xs w} (h : Marked t xs w) (k : Nat) :=
  if k<16 then h.mask.testBit k else w.testBit (k-16)
def sampleLit (k : Nat) (b : Bool) : Lit := ⟨16+k,b⟩
theorem sample_value {t xs w} (h : Marked t xs w) (k b) :
    assignment h (sampleLit k b).key=w.testBit k := by simp [assignment,sampleLit]
def rawLits (xs : List Nat) (sense : Bool) (check : Nat → Bool) : Clause :=
  ((List.range xs.length).filter check).map (fun i => ⟨i,sense⟩)
theorem raw_holds {t xs w} (h : Marked t xs w) (width : xs.length ≤ 16)
    {sense check} : Holds (assignment h) (rawLits xs sense check) ↔
      ∃i<xs.length,check i=true ∧ h.mask.testBit i=sense := by
  simp only [Holds,rawLits,List.mem_map,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨l,⟨i,⟨hi,ck⟩,rfl⟩,yes⟩
    exact ⟨i,hi,ck,by simpa [assignment,show i<16 by omega] using yes⟩
  · rintro ⟨i,hi,ck,yes⟩
    exact ⟨_,⟨i,⟨hi,ck⟩,rfl⟩,by simpa [assignment,show i<16 by omega] using yes⟩
def cond (p q v : Nat) := pairBit v p q
def valueLits (p q : Nat) := [sampleLit p false,sampleLit q true]
theorem before_pair {t xs w} (h : Marked t xs w) (width : xs.length≤16) (p q : Nat) :
    Holds (assignment h) (valueLits p q ++ rawLits xs true (fun i => cond p q (xs.getD i 0))) := by
  cases a : w.testBit p with
  | false => exact ⟨_,List.mem_append_left _ (by simp [valueLits]),(sample_value h _ _).trans a⟩
  | true =>
    cases b : w.testBit q with
    | true => exact ⟨_,List.mem_append_left _ (by simp [valueLits]),(sample_value h _ _).trans b⟩
    | false =>
      have d : distinguishes h.base.wire p q := by rw [h.which];exact ⟨a,b⟩
      obtain ⟨v,hv,hpq⟩ := tree_leaf h.base.before d
      obtain ⟨i,hi,eq,yes⟩ := (picked h true).mp hv
      have raw := (raw_holds h width (sense:=true) (check:=fun k => cond p q (xs.getD k 0))).mpr ⟨i,hi,by change cond p q (xs.getD i 0)=true; rw [eq]; simpa [cond,pairBit,distinguishes] using hpq,yes⟩
      obtain ⟨l,hl,vl⟩ := raw
      exact ⟨l,List.mem_append_right _ hl,vl⟩
def afterSingle (p q : Nat) (b : Bool) := if b then sampleLit p true else sampleLit q false
theorem after_pair {t xs w} (h : Marked t xs w) (width : xs.length≤16) (p q : Nat) (b : Bool)
    (target : pairBit t p q=true) :
    Holds (assignment h) (afterSingle p q b :: rawLits xs false (fun i => cond p q (xs.getD i 0))) := by
  have d : distinguishes t p q := by simpa [distinguishes,pairBit] using target
  obtain ⟨v,hv,pq⟩ := tree_leaf h.base.after d
  have wire (d : distinguishes w p q) : assignment h (afterSingle p q b).key=(afterSingle p q b).sense := by
    cases b <;> first | exact (sample_value h _ _).trans d.2 | exact (sample_value h _ _).trans d.1
  rcases (show v=h.base.wire ∨ v∈h.base.rest by simpa using hv) with eq|rest
  · exact ⟨_,List.mem_cons_self,wire (by simpa [eq,h.which] using pq)⟩
  · obtain ⟨i,hi,eq,yes⟩ := (picked h false).mp rest
    have raw := (raw_holds h width (sense:=false) (check:=fun k => cond p q (xs.getD k 0))).mpr ⟨i,hi,by change cond p q (xs.getD i 0)=true; rw [eq]; simpa [cond,pairBit,distinguishes] using pq,yes⟩
    obtain ⟨l,hl,vl⟩ := raw
    exact ⟨l,List.mem_cons_of_mem _ hl,vl⟩
theorem const_clause {t xs w} (h : Marked t xs w) (width : xs.length≤16) (p : Nat) (b : Bool) :
    Holds (assignment h) (sampleLit p (!b)::rawLits xs true (fun i => (xs.getD i 0).testBit p == b)) := by
  by_cases bit : w.testBit p=b
  · obtain ⟨v,hv,eq⟩ := tree_point h.base.before p
    obtain ⟨i,hi,ix,yes⟩ := (picked h true).mp hv
    have raw := (raw_holds h width (sense:=true) (check:=fun k => (xs.getD k 0).testBit p == b)).mpr ⟨i,hi,beq_iff_eq.mpr (by change (xs.getD i 0).testBit p=b;rw [ix,eq,h.which,bit]),yes⟩
    obtain ⟨l,hl,vl⟩ := raw
    exact ⟨l,List.mem_cons_of_mem _ hl,vl⟩
  · exact ⟨_,List.mem_cons_self,(sample_value h _ _).trans (by cases b <;> cases e : w.testBit p <;> simp_all [sampleLit])⟩
theorem nonempty_rest {t xs w} (h : Marked t xs w) (width : xs.length≤16) :
    Holds (assignment h) (rawLits xs false (fun _ => true)) := by
  obtain ⟨i,hi,bit⟩ := rest_wire h
  exact (raw_holds h width).mpr ⟨i,hi,rfl,bit⟩
def pairPolarity (i j : Nat) (positive : Bool) : Clause := [⟨i,positive⟩,⟨j,positive⟩]
theorem edge_clause {t xs w} (h : Marked t xs w) (width : xs.length≤16)
    {i j : Nat} (hi : i<xs.length) (hj : j<xs.length) (e : Six)
    (ok : edgeOk t xs (xs.getD i 0) (xs.getD j 0) e=true) (polarity : Bool) :
    Holds (assignment h) (pairPolarity i j polarity) := by
  have opp := opposite h.base ok
  simp only [edgeOk,Bool.and_eq_true] at ok
  have first := ok.1.1.1.1.1
  have third := ok.1.1.2
  simp only [privatePair,Bool.and_eq_true,beq_iff_eq] at first third
  have ai := groupBit h hi first.1.2
  have aj := groupBit h hj third.1.2
  have swap : h.mask.testBit i=true ↔ ¬h.mask.testBit j=true := ai.trans (opp.trans (not_congr aj.symm))
  simp only [Holds,pairPolarity,List.mem_cons,List.mem_singleton,exists_eq_or_imp,exists_eq_left']
  cases polarity <;> cases a : h.mask.testBit i <;> cases b : h.mask.testBit j <;>
    simp_all [assignment,show i<16 by omega,show j<16 by omega]
def cap (xs : List Nat) (bad : Nat) (price : Nat → Nat) := ((partList false xs bad).map price).sum
theorem cap_sound {b : Bool} (xs : List Nat) (m bad : Nat) (price : Nat→Nat)
    (avoid : ∀i<xs.length,bad.testBit i=true → m.testBit i≠b) :
    ((partList b xs m).map price).sum ≤ cap xs bad price := by
  induction xs generalizing m bad with
  | nil => simp [cap,partList]
  | cons x xs ih =>
    have tail := ih (m>>>1) (bad>>>1) (fun i hi h =>
      by have z := avoid (i+1) (by simpa using hi) (by simpa [Nat.testBit_shiftRight,Nat.add_comm] using h)
         simpa [Nat.testBit_shiftRight,Nat.add_comm] using z)
    have head : ¬ (bad.testBit 0=true ∧ m.testBit 0=b) := fun h => avoid 0 (by simp) h.1 h.2
    unfold cap at *
    by_cases chosen : m.testBit 0=b <;> cases bit : bad.testBit 0 <;>
      simp only [partList,chosen,bit,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,
        List.map_cons,List.sum_cons] at * <;> first | contradiction | omega
theorem price_bound {t xs w} (h : Marked t xs w) (which : Bool) (e : Six) (bad : Nat) (width : xs.length≤16)
    (none : ¬Holds (assignment h) (rawLits xs which bad.testBit)) :
    (if which then e.price w else e.price t) ≤ cap xs bad e.price + (if which then 0 else 2*e.price w) := by
  have avoid : ∀i<xs.length,bad.testBit i=true → h.mask.testBit i≠which := by
    intro i hi hit yes
    exact none ((raw_holds h width).mpr ⟨i,hi,hit,yes⟩)
  have more := cap_sound xs h.mask bad e.price avoid
  cases which with
  | true =>
    have before := Unit124102.TreeWeight.tree_weight h.base.before e.price (six_sub e)
    rw [h.which,← h.selected] at before
    simp only [ite_true,Nat.add_zero]
    exact before.trans (by simpa using more)
  | false =>
    have after := Unit124102.TreeWeight.tree_weight h.base.after e.price (six_sub e)
    rw [← h.others,h.which] at after
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.map_coe,Multiset.sum_coe] at after
    simp only [Bool.false_eq_true,ite_false]
    omega
end Unit124102.LastSem

namespace Unit124102.LastSem
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.OneFork Unit124102.TinySAT
def beforeDeviations (e : Six) : Clause :=
  [sampleLit e.p false,sampleLit e.a true,sampleLit e.b true,sampleLit e.q true,sampleLit e.c false,sampleLit e.d false]
theorem lit_miss {t xs w} (h : Marked t xs w) {c : Clause} (miss : ¬Holds (assignment h) c) {p b}
    (occ : sampleLit p b ∈ c) : w.testBit p ≠ b :=
  fun eq => miss ⟨_,occ,(sample_value h _ _).trans eq⟩
theorem start_price {t xs w} (h : Marked t xs w) (width : xs.length≤16) (e : Six) (bad : Nat)
    (small : cap xs bad e.bits ≤ 2) :
    Holds (assignment h) (beforeDeviations e ++ rawLits xs true bad.testBit) := by
  by_contra miss
  have head : ¬Holds (assignment h) (beforeDeviations e) :=
    fun ⟨l,mem,yes⟩ => miss ⟨l,List.mem_append_left _ mem,yes⟩
  have tail : ¬Holds (assignment h) (rawLits xs true bad.testBit) :=
    fun ⟨l,mem,yes⟩ => miss ⟨l,List.mem_append_right _ mem,yes⟩
  have p := lit_miss h head (p:=e.p) (b:=false) (by simp [beforeDeviations])
  have a := lit_miss h head (p:=e.a) (b:=true) (by simp [beforeDeviations])
  have b := lit_miss h head (p:=e.b) (b:=true) (by simp [beforeDeviations])
  have q := lit_miss h head (p:=e.q) (b:=true) (by simp [beforeDeviations])
  have c := lit_miss h head (p:=e.c) (b:=false) (by simp [beforeDeviations])
  have d := lit_miss h head (p:=e.d) (b:=false) (by simp [beforeDeviations])
  have full : e.price w=3 := by
    rw [six_bits]
    simp [Six.bits,pairBit,Bool.eq_true_of_not_eq_false p,Bool.eq_false_of_not_eq_true a,
      Bool.eq_false_of_not_eq_true b,Bool.eq_false_of_not_eq_true q,Bool.eq_true_of_not_eq_false c,
      Bool.eq_true_of_not_eq_false d]
  have bound := price_bound h true e bad width tail
  have eq : e.price=e.bits := funext (six_bits e)
  simp [full,eq] at bound
  omega
def afterDeviations (e : Six) (opt : Nat) : Clause :=
  [afterSingle e.p e.a (opt.testBit 0),afterSingle e.c e.q (opt.testBit 1),
   afterSingle e.p e.b (opt.testBit 2),afterSingle e.d e.q (opt.testBit 3)]
theorem no_pair {t xs w} (h : Marked t xs w) {list : Clause} (miss : ¬Holds (assignment h) list)
    {p q b} (inside : afterSingle p q b ∈ list) : pairBit w p q=false := by
  cases b
  · have v := lit_miss h miss (p:=q) (b:=false) inside
    simp [pairBit,Bool.eq_true_of_not_eq_false v]
  · have v := lit_miss h miss (p:=p) (b:=true) inside
    simp [pairBit,Bool.eq_false_of_not_eq_true v]
theorem end_price {t xs w} (h : Marked t xs w) (width : xs.length≤16) (e : Six) (opt bad : Nat)
    (top : e.bits t=3) (small : cap xs bad e.bits ≤ 2) :
    Holds (assignment h) (afterDeviations e opt ++ rawLits xs false bad.testBit) := by
  by_contra miss
  have head : ¬Holds (assignment h) (afterDeviations e opt) :=
    fun ⟨l,mem,yes⟩ => miss ⟨l,List.mem_append_left _ mem,yes⟩
  have tail : ¬Holds (assignment h) (rawLits xs false bad.testBit) :=
    fun ⟨l,mem,yes⟩ => miss ⟨l,List.mem_append_right _ mem,yes⟩
  have a := no_pair h head (p:=e.p) (q:=e.a) (b:=opt.testBit 0) (by simp [afterDeviations])
  have b := no_pair h head (p:=e.c) (q:=e.q) (b:=opt.testBit 1) (by simp [afterDeviations])
  have c := no_pair h head (p:=e.p) (q:=e.b) (b:=opt.testBit 2) (by simp [afterDeviations])
  have d := no_pair h head (p:=e.d) (q:=e.q) (b:=opt.testBit 3) (by simp [afterDeviations])
  have empty : e.price w=0 := by simp [six_bits,Six.bits,a,b,c,d]
  have bound := price_bound h false e bad width tail
  have eq : e.price=e.bits := funext (six_bits e)
  simp [empty,eq,top] at bound
  omega
def points (req sense : Nat→Bool) : Clause :=
  ((List.range 36).filter req).map (fun i => sampleLit i (sense i))
theorem point_holds {t xs w} (h : Marked t xs w) {req sense} {p}
    (hp : p<36) (hit : req p=true) (bit : w.testBit p=sense p) : Holds (assignment h) (points req sense) :=
  ⟨_,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr hp,hit⟩,rfl⟩,(sample_value h _ _).trans bit⟩
theorem high_bit {z i : Nat} (small : z<2^36) (big : 36 ≤ i) : z.testBit i=false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) big))
theorem bound_tree {s w} (tr : Tree s w) (small : ∀ v∈s,v<2^36) : w<2^36 := by
  induction tr with
  | leaf x => exact small _ (by simp)
  | @merge a b x y op ok _ _ ia ib =>
    have l := ia (fun v hv => small v (Multiset.mem_add.mpr (Or.inl hv)))
    have r := ib (fun v hv => small v (Multiset.mem_add.mpr (Or.inr hv)))
    cases op <;> first | exact Nat.or_lt_two_pow l r | exact Nat.and_lt_two_pow _ r
theorem keep_label {t xs w} (h : Marked t xs w) {v : Nat} (small : xs.all (fun x => decide (x<2^36))=true)
    (limit : v<2^36) (ne : w≠v) :
    Holds (assignment h) (points (fun _=>true) (fun i=> !v.testBit i)) := by
  have ww : w<2^36 := h.which ▸ bound_tree h.base.before (fun x hx => of_decide_eq_true (List.all_eq_true.mp small x
    (by change x∈(xs : Bag);rw [h.base.split];exact Multiset.mem_add.mpr (Or.inl hx))))
  by_contra no;apply ne;apply Nat.eq_of_testBit_eq;intro i
  by_cases hi : i<36
  · cases a : w.testBit i <;> cases b : v.testBit i <;> simp_all
    all_goals exact no (point_holds h hi rfl (by simp [a,b]))
  · rw [high_bit ww (by omega : 36 ≤ i),high_bit (i:=i) limit (by omega : 36 ≤ i)]
def filterMasks (bs : List (Nat×Nat)) (w : Nat) := bs.all (fun pn => (w &&& pn.1 != 0) && (w &&& pn.2 != pn.2))
theorem signed_clause {t xs w} (h : Marked t xs w) {bs : List (Nat×Nat)} (accepted : filterMasks bs w=true)
    {i : Nat} (hi : i<bs.length) (sense : Bool)
    (small : (if sense then (bs.getD i (0,0)).1 else (bs.getD i (0,0)).2)<2^36) :
    Holds (assignment h) (points (if sense then (bs.getD i (0,0)).1.testBit else (bs.getD i (0,0)).2.testBit) (fun _=>sense)) := by
  have mem : bs.getD i (0,0) ∈ bs := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  let m := (bs.getD i (0,0)).1
  let n := (bs.getD i (0,0)).2
  have both : ((w &&& m != 0) && (w &&& n != n)) = true := List.all_eq_true.mp accepted _ mem
  obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp both
  cases sense with
  | true =>
    change m<2^36 at small
    change Holds _ (points m.testBit (fun _ => true))
    by_contra no
    have eq : w &&& m=0 := by
      apply Nat.eq_of_testBit_eq;intro p;rw [Nat.testBit_and,Nat.zero_testBit]
      by_cases hp : p<36
      · cases a : w.testBit p <;> cases b : m.testBit p <;> try rfl
        exact False.elim (no (point_holds h hp b a))
      · rw [high_bit small (by omega : 36 ≤ p),Bool.and_false]
    rw [eq] at pos
    contradiction
  | false =>
    change n<2^36 at small
    change Holds _ (points n.testBit (fun _ => false))
    by_contra no
    have eq : w &&& n=n := by
      apply Nat.eq_of_testBit_eq;intro p;rw [Nat.testBit_and]
      by_cases hp : p<36
      · cases a : w.testBit p <;> cases b : n.testBit p <;> try rfl
        exact False.elim (no (point_holds h hp b a))
      · rw [high_bit small (by omega : 36 ≤ p),Bool.and_false]
    rw [eq] at neg
    simp at neg
end Unit124102.LastSem

namespace Unit124102.LastSem
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.ForkProjection Unit124102.OneFork Unit124102.TinySAT
inductive Claim where
  | before (p q : Nat)
  | after (p q : Nat) (b : Bool)
  | point (p : Nat) (b : Bool)
  | signed (i : Nat) (b : Bool)
  | edge (i j : Nat) (pol : Bool) (e : Six)
  | upstream (e : Six) (bad : Nat)
  | downstream (e : Six) (opt bad : Nat)
  | label (i : Nat)
  | remainder
def getBound (bounds : List (Nat×Nat)) (i : Nat) (b : Bool) :=
  if b then (bounds.getD i (0,0)).1 else (bounds.getD i (0,0)).2
def Claim.data (xs : List Nat) (bounds : List (Nat×Nat)) (labels : List Nat) : Claim→Clause
  | .before p q => valueLits p q ++ rawLits xs true (fun i => cond p q (xs.getD i 0))
  | .after p q b => afterSingle p q b :: rawLits xs false (fun i => cond p q (xs.getD i 0))
  | .point p b => sampleLit p (!b) :: rawLits xs true (fun i => (xs.getD i 0).testBit p == b)
  | .signed i b => points (fun j => (getBound bounds i b).testBit j) (fun _ => b)
  | .edge i j b _ => pairPolarity i j b
  | .upstream e bad => beforeDeviations e ++ rawLits xs true bad.testBit
  | .downstream e opt bad => afterDeviations e opt ++ rawLits xs false bad.testBit
  | .label i => points (fun _ => true) (fun j => !(labels.getD i 0).testBit j)
  | .remainder => rawLits xs false (fun _ => true)
def Claim.ok (t : Nat) (xs : List Nat) (bounds : List (Nat×Nat)) (labels : List Nat) : Claim→Bool
  | .before _ _ | .point _ _ | .remainder => true
  | .after p q _ => pairBit t p q
  | .signed i b => decide (i<bounds.length ∧ getBound bounds i b<2^36)
  | .edge i j _ e => decide (i<xs.length ∧ j<xs.length) && edgeOk t xs (xs.getD i 0) (xs.getD j 0) e
  | .upstream e bad => decide (cap xs bad e.bits ≤ 2)
  | .downstream e _ bad => (e.bits t == 3) && decide (cap xs bad e.bits ≤ 2)
  | .label i => decide (i<labels.length ∧ labels.getD i 0<2^36)
theorem Claim.meaning {t xs w} (h : Marked t xs w) (width : xs.length≤16)
    (caps : xs.all (fun x=>decide (x<2^36))=true) (bounds : List (Nat×Nat)) (labels : List Nat)
    (authorized : filterMasks bounds w=true) (missing : w∉labels) (c : Claim)
    (ok : c.ok t xs bounds labels = true) : Holds (assignment h) (c.data xs bounds labels) := by
  cases c with
  | before p q => exact before_pair h width p q
  | after p q b => exact after_pair h width p q b ok
  | point p b => exact const_clause h width p b
  | signed i b =>
    have good := of_decide_eq_true ok
    cases b <;> exact signed_clause h authorized good.1 _ good.2
  | edge i j b e =>
    have both := Bool.and_eq_true_iff.mp ok
    have ix := of_decide_eq_true both.1
    exact edge_clause h width ix.1 ix.2 e both.2 b
  | upstream e bad => exact start_price h width e bad (of_decide_eq_true ok)
  | downstream e opt bad =>
    have both := Bool.and_eq_true_iff.mp ok
    exact end_price h width e opt bad (beq_iff_eq.mp both.1) (of_decide_eq_true both.2)
  | remainder => exact nonempty_rest h width
  | label i =>
    have good := of_decide_eq_true ok
    have mem : labels.getD i 0∈labels := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem good.1]
    exact keep_label h caps good.2 (fun eq => missing (eq ▸ mem))
def hardCheck (t : Nat) (xs : List Nat) (bounds : List (Nat×Nat)) (labels : List Nat)
    (claims : List Claim) (hints : Hints) (fuel : Nat) :=
  decide (xs.length≤16) && xs.all (fun x=>decide (x<2^36)) && claims.all (Claim.ok t xs bounds labels) &&
    Fast.reject ((claims.map (Claim.data xs bounds labels)).map Fast.compile) fuel hints ⟨0,0⟩
theorem hard_checked {t xs bounds labels claims hints fuel}
    (good : hardCheck t xs bounds labels claims hints fuel=true) {w}
    (auth : filterMasks bounds w=true) (run : Grouped t [w] (xs : Bag)) : w∈labels := by
  obtain ⟨h⟩ := mark_run run
  simp only [hardCheck,Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨⟨width,caps⟩,every⟩,no⟩ := good
  by_contra lack
  apply Fast.unsat (f:=assignment h) _ _ _ _ no
  intro c mem
  obtain ⟨r,inList,rfl⟩ := List.mem_map.mp mem
  exact r.meaning h width caps bounds labels auth lack (List.all_eq_true.mp every _ inList)
def slice (x off n : Nat) := (x >>> off) % (2^n)
def codeSix (x : Nat) : Six := ⟨slice x 0 6,slice x 6 6,slice x 12 6,
    slice x 18 6,slice x 24 6,slice x 30 6⟩
def decodeClaim (c : Nat) : Claim :=
  let x := c>>>4
  match c % 16 with
  | 0 => .before (slice x 0 6) (slice x 6 6)
  | 1 => .after (slice x 0 6) (slice x 6 6) (x.testBit 12)
  | 2 => .point (slice x 0 6) (x.testBit 6)
  | 3 => .signed (slice x 0 2) (x.testBit 2)
  | 4 => .edge (slice x 36 4) (slice x 40 4) (x.testBit 44) (codeSix x)
  | 5 => .upstream (codeSix x) (slice x 36 16)
  | 6 => .downstream (codeSix x) (slice x 52 4) (slice x 36 16)
  | 7 => .label (slice x 0 4)
  | _ => .remainder
def readClaims (dict : Nat) : Nat → Nat → List Claim
  | 0,_ => []
  | n+1,stream => decodeClaim (slice dict (60*(stream % 2048)) 60) :: readClaims dict n (stream>>>11)
def readHints : Nat → Nat → Hints × Nat
  | 0,d => (.leaf,d)
  | n+1,d =>
    let k := d % 64
    let rest := d>>>6
    if k=0 then (.leaf,rest)
    else let l := readHints n rest
         let r := readHints n l.2
         (.split (k-1) l.1 r.1,r.2)
def hardPacked (t : Nat) (xs : List Nat) (bounds : List (Nat×Nat)) (labels : List Nat)
    (dict stream hints : Nat) := hardCheck t xs bounds labels (readClaims dict (stream % 1024) (stream>>>10))
      (readHints 16 hints).1 56
theorem hard_packed {t xs bounds labels dict stream hints}
    (good : hardPacked t xs bounds labels dict stream hints=true) {w}
    (auth : filterMasks bounds w=true) (run : Grouped t [w] (xs : Bag)) : w∈labels :=
  hard_checked good auth run
end Unit124102.LastSem

namespace Unit124102.LastSem.HardData
def dict : Nat := 0x5020858c60e48d60019028c19189040009028c1918904000000000004500000000000003900001301cc1917cd45008858a60648765008458a60648760017558d4a089040007558d4a089040018115a09c8dd40007058748b88a4000000000002100000000000001cc05020858a6064876001a115a09c8dd4001811540938d74000811540938d74001510d40938554000510d409385540012064a60b7c745020858748660a65010858748660a6001a11540938d74000a11540938d740013064a60b7c740000000000020305001054a70648765000854a7064876000200cc3c60805000400cc3c608050010058748660a55020028c18e6106f00081cc18e48d6500400cc3c60806000081cc18e48d50000859028e1cd50000858a60648750000858a40634750001058a6084876000101cc18e48d50000001010e18c50001059028e1cd5500200cc3c608060001058a6064875f000858c60e48d60000858a60848765010028c18e6106f000854a6c648760010058748660a65001058a6064876500101cc18e48d65000858a6064876500081cc18e48d6f000858a60648760001058a60648760000858a6064876000000000007620000000000006620000000000005610000000000003a100000000000031e00000000000011d00000000000075c00000000000065c00000000000061c00000000000029c00000000000005900000000000069800000000000031800000000000071600000000000049300000000000009300000000000055200000000000031200000000000005200000000000054f00000000000038f00000000000068e00000000000050e00000000000020e00000000000014e00000000000010e00000000000004e00000000000000e00000000000054c00000000000074a0000000000005490000000000000890000000000006880000000000005080000000000001480000000000001080000000000000480000000000000080000000000005c70000000000005470000000000005070000000000000470000000000008c600000000000030600000000000080510000000000068500000000000050500000000000038500000000000020400000000000000320000000000038310000000000038300000000000020310000000000068200000000000050200000000000038200000000000014200000000000010200000000000080100000000000038100000000000020100000000000080000000000000038010000000000038000000000000020010000000000014005020058a60648765001058a70648760009128c19189040019058748b88a40009058748b88a45041058a6064876001b215a09c8dd4001a05874cb88a4000a05874cb88a4f01000cc3c608065004058a70648765002058a70648760000000000035705000858748660a6001311cc1917cd4001620d40938554000620d40938554f004014c4460806f002014c4460806000000000002440000000000002020000411cc1917cd40014064a60b7c740004064a60b7c74f00200cc3c608065041058748660a6f010014c4460806f008014c4460806001a128c1918904000a128c1918904001a058748b88a4000a058748b88a4000000000001c10001b21540938d74000b21540938d74001820d40938554000820d40938554502005874c660a6f00800cc3c60806f00400cc3c60806001511cc1917cd4000511cc1917cd40015064a60b7c740005064a60b7c74000000000008020000000000008011000000000003811000000000002011508087566122d76508047566122d765088064a6064c765084064a6064c76001c415a09c8dd4001b128c1918904000b128c1918904001b05874cb88a4000b05874cb88a40000000000005400000000000080500000000000080410000000000038410000000000020415005031949809a65003031949809a60014235a09c7d94001814140938964000814140938964001710d40938554000710d40938554000000000007980000000000017161000000000013c31f010058c48e6106f00105506ce48d6f00085506ce48d6f008058c48e6106001203033c27804000203033c27804000000000002051000000000011851500023052c218065021058c60e48d60019128c1918904000000000002da10000000000025a10000000000019a1001411cc1917cd4000000000002d410000000000025410000000000019410000000000000a05048058c60e48d65044058c60e48d60000000000108a10000000000018105040058c48e6106000000000007d900000000000008a0000000000010871504001400862cc6502001400862cc6500100c10922556500080c10922556001605414828434001203052c27804000203052c27804000000000008cc1000000000001c80000000000003851001755944a089040018215a09c8dd40008215a09c8dd40015251949c81a40005251949c81a40000000000001500000000000000700000000000088405048031d19809a6504201dd1984996504101dd19849965044031d19809a65021058a6064876001a215a09c8dd4000a215a09c8dd40019158748b88a4000000000000a200000000000009e00000000000045a1000000000003da10000000000008c00014369961f80d4001821540938d74000821540938d74000520d40938554001426966138144000426966138144000000000003910000000000006cc10000000000030405021058748660a65011058748660a6001a21540938d74000a21540938d74001720d40938554000720d40938554000000000004541000000000003d415012058a60648765011058a60648760019315a09c8dd40016351949c81a40006351949c81a40018258d49189040018158748b88a4000000000007a10000000000001910000000000007101000000000002480000000000003010001931540938d74000931540938d74000630d409385540015369661381440005369661381440014164a60b7c74000000000007a30000000000004cd10000000000028c0000000000002840000000000002800001b415a09c8dd4000b415a09c8dd40008451949c81a40000000000049e00000000000045d1000000000002dd10000000000039a10000000000021a10000000000009a1000000000007d91000000000004d91000000000004991000000000007d700000000000109010000000000008d00000000000020a0000000000003c300016164a60b7c740000000000009000000000000108d10000000000144510000000000030000000050734638850006054148284340000000000051a0000000000016d51000000000006940000000000001ca0f00101cc18e48d6001a05c14828c54000a05c14828c54000000000006e00000000000002560000000000013d01000000000008831f010058748660a60000000000054d00001058a4063475f001058c60e48d6f001054a6c64876f001058a60648760017054148284340007054148284340020058734640a5f040028c18e61060040058734640a5f020028c18e6106000000000001d60000000000006530f040058c48e6106f020058c48e6106500400d40922556500200d40922556001b05c04828c54000b05c04828c54000805404828434001303033c27804000303033c278040000000000039a0000000000003590000000000007d30000000000008c50000000000007c110018351949c81a40000000000148015042058a6064876001b315a09c8dd4001a228c1918904000a228c1918904001a158748b88a4000a158748b88a4000000000000140f004058c60e48d60002058a4063475f004054a6c64876f002058c60e48d60004058a4063475f002054a6c64876f004058a6064876f002058a60648760018054148284340000000000086000000000000059f00000000000061900000000000029600000000000070410020058748640a5f040064748660a6f004064c60e48d6f00401cc18e48d60040058748640a5f002064c60e48d6f00201cc18e48d6f020064748660a6f004064a6064876f002064a6064876001b05c14828c54000b05c14828c54000805414828434001403033c27804000403033c27804000000000002990000000000005930000000000003d00000000000003ce00000000000058a0000000000006470000000000005870000000000006c310000000000148110000000000048005042058748660a6001830d40938554000830d409385540000000000001a0001b31540938d74000b31540938d74000000000016c31f08006474c660a6f08005874c660a6f00801cc18e4cd6f008064c60e4cd60004064a4063475f00401cc18e4cd6f004064c60e4cd60008064a4063475f04006474c660a6f04005874c660a6500100d40922556500080d40922556001c05c04828c54001905404828434000905404828434001503033c27804000503033c27804000000000003e10000000000007200000000000004de00000000000025b00000000000021a0000000000001990000000000006160000000000014cd10000000000070c00000000000044b0000000000003c90000000000003880000000000003470000000000002c70000000000008c51000000000004451000000000002c51000000000008841000000000016041000000000008431000000000003c31000000000002431000000000004c11000000000014c110000000000078010000000000060010000000000048010000000000018015080015a09819d65024058c60e48d65022058c60e48d65040015a09819d60019228c1918904000000000002e20000000000005200000000000003a00000000000002e00000000000002200000000000002de00000000000119d10000000000085b0000000000001970000000000007d41000000000017101000000000008ca10000000000074600000000000020500000000000014405020058c48e61065010058c48e6106001521cc1917cd4000000000001a300000000000019d00000000000019710000000000119710000000000078c1000000000002c80000000000008c71008001400862cc6f00025414822436f000154148224365004005a09849965002005a0984996004001400862cc65024058a60648765022058a6064876000023052c21806000013052c218060017351949c81a40007351949c81a40019258748b88a4000000000003e30000000000007220000000000005a20000000000004620000000000004220000000000002a200000000000012200000000000046000000000000045d00000000000081a10000000000081a0000000000004990000000000003170000000000004960000000000008d010000000000031000000000000048f0000000000002cd0000000000008cc00000000000074c0000000000002ca00000000000034500000000000070400000000000034105022058748660a65012058748660a6001730d40938554000730d409385540016369661381440006369661381440015264a60b7c740000000000015d00000000000015000000000000044e0000000000008cd1000000000012cd10000000000014c00000000000078005004054a70648765002054a70648760000000000025d10000000000025d00000000000025a00000000000025900000000000035400000000000024a00000000000000470000000000000270000000000000b70000000000000a70000000000000970000000000000870000000000000670000000000000770000000000000570000000000000e70000000000000370000000000000d70000000000000c70020058748660a50040058748660a50002054a6c64875000205506ce1cd50004054a6c64875000405506ce1cd5000017436c08c55000017436c04455000027436c04455000215c58c04815000225c58c04815000013054421805000023054421805000415c58c04815000425c58c048155080130538218065010230344218065010130344218065000a3052c21806500093052c218065040058748660a60040058748660a6f040058748660a65004054a6c64876000013033c21805000023033c218055002054a6c64876f00400c10922556500400c10922556f00200c10922556500200c10922556000211c01824815000221c01824815000215806021c15000225806021c15f00406966120946000425806024816000415806024816000411c01824815000421c01824815000415806021c15f00027436c22c56000425806021c15f00017436c22c56f002069661209460004058a60648750002258060248160002158060248165020058748660a60020058748660a6f020058748660a60004058a6064876500401cc18e48d65000254048224365000154048224360002058a6064876500023033c21806500201cc18e48d6000000000000063000000000000043000000000007630000000000005e30000000000004630000000000001630000000000006e20000000000006a20000000000004610000000000001a10000000000000e10000000000006a00000000000003200000000000001a00000000000000e000000000000055f00000000000019f00000000000005e20000000000001e0000000000008dd00000000000089d10000000000089d0000000000006dd10000000000059d00000000000041d0000000000006dc00000000000069c00000000000075b00000000000071b00000000000069b00000000000065b00000000000061b00000000000059b00000000000041b00000000000029b00000000000089a10000000000089a00000000000071a00000000000065a00000000000061a10000000000041a00000000000011a0000000000008990000000000006d90000000000005990000000000004190000000000008980000000000007580000000000007180000000000006d80000000000006580000000000005980000000000004180000000000002980000000000001180000000000000180000000000007d71000000000004971000000000008960000000000006d60000000000006960000000000006560000000000004160000000000008550000000000007d51000000000007d50000000000006d50000000000006550000000000005950000000000005150000000000004d50000000000004951000000000003d50000000000003550000000000001d50000000000001950000000000008140000000000005940000000000005540000000000004941000000000003940000000000002140000000000005530000000000001930000000000007d20000000000006520000000000005920000000000005120000000000004d20000000000003520000000000001d20000000000001920000000000003510000000000008901000000000007500000000000006d01000000000006d00000000000006500000000000016101000000000005900000000000003500000000000002900000000000001100000000000008cf0000000000006cf00000000000034f00000000000030f00000000000018f00000000000048e00000000000030e00000000000018e0000000000000ce00000000000008e00000000000148d10000000000044d00000000000040d0000000000003cd00000000000038d00000000000030d00000000000018d00000000000088c10000000000060c10000000000048c00000000000044c10000000000044c00000000000040c0000000000003cc1000000000003cc00000000000038c10000000000038c00000000000034c00000000000118c10000000000000c0000000000001cb00000000000018b00000000000088a1000000000006ca1000000000006ca00000000000064a00000000000060a10000000000160a10000000000040a00000000000010a0000000000006c90000000000002890000000000001890000000000002880000000000001880000000000000c80000000000000880000000000004871000000000014871000000000002870000000000002470000000000002070000000000004860000000000003c60000000000002c60000000000002860000000000002460000000000002060000000000001c60000000000000060000000000012c51000000000001050000000000000c50000000000010851000000000000450000000000000050000000000006840000000000005840000000000004040000000000006c30000000000012431000000000001430000000000001030000000000000430000000000001820000000000000c20000000000000420000000000000020000000000004c100000000000048100000000000014100000000000060000000000000118010000000000018000000000000008010000000000108010000000000000085040058a60648765048058a60648765044058a60648760018451949c81a4001a328c1918904000a328c1918904001a258748b88a4000a258748b88a4000000000002d70000000000002c500019451949c81a4000000000000550509006966120946508806966120946001945194dc81a4001b25874cb88a4000b25874cb88a45010058a70648765008058a70648760000000000000530000000000069d00000000000065d00000000000061d00000000000075a00000000000075900000000000071000000000000048d00000000000048700000000000054300000000000008105002058748660a6001646966138144001531cc1917cd40000000000030a0001b41540938d74000b41540938d74000000000008a100000000000089b00000000000089510000000000061510000000000024305044058748660a65024058748660a6001840d40938554000000000002dd0000000000007450000000000000831f00023033c21806f00013033c21806000840d40938554001746966138144000746966138144001631cc1917cd4000000000007161000000000006040f008064a6064c76f004064a6064c760000000000065f00000000000035f0000000000001df00000000000005f0000000000006dd00000000000161d10000000000021b00000000000029a0000000000001d90000000000008d100000000000089000000000000084f00000000000080e0000000000007cd10000000000078c0000000000008cb0000000000008490000000000008080000000000007c71000000000000c00001b328c1918904000b328c1918904001b258748b88a4000b258748b88a40000000000049f0000000000004950000000000010831001c41540938d74000c41540938d74000940d409385540018469661381440008469661381440000000000062200000000000061d10000000000070a1000000000006060000000000000017508005874c660a6504005874c660a6001731cc1917cd4000731cc1917cd40017264a60b7c740007264a60b7c74000000000002e300000000000029d00000000000019a0000000000008991000000000007191000000000006d91000000000006191000000000005970000000000005570000000000005170000000000004d71000000000005d60000000000005d50000000000004d51000000000005d40000000000004d41000000000005d20000000000006100000000000007cd00000000000044d1000000000003cd10000000000038d10000000000060a0000000000014c71000000000004c70000000000002c71000000000002471000000000002071000000000001871000000000001870000000000000840000000000000811f00023054421806f00013054421806510206966120946510106966120946001a65194dc81a4001c328c1918904000c328c1918904001c25874cb88a4000c25874cb88a4000000000004df0000000000014d91000000000004970000000000000d50000000000004d40000000000004cd0000000000008430000000000007c105090058a60648765088058a60648760019551949c81a4001b428c1918904000b428c1918904001b358748b88a4000b358748b88a4000000000002610000000000000a000000000000019e0000000000008dd10000000000071d1000000000012dd10000000000071a1000000000006da00000000000161a10000000000109a10000000000009a0000000000014991000000000001d70000000000007d61000000000004d61000000000004961000000000014961000000000014951000000000002550000000000001d40000000000004501000000000003d01000000000003901000000000013901000000000001cd00000000000018c10000000000018c00000000000088a00000000000170a10000000000070a0000000000002ca10000000000024a10000000000020a10000000000018a10000000000118a10000000000018a00000000000008410000000000108410000000000000300000000000000100000000000000075088058748660a65048058748660a6001c51540938d74000c51540938d74000950d40938554001856966138144000856966138144001741cc1917cd4000000000000632000000000006e100000000000061e00000000000071d00000000000089c0000000000006da10000000000061a0000000000016191000000000008d71000000000008d70000000000004d70000000000014971000000000004571000000000002d71000000000012d71000000000008961000000000006161000000000016161000000000008551000000000006d51000000000003d510000000000025510000000000125510000000000081410000000000149410000000000049400000000000039410000000000021410000000000009410000000000109410000000000009400000000000069000000000000138d10000000000060c00000000000048c10000000000138c10000000000068a0000000000007c70000000000004c71000000000011871000000000007860000000000000851000000000000850000000000000040000000000000830000000000010811000000000000800
def records : List (Nat×Nat) := [(0x1b83606a0d0198320620c01782e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300580a0120200380600a0100180200200038,0x6),
(0x370cc194320630c41843002e0be1782e85c0b61682c8580ae0a02b0550a814c290510a013c2704d09812c2504909011c0584608a110218420821001f83e07a0f0048050080ec1d03907000037,0xc),
(0x1b8770ec1d43a0730e41c43806f05c17c2f06e0ba1702d85a0b21602b8280ac1543686c0a21402786b0d412c250490901a40584608a110218420821001f83e07a0f0048050080ec1d0680ce00038,0xd),
(0x13c0dc4e89c1362684c89812e17c2f05d12c2544a0931242441389011e2384686c11822c4508911021c4308510820c4100e016118228811001fc3f07d0f81ec0387a0081e40107800200036,0x28008),
(0x1b83606a29c530a514828c4d89905c2881682c0562841482812609c1302504808c1102104007c0f01d03806c0d01903005c0b01502804c0901102003c0700d01802c5000a0120200389f00a010018020020003c,0x5),
(0x370ee1d8320ae15a2b05582e0be1785505d0b816c2d0590b015c140560aa150360510a013c548150961282484808e02c2304508810c210410800fc1f03d078024028040760e8340a80ce00037,0xc),
(0x13c0dc4e89c18830c538a614a2905182e05a308370c11802fc160be17a258150bc0520a05d8ba04c094468240460881082003e0780e81c0362280d01903005c4401602a050098120220405c8b801e2dc5b0b510a2d00680c0162cc2200a1642c4580090100184f8050081e40103815e00052,0x30005),
(0x1b8cc19629c530ca1923206382e05a0b05f02905009c1302504808c1102104007c6301e03a0700d81a0320600b81602a050098120220400780e01a0300580a0120200380600a0106280200200038,0x5),
(0x1b8d21a2330658d0194324640c705833c1402704c0881082003e3180f01d03806c0d01903005c3501602a050098120220400780e01a030058440120200380619c00c6680200200034,0x5),
(0xdc3b8761b2360648c818e0b86b82c17c0a86b02804e098128240460881082003a3546a01a0320600b81602a050098120220400780e01a0300580a0120200380600a010628d300200035,0x5),
(0x3746c8d81b836c1702604a0901186c04007828016020034060da01001415,0x5),
(0xdc3b8761d43a4570ad1582ac740970be1782e85b17c39c730e51c8164718530a41442804f09a1305c0e2096128248481c202c230450861042003f07c0f41e0e00080ec1d0df1bc00035,0x2e00c),
(0x1b8770ec3bc770ed15c2b4760eb05c17c2f05d0b816c2d0590b015c140560aa1b4298520a21402786b09812c250490901a40584608a110218420821001f83e07a0f0048050080ec1d0680ce00038,0xc),
(0x370ee1d8788ae15a2b05582e0be1782e85c0b61682c8580ae0a02b0550a814c290510a013c7804c0961282484808e02c2304508810c210410800fc1f03d078024028040760e8340a80ce00037,0xc),
(0x1b8fa1f2330658f81ee3d87a8f412e17c2f05d0b41642c0280ac150798520a21402784e09a1305c04b094124240e1016118228430841042003f07c0f41e0e01e40ec1d03907000034,0xb),
(0xfb1f03dc7a8f40b20a02b05208c10c2103d0780240f,0xb),
(0x800ff89e3fc7f4fe0373f67e8fc9f83ee7d8fa9f43e67c8f89f03de7b8f69ec3d67a8f49e83ce798f29e43c6788f09e03be778ee9dc3b67683b8763b2760eb9d63aa750e99d23a2740e79ce39a730e59ca392720e39c638a710e19c2382700df9be37a6f0dd9ba19832cdc8e83700b8db9b636a25cda1b3364288169b13606bcd71ad3586ac2f1aa3526a02e9a734c694d205b3462f8738a117a394d11a134067c6b19e33a670cd99a332660cb99632a390ca0290b064cc90570506445d99031e638c698c316628c498830e618c29843066081298111a090c00230d85fcbf17d2f8074bd97a2f25e0bb9761165d4ba08a2e65c8270a92e25c00c04d2de5b87816d2d85acb501602a5a4b401102059cb31652c821cb19622c2580af95e172574ae0b82b6388ad15901e560ab8862ac554aa1532a42dca895029e5385b14d29852ca5149290384a394628a510a19422822d0a000c27e4f89e93c2764e89c80b2704dc2313608a4d4599342664c8220a02624c09792e25a4b0958b22544a4940b124e49892924160024041232443809092023e01c3d11e23a4708d91a2324608b91622a450029130084488891018a43c8710d21842c850cd1500088483921041c831050ce410819021bc0e0809001fe2bc7f0fd0003f155,0x701402301224084000050000000058020000300c0020000514f40002000c064050000004025700c4c49308e9b2f),
(0x821038770ec3dc7b0f51e83a02da0640a165022030d81482804d4042140584608a10c210404020f81e83c0120101d8d31bc00025,0xb),
(0x1b9be37a8590aa1442684908a100bc0b10782a32809c1302104007c0f01d03806cbb84e0340640c0172da1a80b015026048088b941c8350620b4141109880800e0187911019a008338014123f438,0x4),
(0x6e8ed1d2394708dd1b2354688cd192314608bcdc22e12e8b51622b4548a51405f44e1782e85c44c16815225448164ca0580ae0a02b0550a888d110f30a41442822109c134b50151728802504943e878a1a1d43886c5993208828021a1a0800fc1f03d07848c702191e48601d8cd21285c6f2091fc3f456,0x4),
(0x1ba4548833065a1442684908a434840b42f05d4820a814858128248138224808fc0f01d0380680c81802e5b43501602a050090112b82e0ad08501c8f85a00c0161185983c47a8f03d80719c00c668020020003c,0x4),
(0x3713c9652c2574ac33065a3846e8c51825537290916a2c45495114a2805a17cd72534a49452805e49e17467a0649c0a926a254481641485832415c140560a888c3624c0a41442822109c2a426a4b1105a80a8b92b82e1250490902dca40e12804f49d00b08c4d8228b34921010083f07c4a07007a49091c8a9142244452303b19a008810de1fc00063,0x16008),
(0x3713ca1942a84506a0940a804fe9f93ea7c4f69e93ca784ee9d8daa754e86b929a524a01786106e4e66945e8e519e0a93902932415d3898c4e01b137a212e42a44416a02a2e4711582ac2dc5b26e0d29b40693f27c4f49d93a0161189b0454d84b89692c4d69a8402694d01e933a664ca45802a644c698930a602183352fa5e0f09752e25b4b44007f8fe1fa00067,0x31608001),
(0x37512a2109a1242290c1702d0580ac150290501581382604a090118220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300500901001c030050081e54380200240437,0x4),
(0xdd46a16512a214628b4860b81602b3460a94502704c094120230440841001f03c0740e01b2ee1385481a0320600b814026048088b801c0340600b0880240400700c0100180200200035,0x4),
(0x3713ca9952aa4546a8950aa053ea794ea9c536a694ca9836a9d53a1ae4a69492805e1842a9399a517a3946782a4e40a4c90574e26354b8243001b1108a91101a8b529610ca554a0e128a4f89d93a26c2cc9812f25c4b54992c1642c549291246488702690f499d3326522c014022644c60ed312904c2980860cd51e3792ea5c4b6a392d1001fc3f463,0x31087001),
(0x6e278eeab4566ac958ab055e705572ad538ab14d2995306d4512755566b929a524a0179552731423942c8293240a15482430008c79aa82ee1385484d496220b50162d0a585c08652aa507094527e4f89e93b27402c231361664c4968815264b0590b152248c910e00f499d3326522c015322a74c6989482614c043066a8f0f09752e25b4b44007f8fe1fa00066,0x27000c42001),
(0x6e3e55daba572ae15bab612e17c2f05d0b62f87285a0ac150298520a21402784e09aad42584a0921207080b08c114220430841042003f07c0f41e0090080ec1d03907000032,0xb),
(0x9e06eaf55cab856ead81705f0bc1742e05b0b41642c0570501582a8540a61482885009e1ac260110961282484808e02c2304508810c210410800fc1f03d078024028040760e86f8de57800037,0x2600b),
(0x6e27965aca592b2163ac658ab11619b54ea9d0d72534a49402f27334a0ac5e8e50540a4c92c2582091378a92da92c4416a02cb004315616c1a49f13b2744d89683c24c9a533abf4cc9948b005226011322634c4a4130a602183355f25e4ba9712da5a2003f84a,0x31001),
(0x1b89e5a2b2d681dd59eb29671c1538ab14d2c45866d53aa7435c94d292500bc309399a517a3946782a4e40a4c90574e26341217c59a5c854a4b1105a9012cc172388ab88616e2d8348e10184fc9f13b27402c9b0454d84b49621a0789ad351232449a533a664ca45802a644c60ec3ca624c2980860cd51e9752e25b51c968800fe1fa00060,0x3128b001),
(0x6e27958ad755eb5959ad555ab514e2d35a4b11619b54ea9d0d72534a49402f0c24e6694730e505465c14992176634121800463ccbe2a809c2a426a4b1105a80b1685982e47115810c2dc5b1481c20309f93e2764e80593608a9b09692c4d69a8919224d29a03d2674cc9948b0054c898d312614c043066a8f0f09752e25b51c968800fe1fa00062,0x27000c5b001),
(0x3713c70558ad755eb5959ad55b2b4d692c45866d4d72534a494067a2431a3cd541721525b4430b65b04f89d13625a4b0589221c01e933a664ca459322a74c6989482614c0430012be4bea3c3c25d4b896d4725a2003f43f,0x27000c58001),
(0x3713ca81702df5bcb11619b51aeb74d72534a49402f27334a2f85e8e5054358c92044060916e04d496220b50162d0b00432db16c3849f13a26c4b5008b14d299d5fa664ca4580291300898d6d2614c04315f28f4ba9712da5a2003f843,0x31001),
(0x13c7fc1b9f84007d9732df5bcb95622c336a9d53a1ae4a69492805e4e6694158bd1ca0a8149920aeb91548244de13d718a9496b884416a580218ab0b61c24f89d93a26c4b570a6a24c48533abf4cc9948b005226011322634c4a4130a602183355f28f4ba9712da5a2003f84e,0x1b0006f1000ac002b6c6001),
(0x4f0371a43446c8d8194324642eb05c0b41602b0540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a013024044082ea5d24d40500901001c032e800a0103c802002b9c38,0x1d005),
(0x13c0dc7d0f95f8bec7c2fa56e0b81685f5f2170d30bd5f0bdc2d2253280a42c057050bd97aaf40ac15579af25e21517804f0d6054252ef5dc4d4220a00861017683d164024032e800a0101d2ec1bcb9c3a,0x1d005),
(0x6ec1d83305608c0d8130105a6a07282a0520a01398b04c094120230440841001f03a0700d81a0320600b81602a05009812022040aa3005d2bfc0500800e46574005008bf801067002bf436,0x4),
(0xdd89b12622c4187b0e61ac051622a4528a18605f358178d405c0b689072059328160c98570501582a86c0a41442806b02ac2c5c30a494bbd750b72963849f8b3140100593091c0019740050080ec340cd610b9c3d,0x7),
(0x2781bb1b634c658c31762cc081702c05668c1505504e098128240460841001f03c0740e01b2ee1385481903005d8ab1402804c090115d4ba49a844012020038065d00103c802002b9c35,0x1d003),
(0x1bb24646c8990b2063ec044b82d0bc6a07282a05009cc582604a08c1082003e0740e01b0320600b86a02ac5009812022c78430b64dcba57731d01a1109187e00e46574005008c7001067002b9c38,0x3),
(0xff89e06ecc59832f65c8d196b2c656ca8171b736c6d44b9b46520b53a85e5f2ca02e1a60b60acd18be1422f472af70b489593b265ecbd57a0560aabcd792f10a888cc0af011a60027a212de1ac0a8105deba8a89491c2bb89f32526a110500430828057683d0782c80492200c999740050080e83c90d5d82a0818de5ce0005c,0x1d003),
(0x1bb39670cdd9b33560225c1685f0bc6a02e1a617abdc2d2253280a42c02864ec997aaf40acbcd792f10a8bc027b3402a92977aea16c3849f8a00821001eb33232ba0028046640e9760a8610b9c38,0x3),
(0x37686d09a0b4067eb959f33d4a4688c8aa94449bcb90a902c5a45c956286cf09d12c676489342676749948b26454e98d312904c29808600257c97d47a5d4b896d4725a2003f433,0x1),
(0x3768e9146c8d8194324640c705c0b41602b0540a41434604e098128230440841001f03c0740e01b2e60680c81802e0580a8140260480881001e0385a00c68a1eda211600a0103c8020023fc37,0x5),
(0x6ed2da52fc5f63e17d0f705c0b53a85f5f2170d30bd5f0bdc2d2253280a42c057050bd97aaf40ac15579af25e21517804f0d60545c04816e2145a1402764e09b04007cd259991600a0101d0d36903fc3a,0x5),
(0x1ba45488c658c31762cd401705d05668c1528a04e098128230440800f81e03a0700d9772e61385481a03005c0a34f69c04da68120222e04280e168031a634422c010018020023fc34,0x3),
(0x6ed592bb55658cadaa02e36a25c2faf934c0ac5f0bd1cabe02d2255ecd4da92f56a2bd02b2f35e4bc42a2f009e5c15a8b80902dc428b42804f820b496664580280407434c540381fe00036,0x3),
(0x1bb5e6bad71adb3f5cad69ac9b54a0904c898c4985ecb90a902c5a0430b65b04f89d1361660f03d2674ccd61aba6454e98d312904c29808600257c97d47a5d4b896d4725a2003f434,0x1),
(0xddb43676ccd95b23636c49502f85d0b8904c834604ebc9b0a4047e07c633600385e80d97309c2a40c81809a05d8ab1402604808aea16cba4228b30800f11e00748e1e5af8020023fc35,0x2),
(0x376ecdd5ba3736e4dc5b836f6dc0b84ba2d0be1b82e85b17c3942d0560da1b02885009e13826b6d1722e0250480d202c23045086104202ed07c0f41e0096d8d61b5b6a6d20ec1d0391bc00037,0xc),
(0x13c0dc4e381700dfdbf37d6f8dec170970be1741582a0aa2504909104e2404788e11a1b04608b114224438b810820c0700b08c114220091001fc3f07d23e1ec0387a6b00103c8026f4de5bc3770020003a,0x28006),
(0x3751a859c037f70ae11c1b826fc0b8161a317c0a01382604a090118220420800f8c603c0740e01b2ee1385481a0320600b8140260480895b01c0340600b2580240400700c0100180200200037,0x3),
(0xddc638b574e29c4b8870e0b84ba2d0be2a82e85b17c3942d0560a81b02885009e2a40a8b9170128240e1016118228430821017683e07a0f004b6c6b0dadb53690760e8698a870c00035,0xb),
(0x13c0dc4e381700dfdc2b84706e08170c21823005f82c05668c1528a68c098128240461b01102104007c0f01d03806cbb84e0340640c01702804c0901110c2145a00c0161100480800c010018020ce0003a,0x30003),
(0xddc6b1b70ae11c1b826a00b81602b3460a94502704c094120230440841001f03c0740e01b2ee1385481a0320600b814026048088b801c0340600b0880240400700c0100180200200035,0x3),
(0xddbfb8e70ae118bb166a00b81602b3460a85d82704c094120230440841001f03c0740e01b2ee1385481a0320600b814026048088b801c0340600b0880240400700c0117f00200200035,0x3),
(0xdd8db1a6fee398bb50722e41c78973660b42f85d41e6805d89212209c1302003a5dc4504e0300540895a10c2104180e016118229311020244007f0fc1f43d8070f43c97f0026f2de1bb87800200039,0x5),
(0x6ee55ca319722e41c782e12e17d2805d12c8104a0931242441388d0400740c015026044432db10a2104180e01a02c220800fe1f83e91f0f601dac00472634dc937800200032,0x5),
(0x37632c61cbb966a00b81602b3460a81402704c094120230440841001f03c0740e01b2ee1385481a0320600b814026048088b801c03406044012020038060083154380200240433,0x3),
(0xe658cb1872ee60171a304c094120230d80800f0502ee1380680c1b402015,0x3),
(0x1bb9d700e71cdb8a712e21c38e805c25c2f85d0b62f8738e61ca39071b9a0a41442804f09c1340804b0941204280b08c11422043084104202ed07c0f41e0096d8d61b5b6a6d20ec1d0391bc00038,0x2e00b),
(0xddc638b740e29c4b9f73c0b84ba2d0be1742d8be1ca1682b06d7341482885009e3c0260b917012824069016118228430821017683e07a0f004b6c6b0dadb53690760e8698a870c00035,0xb),
(0xddc638b740e29c4b8870e0b84ba2d0be1742d8be1ca1682b0547341482885009e3c0260b9170128240e1016118228430821017683e07a0f004b6c6b0dadb53690760e8698a870c00035,0xb),
(0xdd5dba1740e29c4b8870e0b84ba2d0be1742d8be1ca1682b0547341482885009e13826ab51722e0250481c202c23045086104202ed07c0f41e0096d8d61b5b6a6d20ec1d03907000035,0xb),
(0xddc039b74adfdaa3a4746e88740970be175078e40ac38cc72a90a83cc290510a013c2704d0202e07104b0941207080b08c114218410800f81e83c1c03c9b5b6a6d20ec1d0391bc00035,0x2a00a),
(0x2781bb2c6a8e91d1ba205c25d1685f0ba16c5f0e50b41582a39a0a41442804f0d60405c8b80941207080e016118228430821017683e07a0f004b6c6b0dadb53690760e86f8de57800035,0x2600a),
(0x74ccb1aa3a4746e891685b552150290b80901182183c01201c12,0xa),
(0x2003fe7ecfd1f83f2278fb0373f901201c023e7004e09c25c1001ffbfe7fad05fe2d67f6fe9fcbf87eefd9a03f57e8b5df9bf25b2b55f8bf06fefbdf72d47dafb1c73eb7d4fa4741b805c6dcdb1b512e6d1f43e7144c3016be67ca6c1290c21546a17cbe434a6902d82b3462f8738a117a395131a119e259f1be27c2f81ef8d633c6681419132038c1398d318f78c598a312621ee9857b8610c1825302234121800461b0103db2f89bcbd17209c2a4b881809a5bc358f02da5a1b6acc7b4f64b28877b0588b09607ae57caf3d6172570ad15710c5585b9517aaf50a794e16cf4de93d17a0f3ca514979cf34349481c251ca280e28811d0e23e16850006bcc0184fc9f13b27402c9c04626c11459932088f2c211312600289712d1024b0958b2254f28943c9162f21e3a6a78cf14923c4786025e13c17801fc919221c09a53412023e01c3d3bf77c019de919778db1ddbba674ee5ac24722a45002804224444880c521cee1233b776ced5da0a82120e5bd3b3764ec5c93b075e41c8310575c40dbc3ad758409d5baa752ea1d38fd0003f123,0xa407c054000021f00000005300000505f0000000407c0644142b298ef),
(0x39572901a02b54748e8dd10e80b6815022030d81482804d02002c23045086108202ed07c0f41e0096b00101d8d31bc00023,0xa),
(0x2781bc0c81702a04b636c50201702c05668c1505504e098128230440841001f03c0740e01b2ee5cc270a90340640c01702804c090115d4ba49a844012020038065d00103cc07002b9c35,0x1d002),
(0x3782304207c0e81ac04d41a31ca0a85d827316098128240460881082003e0740e01b2ee1385481a0320600b81402604808954600ba57f84401001c8cae8008bfa03867002bf433,0x2),
(0x4f03765b04e093a37440b84ba2d0be1742d8be1cabdc2d0560a814c290510a013c3581009612977aee26a2cc22043082868202ed07c0f47036c5d0d61b5b6a6d20ec1d2ec1bcb9c34,0x1d00a),
(0xde0dc1a8330620bc1660225c2fa5035016c5f0e50b4bd42b0540a61482885009e1ac0aa4a09612a0a9535def4423c140881082084007a0248cae86b091c69b92206a3831,0x8),
(0x1ba4548902a04b636c50701702c05668c1528a04e098128230440841001f03c0740e01b2ee5cc270a90340640c01702804c09011170214070b4018d303db4422c01001bb50023fc34,0x2),
(0x376ab0860942083e0b84ba2d0be1742d8be1cabe02d0560a8e68290510a013c35ab51722e12541e0941220e8e10161142084007cd2599b6c674459b5b6a6d20ec1d0d3070ea433,0xa)]
end Unit124102.LastSem.HardData

namespace Unit124102.LastSem
open Unit124102.FiniteModel Unit124102.ForkForm Unit124102.ForkProjection Unit124102.LastEndgame
def hardRow (i : Nat) : Bool :=
  let c := HardData.records.getD i (0,0)
  hardPacked goal (lastPool i) Unit124102.AllLabels.boundaries (lastLabels i) HardData.dict c.1 c.2
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row0 : hardRow 0 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row1 : hardRow 1 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row2 : hardRow 2 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 : hardRow 3 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 : hardRow 4 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 : hardRow 5 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 : hardRow 6 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7 : hardRow 7 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row8 : hardRow 8 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row9 : hardRow 9 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row10 : hardRow 10 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row11 : hardRow 11 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row12 : hardRow 12 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row13 : hardRow 13 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row14 : hardRow 14 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row15 : hardRow 15 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row16 : hardRow 16 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row17 : hardRow 17 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row18 : hardRow 18 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row19 : hardRow 19 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row20 : hardRow 20 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21 : hardRow 21 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row22 : hardRow 22 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row23 : hardRow 23 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row24 : hardRow 24 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row25 : hardRow 25 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row26 : hardRow 26 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row27 : hardRow 27 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row28 : hardRow 28 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row29 : hardRow 29 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row30 : hardRow 30 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row31 : hardRow 31 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row32 : hardRow 32 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row33 : hardRow 33 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row34 : hardRow 34 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row35 : hardRow 35 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row36 : hardRow 36 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row37 : hardRow 37 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row38 : hardRow 38 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row39 : hardRow 39 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row40 : hardRow 40 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row41 : hardRow 41 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row42 : hardRow 42 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row43 : hardRow 43 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row44 : hardRow 44 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row45 : hardRow 45 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row46 : hardRow 46 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row47 : hardRow 47 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row48 : hardRow 48 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row49 : hardRow 49 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row50 : hardRow 50 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row51 : hardRow 51 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row52 : hardRow 52 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row53 : hardRow 53 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row54 : hardRow 54 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row55 : hardRow 55 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row56 : hardRow 56 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row57 : hardRow 57 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row58 : hardRow 58 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row59 : hardRow 59 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row60 : hardRow 60 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row61 : hardRow 61 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row62 : hardRow 62 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row63 : hardRow 63 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row64 : hardRow 64 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row65 : hardRow 65 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row66 : hardRow 66 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row67 : hardRow 67 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row68 : hardRow 68 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row69 : hardRow 69 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row70 : hardRow 70 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row71 : hardRow 71 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row72 : hardRow 72 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row73 : hardRow 73 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row74 : hardRow 74 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row75 : hardRow 75 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem hard_rows (i : Fin 76) : hardRow i.val = true := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem hard_labels (i : Nat) (hi : i < 76) {w : Nat}
    (allowed : Unit124102.AllLabels.allowed w = true)
    (run : Grouped goal [w] (lastPool i : Bag)) : w ∈ lastLabels i := by
  exact hard_packed (hard_rows ⟨i,hi⟩) allowed run
end Unit124102.LastSem

namespace Unit124102
theorem fromExclusion (absent : ¬ Boundary.possible AllLabels.allowed 4 (FiniteModel.start : ForkForm.Bag)) :
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 653341883 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 653341883 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  refine ⟨upperBound,?_⟩
  intro C hm _ hr
  by_contra! small
  obtain ⟨fs,len,allowed,run⟩ := AllLabels.counterexample hm hr (by omega)
  exact absent ⟨fs,len,allowed,run⟩
end Unit124102

end PEqualNP.Outside.V_meta_124102__k15_aux

theorem PEqualNP.Outside.V_meta_124102__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 653341883 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 653341883 (6 * i.val + j.val)) C →
  15 ≤ C.size)) :=
  PEqualNP.Outside.V_meta_124102__k15_aux.Unit124102.fromExclusion (PEqualNP.Outside.V_meta_124102__k15_aux.Unit124102.Frontier.noCounterexample
    (PEqualNP.Outside.V_meta_124102__k15_aux.Unit124102.FinalGate.hardWithLabels (fun i hi w hw run => PEqualNP.Outside.V_meta_124102__k15_aux.Unit124102.LastSem.hard_labels i hi hw run)))
