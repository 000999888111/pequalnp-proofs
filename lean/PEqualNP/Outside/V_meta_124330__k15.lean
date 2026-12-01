import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124330__k15_aux

namespace KnownLower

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

theorem chain_score {ops : α → α → Finset α} {goal : α} (val : α → Nat)
    (sub : ∀ a b, ∀ z ∈ ops a b, val z ≤ val a + val b)
    {gs : List (α × α × α)} {s : Finset α}
    (h : liveChain ops goal gs s) (hc : s.card = gs.length + 1) :
    val goal ≤ s.sum val := by
  induction gs generalizing s with
  | nil =>
    change s = {goal} at h
    simp [h]
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨_, _, _, hgate, hout, rest, rfl, tail⟩
    have hz : z ∉ rest := fun hm => hout (by simp [hm])
    have hnext := chain_card tail
    rw [Finset.card_insert_of_notMem hz] at hnext
    simp only [List.length_cons] at hc
    have ha₀ := Finset.card_insert_le a (insert b rest)
    have hb₀ := Finset.card_insert_le b rest
    have ha : a ∉ insert b rest := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hc
      omega
    have hb : b ∉ rest := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at ha₀
      rw [Finset.insert_eq_of_mem hm] at hc
      omega
    have ih' := ih tail (by rw [Finset.card_insert_of_notMem hz]; omega)
    rw [Finset.sum_insert hz] at ih'
    rw [Finset.sum_insert ha, Finset.sum_insert hb]
    have hz' := sub a b z hgate
    omega

theorem sum_list_score (val : α → Nat) {ws : List α} (hn : ws.Nodup) :
    ws.toFinset.sum val = (ws.map val).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨hw, hws⟩ := List.nodup_cons.mp hn
    simp [Finset.sum_insert, hw, ih hws]

end Live

abbrev W := BitVec 128

def ops (x y : W) : List W := [x &&& y, x ||| y].filter (fun z => z != 0 && z != BitVec.allOnes 128)

def sep (x : W) : BitVec 64 := ((x >>> 64) &&& ~~~x).setWidth 64

def cuts (ws : List W) : BitVec 64 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 64) ++ (0 : BitVec 64)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28]

def inputs : List W := rawInputs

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

def differs (i : Fin 64) (w : W) : Prop :=
  w.getLsbD (64 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (64 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (64 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 64, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 64) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 128 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {gs : List (W × W × W)} {ws : List W} (h : liveChain basicOps goal gs ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := chain_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 64)[j]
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
  z == 0 || z == BitVec.allOnes 128 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 128) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 128) :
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
    · exact ⟨BitVec.allOnes 128, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 128 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 128 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 128 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 128 ∨ t ∈ available ∨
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
      · by_cases h1 : x &&& y = BitVec.allOnes 128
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
      · by_cases h1 : x ||| y = BitVec.allOnes 128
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
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 128) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 128 ∨ z ∈ av) : represents av (w ++ [z]) := by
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

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

structure ScorePoints where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

def wireScore (q : ScorePoints) (w : W) : Nat :=
  let x := w.toNat
  value6 (x.testBit q.a) (x.testBit q.b) (x.testBit q.c)
    (x.testBit q.d) (x.testBit q.e) (x.testBit q.f)

theorem score_ops (q : ScorePoints) (a b : W) (z : W) (hz : z ∈ basicOps a b) :
    wireScore q z ≤ wireScore q a + wireScore q b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz.1 with rfl | rfl
  · simpa only [wireScore, BitVec.toNat_and, Nat.testBit_and] using value6_and
      (a.toNat.testBit q.a) (a.toNat.testBit q.b) (a.toNat.testBit q.c)
      (a.toNat.testBit q.d) (a.toNat.testBit q.e) (a.toNat.testBit q.f)
      (b.toNat.testBit q.a) (b.toNat.testBit q.b) (b.toNat.testBit q.c)
      (b.toNat.testBit q.d) (b.toNat.testBit q.e) (b.toNat.testBit q.f)
  · simpa only [wireScore, BitVec.toNat_or, Nat.testBit_or] using value6_or
      (a.toNat.testBit q.a) (a.toNat.testBit q.b) (a.toNat.testBit q.c)
      (a.toNat.testBit q.d) (a.toNat.testBit q.e) (a.toNat.testBit q.f)
      (b.toNat.testBit q.a) (b.toNat.testBit q.b) (b.toNat.testBit q.c)
      (b.toNat.testBit q.d) (b.toNat.testBit q.e) (b.toNat.testBit q.f)

def enoughScore (q : ScorePoints) : List W → Nat → Bool
  | [], need => need == 0
  | w :: ws, need =>
    let v := wireScore q w
    if need ≤ v then true else enoughScore q ws (need - v)

theorem enoughScore_of_sum (q : ScorePoints) (ws : List W) (need : Nat)
    (h : need ≤ (ws.map (wireScore q)).sum) : enoughScore q ws need = true := by
  induction ws generalizing need with
  | nil => simp at h; simp [enoughScore, h]
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons] at h
    dsimp only [enoughScore]
    split
    · rfl
    · apply ih; omega

def scorePool : List ScorePoints :=
  [⟨112, 64, 118, 0, 1, 4⟩,
   ⟨82, 88, 106, 3, 1, 4⟩,
   ⟨76, 64, 88, 1, 0, 5⟩,
   ⟨100, 106, 118, 4, 0, 3⟩,
   ⟨94, 106, 112, 4, 1, 3⟩,
   ⟨70, 64, 82, 1, 0, 4⟩]

theorem pool_score : ∀ q ∈ scorePool, wireScore q goal = 3 := by
  intro q hq
  simp only [scorePool, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def scoreGuard (extra : Nat) (ws : List W) : Bool :=
  extra != 0 || scorePool.all (fun q => enoughScore q ws 3)

theorem scoreGuard_ok {n extra : Nat} {ws : List W} {gs : List (W × W × W)}
    (hn : ws.Nodup) (hlen : gs.length ≤ n) (room : extra + ws.length = n + 1)
    (h : liveChain basicOps goal gs ws.toFinset) : scoreGuard extra ws = true := by
  by_cases he : extra = 0
  · subst extra
    simp only [scoreGuard, ne_eq, bne_self_eq_false, Bool.false_or, List.all_eq_true]
    intro q hq
    apply enoughScore_of_sum
    have hcard := chain_card h
    rw [List.toFinset_card_of_nodup hn] at hcard
    have exactCard : ws.toFinset.card = gs.length + 1 := by
      rw [List.toFinset_card_of_nodup hn]
      omega
    have hsum := chain_score (wireScore q) (score_ops q) h exactCard
    rw [sum_list_score _ hn, pool_score q hq] at hsum
    exact hsum
  · simp [scoreGuard, he]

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
  | k + 3, extra, last, ws => scoreGuard extra ws && (ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra last (optimized (k + 2)) a b r))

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
        have pass := scoreGuard_ok hn hlen room h
        cases gs with
        | nil =>
          simp only [optimized, pass, Bool.true_and]
          simp [singleton_list hn h]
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
          simp only [optimized, pass, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
          right
          rcases hm with direct | swap
          · exact ⟨(a, b, r), direct, go hp hs hz hg_ord⟩
          · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm])
              (ops_swap a b ▸ hz) (by rcases hg_ord with h | h | h; exact .inr (.inl h); exact .inl h; exact .inr (.inr h))⟩

def A : Fin 4 → Fin 4 → Bool := fun u v : Fin 4 => (14285 : ℕ).testBit (4 * u.val + v.val)

def posL : List (Fin 4 × Fin 4) := [(0, 0), (0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1)]

def negL : List (Fin 4 × Fin 4) := [(0, 1), (1, 0), (1, 1), (2, 3), (3, 2), (3, 3)]

def samp (k : Fin 128) : Fin 4 × Fin 4 :=
  if k.val < 64 then negL.getD (k.val % 6) (0, 0) else posL.getD (((k.val - 64) / 6) % 10) (0, 0)

theorem input_rows : ∀ k : Fin 128,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 128, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 128) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (rows_eval C hr)

theorem inputs_nodup : inputs.Nodup := by decide +kernel

abbrev SearchState := Nat × Nat × List W
def result (d : Nat) (s : SearchState) : Bool := optimized d s.1 s.2.1 s.2.2

def coverNext (d : Nat) (states : List SearchState) (e l : Nat) (ws : List W) : Bool :=
  if (e,l,ws) ∈ states then false else optimized d e l ws

theorem coverNext_eq {d : Nat} {states : List SearchState}
    (h : states.all (fun s => !(result d s)) = true) :
    coverNext d states = optimized d := by
  funext e l ws
  unfold coverNext
  split
  next hm =>
    have hh := List.all_eq_true.mp h (e,l,ws) hm
    change !(optimized d e l ws) = true at hh
    cases hc : optimized d e l ws
    · rfl
    · simp [hc] at hh
  next => rfl

def coverLayer (d : Nat) (s : SearchState) (states : List SearchState) : Bool :=
  scoreGuard s.1 s.2.2 && (s.2.2 == [goal] ||
    (pairs s.2.2).any (fun (a,b,r) => dispatch s.1 s.2.1 (coverNext d states) a b r))

theorem coverResult {k : Nat} {s : SearchState} {states : List SearchState}
    (h : states.all (fun w => !(result (k+2) w)) = true)
    (hl : coverLayer (k+2) s states = false) : result (k+3) s = false := by
  unfold coverLayer at hl
  rw [coverNext_eq h] at hl
  exact hl

def cw0 : W := 0xf00000000000003f0000000000000000
def cw1 : W := 0xf00000000003ffff1041041041041041
def cw2 : W := 0xf03f000fc000003f2082082082082082
def cw3 : W := 0x3ffc00006186186186186186
def cw4 : W := 0xffffc00000008208208208208208
def cw5 : W := 0xfff0000000000000c30c30c30c30c30
def cw6 : W := 0xfc003f0000000005145145145145145
def cw7 : W := 0xfc0000fc0fc00410410410410410
def cw8 : W := 0x3f03f0008a28a28a28a28a28
def cw9 : W := 0xf00000003ffc003f6186186186186186
def cw10 : W := 0xf000ffffc000003f8208208208208208
def cw11 : W := 0xffff00000000003f0c30c30c30c30c30
def cw12 : W := 0xffc003f00000003f5145145145145145
def cw13 : W := 0xf000fc0000fc0fff0410410410410410
def cw14 : W := 0xf00000003f03f03f8a28a28a28a28a28
def cw15 : W := 0xf03f000fc003ffff30c30c30c30c30c3
def cw16 : W := 0xf00000003fffffff71c71c71c71c71c7
def cw17 : W := 0xffc003f00003ffff5145145145145145
def cw18 : W := 0xf03f000ffffc003f6186186186186186
def cw19 : W := 0xffff03ffc000003f71c71c71c71c71c7
def cw20 : W := 0x4104104104104104
def cw21 : W := 0xffc003f03fffffff71c71c71c71c71c7
def cw22 : W := 0x3f0000000000000000000000000
def cw23 : W := 0xffc0ffffc003ffffd34d34d34d34d34d
def cw24 : W := 0xfc00000000000000000000000000000
def cw25 : W := 0xffff03f00003ffff5d75d75d75d75d75
def cw26 : W := 0xffff03ffc003ffff71c71c71c71c71c7
def cw27 : W := 0xfc00000000000000000
def cw28 : W := 0xffc0fff000ffffff5555555555555555
def cw29 : W := 0x3f0000000000000000000
def cw30 : W := 0xffc003f03f03ffffdb6db6db6db6db6d
def cw31 : W := 0xffff000fc000003f2cb2cb2cb2cb2cb2
def cw32 : W := 0x3ffc0fc06186186186186186
def cw33 : W := 0xffffc0000fc08208208208208208
def cw34 : W := 0xfff000000000fc00c30c30c30c30c30
def cw35 : W := 0xf03f000fc0000fff2082082082082082
def cw36 : W := 0xfc003f000000fc05145145145145145
def cw37 : W := 0x3f03ffc08a28a28a28a28a28
def cw38 : W := 0xf000fc0000ffffff1451451451451451
def cw39 : W := 0xffffc0000fc0fc00c30c30c30c30c30
def cw40 : W := 0xfc003fffffc08e38e38e38e38e38
def cw41 : W := 0xfc003f03ffc000071c71c71c71c71c7
def cw42 : W := 0xfffffffc00000008e38e38e38e38e38
def cw43 : W := 0xffffff03f0008a28a28a28a28a28
def cw44 : W := 0xfff00003f03f0008e38e38e38e38e38
def cw45 : W := 0x3ffff0006186186186186186
def cw46 : W := 0xffffc003f0008208208208208208
def cw47 : W := 0xfff00000003f0000c30c30c30c30c30
def cw48 : W := 0xf03f000fc003f03f2082082082082082
def cw49 : W := 0xfc003f00003f0005145145145145145
def cw50 : W := 0xfc0000ffffc00410410410410410
def cw51 : W := 0xf00000003f03ffff9a69a69a69a69a69
def cw52 : W := 0xf000ffffc003ffff9249249249249249
def cw53 : W := 0x3f0000000000000000000000
def cw54 : W := 0xf03f000fffffffff71c71c71c71c71c7
def cw55 : W := 0xfc00000000000000000000000
def cw56 : W := 0xf03ffffffffc003fe38e38e38e38e38e
def cw57 : W := 0x3f0000000000000000000000000000
def cw58 : W := 0xffff000ffffc003f6db6db6db6db6db6
def cw59 : W := 0xffff03fffffc003f71c71c71c71c71c7
def cw60 : W := 0xfc00000000000000000000
def cw61 : W := 0xf03ffc0ffffc0fff6596596596596596
def cw62 : W := 0xf03f000ffffff03febaebaebaebaebae
def cw63 : W := 0xffff00000003ffff1c71c71c71c71c71
def cw64 : W := 0xf03fffffc000003fa28a28a28a28a28a
def cw65 : W := 0xf03ffc0fc0fc0fff2492492492492492
def cw66 : W := 0x1041041041041041
def cw67 : W := 0xfc0fffffffc0000f3cf3cf3cf3cf3cf
def cw68 : W := 0xfff03f03ffc00007df7df7df7df7df7
def cw69 : W := 0x2082082082082082
def cw70 : W := 0xfc0fff03ffc0fc075d75d75d75d75d7
def cw71 : W := 0xfc003f03ffff000fbefbefbefbefbef
def cw72 : W := 0xfc0000000fc00000000000000000000
def cw73 : W := 0xffffff03ffc0fc07df7df7df7df7df7
def cw74 : W := 0xfffffc0000ffffff1c71c71c71c71c71
def cw75 : W := 0xfc00000000000000000000000000
def cw76 : W := 0xfffffffc0fc0fc08e38e38e38e38e38
def cw77 : W := 0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2
def cw78 : W := 0x820820820820820
def cw79 : W := 0xffffc003fffffc08e38e38e38e38e38
def cw80 : W := 0xf03f000fff03f03faaaaaaaaaaaaaaaa
def cw81 : W := 0xfc000003f0000000000000000000000
def cw82 : W := 0xfff03f03ffff000ffffffffffffffff
def cw83 : W := 0xffff00003f03ffff9e79e79e79e79e79
def cw84 : W := 0x8208208208208208
def cw85 : W := 0xfffffffff03f0008e38e38e38e38e38
def cw86 : W := 0xffff000fff03f03faebaebaebaebaeba
def cw87 : W := 0x410410410410410
def cw88 : W := 0xfff00003ffc00006db6db6db6db6db6
def cw89 : W := 0xfc0ffffc0000000d34d34d34d34d34d
def cw90 : W := 0xfff03f0000000005d75d75d75d75d75
def cw91 : W := 0xfc0fff000fc0fc05555555555555555
def cw92 : W := 0xf000000000ffffff1041041041041041
def cw93 : W := 0xffffc0fc00008208208208208208
def cw94 : W := 0xfff000000fc00000c30c30c30c30c30
def cw95 : W := 0xf03f000fc0fc003f2082082082082082
def cw96 : W := 0xfc003f000fc00005145145145145145
def cw97 : W := 0x3ffff0008a28a28a28a28a28
def cw98 : W := 0xfc003ffc0fc06596596596596596
def cw99 : W := 0xf00000003f03ffff1041041041041041
def cw100 : W := 0xffffff0000008208208208208208
def cw101 : W := 0xfff00003f0000000c30c30c30c30c30
def cw102 : W := 0xf03f000fff00003f2082082082082082
def cw103 : W := 0xfc003f03f0000005145145145145145
def cw104 : W := 0xfc003ffc0fc00410410410410410
def cw105 : W := 0x3ffff000ebaebaebaebaebae
def cw106 : W := 0xfffffffc0000e38e38e38e38e38e
def cw107 : W := 0xffffffffc003ffff9e79e79e79e79e79
def cw108 : W := 0xffffffffffc0000efbefbefbefbefbe
def cw109 : W := 0x3f000fc00000000000000000000000
def cw110 : W := 0xffffffffc000003faebaebaebaebaeba
def cw111 : W := 0xfc003f0000000000000000000000000
def cw112 : W := 0xfffffffc0000000df7df7df7df7df7d
def cw113 : W := 0xfc00000000000410410410410410
def cw114 : W := 0x8a28a28a28a28a28
def cw115 : W := 0xf000000fc003ffff1041041041041041
def cw116 : W := 0xffffc00006186186186186186
def cw117 : W := 0xfff000fc00000000c30c30c30c30c30
def cw118 : W := 0xfc003ffc00000005145145145145145
def cw119 : W := 0xfc0fc0fc0fc00410410410410410
def cw120 : W := 0xfff03f0008a28a28a28a28a28
def cw121 : W := 0xf00003f00003ffff1041041041041041
def cw122 : W := 0x3f03ffc00006186186186186186
def cw123 : W := 0xfff03f0000000000c30c30c30c30c30
def cw124 : W := 0xf03f03ffc000003f2082082082082082
def cw125 : W := 0xfff000fc0fc00410410410410410
def cw126 : W := 0x3f03f03f0008a28a28a28a28a28
def cw127 : W := 0xf000fc000003ffff1041041041041041
def cw128 : W := 0xfc003ffc00006186186186186186
def cw129 : W := 0xf000fc003fffffff71c71c71c71c71c7
def cw130 : W := 0xf03ffc0ffffc003f6186186186186186
def cw131 : W := 0xfc0fff03ffc000071c71c71c71c71c7
def cw132 : W := 0xffffc0fc0fc08618618618618618
def cw133 : W := 0xffffc00000000000c30c30c30c30c30
def cw134 : W := 0xf03ffc0fc000003f2082082082082082
def cw135 : W := 0xfc0fff0000000005145145145145145
def cw136 : W := 0xfc003f03f0008a28a28a28a28a28
def cw137 : W := 0xffffffffffc08e38e38e38e38e38
def cw138 : W := 0x3ffc00000000000000000000
def cw139 : W := 0xf000ffffff03ffff9a69a69a69a69a69
def cw140 : W := 0xfffffffff000ebaebaebaebaebae
def cw141 : W := 0xffffffffff03ffff9e79e79e79e79e79
def cw142 : W := 0xffffffffffff000efbefbefbefbefbe
def cw143 : W := 0xffffffffff03f03faebaebaebaebaeba
def cw144 : W := 0xfffffffff03f000df7df7df7df7df7d
def cw145 : W := 0xfffffffffffffc08e38e38e38e38e38
def cw146 : W := 0xf03fffffff03f03faaaaaaaaaaaaaaaa
def cw147 : W := 0xfc0ffffff03f000db6db6db6db6db6d
def cw148 : W := 0xf000ffffff03f03f8a28a28a28a28a28
def cw149 : W := 0x3f03f0000000000000000000000
def cw150 : W := 0xfc0fffffffff000fbefbefbefbefbef
def cw151 : W := 0xfc00000000000820820820820820
def cw152 : W := 0xffffc003ffc0fc06db6db6db6db6db6
def cw153 : W := 0xffffff000fc0fc05d75d75d75d75d75
def cw154 : W := 0xfc003f03f03f000db6db6db6db6db6d
def cw155 : W := 0xf03f00000003ffff1041041041041041
def cw156 : W := 0x3f00003ffc00006186186186186186
def cw157 : W := 0x3fffffc00000008208208208208208
def cw158 : W := 0xfff03f0000000005145145145145145
def cw159 : W := 0x3ffc0000fc0fc00410410410410410
def cw160 : W := 0x3f00003f03f0008a28a28a28a28a28
def cw161 : W := 0xffc000000003ffff1041041041041041
def cw162 : W := 0xfc000003ffc00006186186186186186
def cw163 : W := 0xfc0ffffc00000008208208208208208
def cw164 : W := 0xffff000fc000003f2082082082082082
def cw165 : W := 0xfc0fc0000fc0fc00410410410410410
def cw166 : W := 0xfc000003f03f0008a28a28a28a28a28
def cw167 : W := 0x3ffc00000000000000000
def cw168 : W := 0xfffffc003fffffff9e79e79e79e79e79
def cw169 : W := 0xffffc003fffffc0efbefbefbefbefbe
def cw170 : W := 0xfc00000000008208208208208208
def cw171 : W := 0xfffffc0fffffffffaebaebaebaebaeba
def cw172 : W := 0xffffff03fffffc0df7df7df7df7df7d
def cw173 : W := 0xfffffc0000fc0fff0c30c30c30c30c30
def cw174 : W := 0xfff00003ffff000efbefbefbefbefbe
def cw175 : W := 0xfff03f03f03f000df7df7df7df7df7d
def cw176 : W := 0xffff00003f03f03f8e38e38e38e38e38
def cw177 : W := 0x3f00003f0000000000000000000000
def cw178 : W := 0xffff000ffffff03fefbefbefbefbefbe
def cw179 : W := 0xf000fc003fffffff9e79e79e79e79e79
def cw180 : W := 0xfc003fffffc0efbefbefbefbefbe
def cw181 : W := 0xc30c30c30c30c30
def cw182 : W := 0xf03ffc0fffffffffaebaebaebaebaeba
def cw183 : W := 0xfc0fff03fffffc0df7df7df7df7df7d
def s0 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw3,cw4,cw5,cw6,cw7,cw8])
def s1 : SearchState := (1,0xf00000003ffc003f6186186186186186,[cw9,cw1,cw2,cw4,cw5,cw6,cw7,cw8])
def s2 : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw0,cw1,cw2,cw4,cw5,cw6,cw7,cw8])
def s3 : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw3,cw1,cw2,cw4,cw5,cw6,cw7,cw8])
def s4 : SearchState := (1,0xf000ffffc000003f8208208208208208,[cw10,cw1,cw2,cw3,cw5,cw6,cw7,cw8])
def s5 : SearchState := (0,0xf000ffffc000003f8208208208208208,[cw10,cw0,cw1,cw2,cw3,cw5,cw6,cw7,cw8])
def s6 : SearchState := (0,0xf000ffffc000003f8208208208208208,[cw10,cw4,cw1,cw2,cw3,cw5,cw6,cw7,cw8])
def s7 : SearchState := (1,0xffff00000000003f0c30c30c30c30c30,[cw11,cw1,cw2,cw3,cw4,cw6,cw7,cw8])
def s8 : SearchState := (0,0xffff00000000003f0c30c30c30c30c30,[cw11,cw0,cw1,cw2,cw3,cw4,cw6,cw7,cw8])
def s9 : SearchState := (0,0xffff00000000003f0c30c30c30c30c30,[cw11,cw5,cw1,cw2,cw3,cw4,cw6,cw7,cw8])
def s10 : SearchState := (1,0xffc003f00000003f5145145145145145,[cw12,cw1,cw2,cw3,cw4,cw5,cw7,cw8])
def s11 : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw0,cw1,cw2,cw3,cw4,cw5,cw7,cw8])
def s12 : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw6,cw1,cw2,cw3,cw4,cw5,cw7,cw8])
def s13 : SearchState := (1,0xf000fc0000fc0fff0410410410410410,[cw13,cw1,cw2,cw3,cw4,cw5,cw6,cw8])
def s14 : SearchState := (0,0xf000fc0000fc0fff0410410410410410,[cw13,cw0,cw1,cw2,cw3,cw4,cw5,cw6,cw8])
def s15 : SearchState := (0,0xf000fc0000fc0fff0410410410410410,[cw13,cw7,cw1,cw2,cw3,cw4,cw5,cw6,cw8])
def s16 : SearchState := (1,0xf00000003f03f03f8a28a28a28a28a28,[cw14,cw1,cw2,cw3,cw4,cw5,cw6,cw7])
def s17 : SearchState := (0,0xf00000003f03f03f8a28a28a28a28a28,[cw14,cw0,cw1,cw2,cw3,cw4,cw5,cw6,cw7])
def s18 : SearchState := (0,0xf00000003f03f03f8a28a28a28a28a28,[cw14,cw8,cw1,cw2,cw3,cw4,cw5,cw6,cw7])
def s19 : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw0,cw3,cw4,cw5,cw6,cw7,cw8])
def s20 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw0,cw3,cw4,cw5,cw6,cw7,cw8])
def s21 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw2,cw0,cw3,cw4,cw5,cw6,cw7,cw8])
def s22 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw0,cw2,cw4,cw5,cw6,cw7,cw8])
def s23 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw0,cw2,cw4,cw5,cw6,cw7,cw8])
def s24 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw3,cw0,cw2,cw4,cw5,cw6,cw7,cw8])
def s25 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw0,cw2,cw3,cw4,cw5,cw7,cw8])
def s26 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw0,cw2,cw3,cw4,cw5,cw7,cw8])
def s27 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw0,cw2,cw3,cw4,cw5,cw7,cw8])
def s28 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw0,cw1,cw4,cw5,cw6,cw7,cw8])
def s29 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw0,cw1,cw4,cw5,cw6,cw7,cw8])
def s30 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw0,cw1,cw4,cw5,cw6,cw7,cw8])
def s31 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw0,cw1,cw3,cw4,cw5,cw7,cw8])
def s32 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw0,cw1,cw3,cw4,cw5,cw7,cw8])
def s33 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw6,cw0,cw1,cw3,cw4,cw5,cw7,cw8])
def s34 : SearchState := (3,0xffc003f00003ffff5145145145145145,[cw17,cw3,cw4,cw5,cw2,cw7,cw8])
def s35 : SearchState := (1,0x4104104104104104,[cw20,cw17,cw3,cw4,cw5,cw2,cw7,cw8])
def s36 : SearchState := (2,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw17,cw4,cw5,cw2,cw7,cw8])
def s37 : SearchState := (1,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw17,cw3,cw4,cw5,cw2,cw7,cw8])
def s38 : SearchState := (1,0x3f0000000000000000000000000,[cw22,cw17,cw4,cw3,cw5,cw2,cw7,cw8])
def s39 : SearchState := (1,0xffc0ffffc003ffffd34d34d34d34d34d,[cw23,cw17,cw4,cw3,cw5,cw2,cw7,cw8])
def s40 : SearchState := (1,0xfc00000000000000000000000000000,[cw24,cw17,cw5,cw3,cw4,cw2,cw7,cw8])
def s41 : SearchState := (1,0xffff03f00003ffff5d75d75d75d75d75,[cw25,cw17,cw5,cw3,cw4,cw2,cw7,cw8])
def s42 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw17,cw2,cw3,cw4,cw5,cw7,cw8])
def s43 : SearchState := (1,0xffff03ffc003ffff71c71c71c71c71c7,[cw26,cw17,cw2,cw3,cw4,cw5,cw7,cw8])
def s44 : SearchState := (1,0xfc00000000000000000,[cw27,cw17,cw7,cw3,cw4,cw5,cw2,cw8])
def s45 : SearchState := (1,0xffc0fff000ffffff5555555555555555,[cw28,cw17,cw7,cw3,cw4,cw5,cw2,cw8])
def s46 : SearchState := (1,0x3f0000000000000000000,[cw29,cw17,cw8,cw3,cw4,cw5,cw2,cw7])
def s47 : SearchState := (1,0xffc003f03f03ffffdb6db6db6db6db6d,[cw30,cw17,cw8,cw3,cw4,cw5,cw2,cw7])
def s48 : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw17,cw3,cw4,cw7,cw8])
def s49 : SearchState := (1,0xfc00000000000000000,[cw27,cw1,cw7,cw3,cw4,cw5,cw2,cw6,cw8])
def s50 : SearchState := (1,0x3ffc0fc06186186186186186,[cw32,cw1,cw7,cw4,cw5,cw2,cw6,cw8])
def s51 : SearchState := (0,0x3ffc0fc06186186186186186,[cw32,cw27,cw1,cw7,cw4,cw5,cw2,cw6,cw8])
def s52 : SearchState := (0,0x3ffc0fc06186186186186186,[cw32,cw3,cw1,cw7,cw4,cw5,cw2,cw6,cw8])
def s53 : SearchState := (1,0xffffc0000fc08208208208208208,[cw33,cw1,cw7,cw3,cw5,cw2,cw6,cw8])
def s54 : SearchState := (0,0xffffc0000fc08208208208208208,[cw33,cw27,cw1,cw7,cw3,cw5,cw2,cw6,cw8])
def s55 : SearchState := (0,0xffffc0000fc08208208208208208,[cw33,cw4,cw1,cw7,cw3,cw5,cw2,cw6,cw8])
def s56 : SearchState := (1,0xfff000000000fc00c30c30c30c30c30,[cw34,cw1,cw7,cw3,cw4,cw2,cw6,cw8])
def s57 : SearchState := (0,0xfff000000000fc00c30c30c30c30c30,[cw34,cw27,cw1,cw7,cw3,cw4,cw2,cw6,cw8])
def s58 : SearchState := (0,0xfff000000000fc00c30c30c30c30c30,[cw34,cw5,cw1,cw7,cw3,cw4,cw2,cw6,cw8])
def s59 : SearchState := (1,0xf03f000fc0000fff2082082082082082,[cw35,cw1,cw7,cw3,cw4,cw5,cw6,cw8])
def s60 : SearchState := (0,0xf03f000fc0000fff2082082082082082,[cw35,cw27,cw1,cw7,cw3,cw4,cw5,cw6,cw8])
def s61 : SearchState := (0,0xf03f000fc0000fff2082082082082082,[cw35,cw2,cw1,cw7,cw3,cw4,cw5,cw6,cw8])
def s62 : SearchState := (1,0xfc003f000000fc05145145145145145,[cw36,cw1,cw7,cw3,cw4,cw5,cw2,cw8])
def s63 : SearchState := (0,0xfc003f000000fc05145145145145145,[cw36,cw27,cw1,cw7,cw3,cw4,cw5,cw2,cw8])
def s64 : SearchState := (0,0xfc003f000000fc05145145145145145,[cw36,cw6,cw1,cw7,cw3,cw4,cw5,cw2,cw8])
def s65 : SearchState := (1,0x3f03ffc08a28a28a28a28a28,[cw37,cw1,cw7,cw3,cw4,cw5,cw2,cw6])
def s66 : SearchState := (0,0x3f03ffc08a28a28a28a28a28,[cw37,cw27,cw1,cw7,cw3,cw4,cw5,cw2,cw6])
def s67 : SearchState := (0,0x3f03ffc08a28a28a28a28a28,[cw37,cw8,cw1,cw7,cw3,cw4,cw5,cw2,cw6])
def s68 : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw27,cw3,cw4,cw5,cw2,cw6,cw8])
def s69 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw27,cw3,cw4,cw5,cw2,cw6,cw8])
def s70 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw7,cw27,cw3,cw4,cw5,cw2,cw6,cw8])
def s71 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw27,cw7,cw4,cw5,cw2,cw6,cw8])
def s72 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw27,cw7,cw3,cw4,cw5,cw2,cw8])
def s73 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw27,cw7,cw3,cw4,cw5,cw2,cw8])
def s74 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw27,cw7,cw3,cw4,cw5,cw2,cw8])
def s75 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw27,cw1,cw3,cw4,cw2,cw6,cw8])
def s76 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw27,cw1,cw3,cw4,cw2,cw6,cw8])
def s77 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw27,cw1,cw3,cw4,cw2,cw6,cw8])
def s78 : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw27,cw1,cw3,cw4,cw5,cw2,cw6])
def s79 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw27,cw1,cw7,cw4,cw5,cw6,cw8])
def s80 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw27,cw1,cw7,cw4,cw5,cw6,cw8])
def s81 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw27,cw1,cw7,cw4,cw5,cw6,cw8])
def s82 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw27,cw1,cw7,cw4,cw5,cw2,cw8])
def s83 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw27,cw1,cw7,cw4,cw5,cw2,cw8])
def s84 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw27,cw1,cw7,cw4,cw5,cw2,cw8])
def s85 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw27,cw1,cw7,cw3,cw2,cw6,cw8])
def s86 : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw27,cw1,cw7,cw3,cw5,cw2,cw6])
def s87 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw27,cw1,cw7,cw3,cw5,cw2,cw6])
def s88 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw27,cw1,cw7,cw3,cw5,cw2,cw6])
def s89 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw27,cw1,cw7,cw3,cw4,cw2,cw6])
def s90 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw27,cw1,cw7,cw3,cw4,cw2,cw6])
def s91 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw27,cw1,cw7,cw3,cw4,cw2,cw6])
def s92 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw27,cw1,cw7,cw3,cw4,cw5,cw8])
def s93 : SearchState := (1,0x3f0000000000000000000,[cw29,cw1,cw8,cw3,cw4,cw5,cw2,cw6,cw7])
def s94 : SearchState := (1,0x3ffff0006186186186186186,[cw45,cw1,cw8,cw4,cw5,cw2,cw6,cw7])
def s95 : SearchState := (0,0x3ffff0006186186186186186,[cw45,cw29,cw1,cw8,cw4,cw5,cw2,cw6,cw7])
def s96 : SearchState := (0,0x3ffff0006186186186186186,[cw45,cw3,cw1,cw8,cw4,cw5,cw2,cw6,cw7])
def s97 : SearchState := (1,0xffffc003f0008208208208208208,[cw46,cw1,cw8,cw3,cw5,cw2,cw6,cw7])
def s98 : SearchState := (0,0xffffc003f0008208208208208208,[cw46,cw29,cw1,cw8,cw3,cw5,cw2,cw6,cw7])
def s99 : SearchState := (0,0xffffc003f0008208208208208208,[cw46,cw4,cw1,cw8,cw3,cw5,cw2,cw6,cw7])
def s100 : SearchState := (1,0xfff00000003f0000c30c30c30c30c30,[cw47,cw1,cw8,cw3,cw4,cw2,cw6,cw7])
def s101 : SearchState := (0,0xfff00000003f0000c30c30c30c30c30,[cw47,cw29,cw1,cw8,cw3,cw4,cw2,cw6,cw7])
def s102 : SearchState := (0,0xfff00000003f0000c30c30c30c30c30,[cw47,cw5,cw1,cw8,cw3,cw4,cw2,cw6,cw7])
def s103 : SearchState := (1,0xf03f000fc003f03f2082082082082082,[cw48,cw1,cw8,cw3,cw4,cw5,cw6,cw7])
def s104 : SearchState := (0,0xf03f000fc003f03f2082082082082082,[cw48,cw29,cw1,cw8,cw3,cw4,cw5,cw6,cw7])
def s105 : SearchState := (0,0xf03f000fc003f03f2082082082082082,[cw48,cw2,cw1,cw8,cw3,cw4,cw5,cw6,cw7])
def s106 : SearchState := (1,0xfc003f00003f0005145145145145145,[cw49,cw1,cw8,cw3,cw4,cw5,cw2,cw7])
def s107 : SearchState := (0,0xfc003f00003f0005145145145145145,[cw49,cw29,cw1,cw8,cw3,cw4,cw5,cw2,cw7])
def s108 : SearchState := (0,0xfc003f00003f0005145145145145145,[cw49,cw6,cw1,cw8,cw3,cw4,cw5,cw2,cw7])
def s109 : SearchState := (1,0xfc0000ffffc00410410410410410,[cw50,cw1,cw8,cw3,cw4,cw5,cw2,cw6])
def s110 : SearchState := (0,0xfc0000ffffc00410410410410410,[cw50,cw29,cw1,cw8,cw3,cw4,cw5,cw2,cw6])
def s111 : SearchState := (0,0xfc0000ffffc00410410410410410,[cw50,cw7,cw1,cw8,cw3,cw4,cw5,cw2,cw6])
def s112 : SearchState := (1,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw29,cw3,cw4,cw5,cw2,cw6,cw7])
def s113 : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw29,cw3,cw4,cw5,cw2,cw6,cw7])
def s114 : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw8,cw29,cw3,cw4,cw5,cw2,cw6,cw7])
def s115 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw29,cw8,cw4,cw5,cw2,cw6,cw7])
def s116 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw4,cw29,cw8,cw3,cw5,cw2,cw6,cw7])
def s117 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw29,cw8,cw3,cw4,cw5,cw2,cw7])
def s118 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw29,cw8,cw3,cw4,cw5,cw2,cw7])
def s119 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw29,cw8,cw3,cw4,cw5,cw2,cw7])
def s120 : SearchState := (0,0x3f0000000000000000000000,[cw53,cw3,cw29,cw1,cw4,cw5,cw2,cw6,cw7])
def s121 : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw29,cw1,cw3,cw5,cw2,cw6,cw7])
def s122 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw29,cw1,cw3,cw5,cw2,cw6,cw7])
def s123 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw29,cw1,cw3,cw5,cw2,cw6,cw7])
def s124 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw29,cw1,cw3,cw4,cw2,cw6,cw7])
def s125 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw29,cw1,cw3,cw4,cw2,cw6,cw7])
def s126 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw29,cw1,cw3,cw4,cw2,cw6,cw7])
def s127 : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw29,cw1,cw3,cw4,cw5,cw2,cw6])
def s128 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw29,cw1,cw8,cw4,cw5,cw6,cw7])
def s129 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw29,cw1,cw8,cw4,cw5,cw6,cw7])
def s130 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw29,cw1,cw8,cw4,cw5,cw6,cw7])
def s131 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw29,cw1,cw8,cw4,cw5,cw2,cw7])
def s132 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw29,cw1,cw8,cw4,cw5,cw2,cw7])
def s133 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw29,cw1,cw8,cw4,cw5,cw2,cw7])
def s134 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw29,cw1,cw8,cw3,cw2,cw6,cw7])
def s135 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw29,cw1,cw8,cw3,cw4,cw2,cw6])
def s136 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw29,cw1,cw8,cw3,cw4,cw2,cw6])
def s137 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw29,cw1,cw8,cw3,cw4,cw2,cw6])
def s138 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw29,cw1,cw8,cw3,cw4,cw5,cw7])
def s139 : SearchState := (3,0xf03f000ffffc003f6186186186186186,[cw18,cw1,cw4,cw5,cw6,cw7,cw8])
def s140 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw18,cw1,cw4,cw5,cw6,cw7,cw8])
def s141 : SearchState := (1,0xf03f000fffffffff71c71c71c71c71c7,[cw54,cw18,cw1,cw4,cw5,cw6,cw7,cw8])
def s142 : SearchState := (1,0xfc00000000000000000000000,[cw55,cw18,cw4,cw1,cw5,cw6,cw7,cw8])
def s143 : SearchState := (1,0xf03ffffffffc003fe38e38e38e38e38e,[cw56,cw18,cw4,cw1,cw5,cw6,cw7,cw8])
def s144 : SearchState := (1,0x3f0000000000000000000000000000,[cw57,cw18,cw5,cw1,cw4,cw6,cw7,cw8])
def s145 : SearchState := (1,0xffff000ffffc003f6db6db6db6db6db6,[cw58,cw18,cw5,cw1,cw4,cw6,cw7,cw8])
def s146 : SearchState := (1,0x4104104104104104,[cw20,cw18,cw6,cw1,cw4,cw5,cw7,cw8])
def s147 : SearchState := (2,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw18,cw1,cw4,cw5,cw7,cw8])
def s148 : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw18,cw6,cw1,cw4,cw5,cw7,cw8])
def s149 : SearchState := (1,0xfc00000000000000000000,[cw60,cw18,cw7,cw1,cw4,cw5,cw6,cw8])
def s150 : SearchState := (1,0xf03ffc0ffffc0fff6596596596596596,[cw61,cw18,cw7,cw1,cw4,cw5,cw6,cw8])
def s151 : SearchState := (1,0x3f0000000000000000000000,[cw53,cw18,cw8,cw1,cw4,cw5,cw6,cw7])
def s152 : SearchState := (1,0xf03f000ffffff03febaebaebaebaebae,[cw62,cw18,cw8,cw1,cw4,cw5,cw6,cw7])
def s153 : SearchState := (1,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw18,cw4,cw6,cw7,cw8])
def s154 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw18,cw4,cw5,cw7,cw8])
def s155 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw18,cw4,cw5,cw7,cw8])
def s156 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw1,cw4,cw5,cw6,cw7,cw8])
def s157 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw18,cw1,cw2,cw4,cw5,cw6,cw7,cw8])
def s158 : SearchState := (1,0xf03f000fffffffff71c71c71c71c71c7,[cw54,cw1,cw2,cw4,cw5,cw6,cw7,cw8])
def s159 : SearchState := (0,0xf03f000fffffffff71c71c71c71c71c7,[cw54,cw18,cw1,cw2,cw4,cw5,cw6,cw7,cw8])
def s160 : SearchState := (0,0xfc00000000000000000000000,[cw55,cw18,cw4,cw2,cw1,cw5,cw6,cw7,cw8])
def s161 : SearchState := (0,0xf03ffffffffc003fe38e38e38e38e38e,[cw56,cw18,cw4,cw2,cw1,cw5,cw6,cw7,cw8])
def s162 : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw18,cw5,cw2,cw1,cw4,cw6,cw7,cw8])
def s163 : SearchState := (0,0xffff000ffffc003f6db6db6db6db6db6,[cw58,cw18,cw5,cw2,cw1,cw4,cw6,cw7,cw8])
def s164 : SearchState := (0,0x4104104104104104,[cw20,cw18,cw6,cw2,cw1,cw4,cw5,cw7,cw8])
def s165 : SearchState := (2,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw2,cw1,cw4,cw5,cw7,cw8])
def s166 : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw18,cw2,cw1,cw4,cw5,cw7,cw8])
def s167 : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw6,cw2,cw1,cw4,cw5,cw7,cw8])
def s168 : SearchState := (0,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw18,cw6,cw2,cw1,cw4,cw5,cw7,cw8])
def s169 : SearchState := (0,0xfc00000000000000000000,[cw60,cw18,cw7,cw2,cw1,cw4,cw5,cw6,cw8])
def s170 : SearchState := (0,0xf03ffc0ffffc0fff6596596596596596,[cw61,cw18,cw7,cw2,cw1,cw4,cw5,cw6,cw8])
def s171 : SearchState := (0,0x3f0000000000000000000000,[cw53,cw18,cw8,cw2,cw1,cw4,cw5,cw6,cw7])
def s172 : SearchState := (0,0xf03f000ffffff03febaebaebaebaebae,[cw62,cw18,cw8,cw2,cw1,cw4,cw5,cw6,cw7])
def s173 : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw18,cw1,cw5,cw6,cw7,cw8])
def s174 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw2,cw4,cw18,cw1,cw5,cw6,cw7,cw8])
def s175 : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw18,cw1,cw4,cw6,cw7,cw8])
def s176 : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw2,cw5,cw18,cw1,cw4,cw6,cw7,cw8])
def s177 : SearchState := (2,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw18,cw1,cw4,cw5,cw7,cw8])
def s178 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw18,cw1,cw4,cw5,cw7,cw8])
def s179 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw6,cw18,cw1,cw4,cw5,cw7,cw8])
def s180 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw18,cw1,cw4,cw5,cw7,cw8])
def s181 : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw7,cw18,cw1,cw4,cw5,cw6,cw8])
def s182 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw18,cw1,cw4,cw5,cw6,cw8])
def s183 : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw18,cw2,cw4,cw6,cw7,cw8])
def s184 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw18,cw2,cw4,cw5,cw7,cw8])
def s185 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw18,cw2,cw4,cw5,cw7,cw8])
def s186 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw18,cw2,cw4,cw5,cw7,cw8])
def s187 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw18,cw2,cw4,cw5,cw7,cw8])
def s188 : SearchState := (3,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw1,cw4,cw5,cw2,cw7,cw8])
def s189 : SearchState := (1,0x1041041041041041,[cw66,cw41,cw1,cw4,cw5,cw2,cw7,cw8])
def s190 : SearchState := (2,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw1,cw4,cw5,cw2,cw7,cw8])
def s191 : SearchState := (1,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw41,cw1,cw4,cw5,cw2,cw7,cw8])
def s192 : SearchState := (1,0x3f0000000000000000000000000,[cw22,cw41,cw4,cw1,cw5,cw2,cw7,cw8])
def s193 : SearchState := (1,0xfc0fffffffc0000f3cf3cf3cf3cf3cf,[cw67,cw41,cw4,cw1,cw5,cw2,cw7,cw8])
def s194 : SearchState := (1,0xfc00000000000000000000000000000,[cw24,cw41,cw5,cw1,cw4,cw2,cw7,cw8])
def s195 : SearchState := (1,0xfff03f03ffc00007df7df7df7df7df7,[cw68,cw41,cw5,cw1,cw4,cw2,cw7,cw8])
def s196 : SearchState := (1,0x2082082082082082,[cw69,cw41,cw2,cw1,cw4,cw5,cw7,cw8])
def s197 : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw41,cw2,cw1,cw4,cw5,cw7,cw8])
def s198 : SearchState := (1,0xfc00000000000000000000,[cw60,cw41,cw7,cw1,cw4,cw5,cw2,cw8])
def s199 : SearchState := (1,0xfc0fff03ffc0fc075d75d75d75d75d7,[cw70,cw41,cw7,cw1,cw4,cw5,cw2,cw8])
def s200 : SearchState := (1,0x3f0000000000000000000000,[cw53,cw41,cw8,cw1,cw4,cw5,cw2,cw7])
def s201 : SearchState := (1,0xfc003f03ffff000fbefbefbefbefbef,[cw71,cw41,cw8,cw1,cw4,cw5,cw2,cw7])
def s202 : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw41,cw5,cw2,cw7,cw8])
def s203 : SearchState := (1,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw41,cw4,cw2,cw7,cw8])
def s204 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw41,cw4,cw5,cw7,cw8])
def s205 : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw41,cw4,cw5,cw7,cw8])
def s206 : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw41,cw4,cw5,cw2,cw8])
def s207 : SearchState := (1,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw41,cw4,cw5,cw2,cw7])
def s208 : SearchState := (2,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw41,cw1,cw2,cw7,cw8])
def s209 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw5,cw41,cw1,cw2,cw7,cw8])
def s210 : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw41,cw1,cw5,cw7,cw8])
def s211 : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw41,cw1,cw4,cw7,cw8])
def s212 : SearchState := (3,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw41,cw1,cw4,cw2,cw8])
def s213 : SearchState := (1,0xfc0000000fc00000000000000000000,[cw72,cw39,cw41,cw1,cw4,cw2,cw8])
def s214 : SearchState := (1,0xffffff03ffc0fc07df7df7df7df7df7,[cw73,cw39,cw41,cw1,cw4,cw2,cw8])
def s215 : SearchState := (1,0xfc00000000000000000,[cw27,cw39,cw1,cw41,cw4,cw2,cw8])
def s216 : SearchState := (1,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw39,cw1,cw41,cw4,cw2,cw8])
def s217 : SearchState := (1,0xfc00000000000000000000000000,[cw75,cw39,cw4,cw41,cw1,cw2,cw8])
def s218 : SearchState := (1,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw39,cw4,cw41,cw1,cw2,cw8])
def s219 : SearchState := (1,0x3f0000000000000000000000000000,[cw57,cw39,cw2,cw41,cw1,cw4,cw8])
def s220 : SearchState := (1,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw39,cw2,cw41,cw1,cw4,cw8])
def s221 : SearchState := (1,0x820820820820820,[cw78,cw39,cw8,cw41,cw1,cw4,cw2])
def s222 : SearchState := (2,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw41,cw1,cw4,cw2])
def s223 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw8,cw41,cw1,cw4,cw2])
def s224 : SearchState := (2,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw1,cw39,cw4,cw2,cw8])
def s225 : SearchState := (1,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw41,cw1,cw39,cw4,cw2,cw8])
def s226 : SearchState := (2,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw2,cw39,cw1,cw4,cw8])
def s227 : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw41,cw2,cw39,cw1,cw4,cw8])
def s228 : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw39,cw41,cw2,cw8])
def s229 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw39,cw41,cw4,cw8])
def s230 : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw39,cw41,cw4,cw8])
def s231 : SearchState := (1,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw39,cw41,cw4,cw2])
def s232 : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw39,cw41,cw1,cw8])
def s233 : SearchState := (1,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw39,cw41,cw1,cw4])
def s234 : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw41,cw1,cw4,cw2,cw8])
def s235 : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw41,cw1,cw4,cw2,cw8])
def s236 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw41,cw1,cw4,cw2,cw8])
def s237 : SearchState := (3,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw41,cw1,cw4,cw2,cw7])
def s238 : SearchState := (1,0xfc000003f0000000000000000000000,[cw81,cw44,cw41,cw1,cw4,cw2,cw7])
def s239 : SearchState := (1,0xfff03f03ffff000ffffffffffffffff,[cw82,cw44,cw41,cw1,cw4,cw2,cw7])
def s240 : SearchState := (1,0x3f0000000000000000000,[cw29,cw44,cw1,cw41,cw4,cw2,cw7])
def s241 : SearchState := (1,0xffff00003f03ffff9e79e79e79e79e79,[cw83,cw44,cw1,cw41,cw4,cw2,cw7])
def s242 : SearchState := (1,0x8208208208208208,[cw84,cw44,cw4,cw41,cw1,cw2,cw7])
def s243 : SearchState := (2,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw4,cw41,cw1,cw2,cw7])
def s244 : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw44,cw4,cw41,cw1,cw2,cw7])
def s245 : SearchState := (1,0x3f0000000000000000000000000000,[cw57,cw44,cw2,cw41,cw1,cw4,cw7])
def s246 : SearchState := (1,0xffff000fff03f03faebaebaebaebaeba,[cw86,cw44,cw2,cw41,cw1,cw4,cw7])
def s247 : SearchState := (1,0x410410410410410,[cw87,cw44,cw7,cw41,cw1,cw4,cw2])
def s248 : SearchState := (2,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw7,cw41,cw1,cw4,cw2])
def s249 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw44,cw7,cw41,cw1,cw4,cw2])
def s250 : SearchState := (2,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw1,cw44,cw4,cw2,cw7])
def s251 : SearchState := (1,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw41,cw1,cw44,cw4,cw2,cw7])
def s252 : SearchState := (2,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw2,cw44,cw1,cw4,cw7])
def s253 : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw41,cw2,cw44,cw1,cw4,cw7])
def s254 : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw44,cw41,cw2,cw7])
def s255 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw44,cw41,cw4,cw7])
def s256 : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw44,cw41,cw4,cw7])
def s257 : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw44,cw41,cw4,cw2])
def s258 : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw44,cw41,cw1,cw7])
def s259 : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw44,cw41,cw1,cw4])
def s260 : SearchState := (2,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw41,cw1,cw4,cw2,cw7])
def s261 : SearchState := (2,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw41,cw1,cw4,cw2,cw7])
def s262 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw8,cw41,cw1,cw4,cw2,cw7])
def s263 : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw41,cw1,cw4,cw5,cw8])
def s264 : SearchState := (1,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw41,cw1,cw4,cw5,cw7])
def s265 : SearchState := (2,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw1,cw4,cw5,cw2,cw7,cw8])
def s266 : SearchState := (0,0x1041041041041041,[cw66,cw41,cw1,cw3,cw4,cw5,cw2,cw7,cw8])
def s267 : SearchState := (1,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw1,cw3,cw4,cw5,cw2,cw7,cw8])
def s268 : SearchState := (0,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw41,cw1,cw3,cw4,cw5,cw2,cw7,cw8])
def s269 : SearchState := (0,0x3f0000000000000000000000000,[cw22,cw41,cw4,cw3,cw1,cw5,cw2,cw7,cw8])
def s270 : SearchState := (0,0xfc0fffffffc0000f3cf3cf3cf3cf3cf,[cw67,cw41,cw4,cw3,cw1,cw5,cw2,cw7,cw8])
def s271 : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw41,cw5,cw3,cw1,cw4,cw2,cw7,cw8])
def s272 : SearchState := (0,0xfff03f03ffc00007df7df7df7df7df7,[cw68,cw41,cw5,cw3,cw1,cw4,cw2,cw7,cw8])
def s273 : SearchState := (0,0x2082082082082082,[cw69,cw41,cw2,cw3,cw1,cw4,cw5,cw7,cw8])
def s274 : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw2,cw3,cw1,cw4,cw5,cw7,cw8])
def s275 : SearchState := (0,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw41,cw2,cw3,cw1,cw4,cw5,cw7,cw8])
def s276 : SearchState := (0,0xfc00000000000000000000,[cw60,cw41,cw7,cw3,cw1,cw4,cw5,cw2,cw8])
def s277 : SearchState := (0,0xfc0fff03ffc0fc075d75d75d75d75d7,[cw70,cw41,cw7,cw3,cw1,cw4,cw5,cw2,cw8])
def s278 : SearchState := (0,0x3f0000000000000000000000,[cw53,cw41,cw8,cw3,cw1,cw4,cw5,cw2,cw7])
def s279 : SearchState := (0,0xfc003f03ffff000fbefbefbefbefbef,[cw71,cw41,cw8,cw3,cw1,cw4,cw5,cw2,cw7])
def s280 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw41,cw4,cw5,cw2,cw7,cw8])
def s281 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw3,cw1,cw41,cw4,cw5,cw2,cw7,cw8])
def s282 : SearchState := (1,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw5,cw41,cw1,cw4,cw2,cw7,cw8])
def s283 : SearchState := (0,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw3,cw5,cw41,cw1,cw4,cw2,cw7,cw8])
def s284 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw41,cw1,cw4,cw5,cw7,cw8])
def s285 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw41,cw1,cw4,cw5,cw7,cw8])
def s286 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw41,cw1,cw4,cw5,cw7,cw8])
def s287 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw41,cw1,cw4,cw5,cw7,cw8])
def s288 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw41,cw3,cw5,cw2,cw7,cw8])
def s289 : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw41,cw3,cw4,cw2,cw7,cw8])
def s290 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw41,cw3,cw4,cw5,cw7,cw8])
def s291 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw41,cw3,cw4,cw5,cw7,cw8])
def s292 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw41,cw3,cw4,cw5,cw2,cw8])
def s293 : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw41,cw3,cw4,cw5,cw2,cw7])
def s294 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw41,cw3,cw1,cw2,cw7,cw8])
def s295 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw5,cw41,cw3,cw1,cw2,cw7,cw8])
def s296 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw41,cw3,cw1,cw5,cw7,cw8])
def s297 : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw41,cw3,cw1,cw4,cw7,cw8])
def s298 : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw41,cw3,cw1,cw4,cw2,cw8])
def s299 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw41,cw3,cw1,cw4,cw2,cw8])
def s300 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw41,cw3,cw1,cw4,cw2,cw8])
def s301 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw41,cw3,cw1,cw4,cw2,cw8])
def s302 : SearchState := (2,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw41,cw3,cw1,cw4,cw2,cw7])
def s303 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw41,cw3,cw1,cw4,cw2,cw7])
def s304 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw41,cw3,cw1,cw4,cw2,cw7])
def s305 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw8,cw41,cw3,cw1,cw4,cw2,cw7])
def s306 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw41,cw3,cw1,cw4,cw5,cw8])
def s307 : SearchState := (0,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw41,cw3,cw1,cw4,cw5,cw7])
def s308 : SearchState := (2,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw1,cw4,cw5,cw2,cw7,cw8])
def s309 : SearchState := (0,0x1041041041041041,[cw66,cw41,cw1,cw6,cw4,cw5,cw2,cw7,cw8])
def s310 : SearchState := (1,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw1,cw6,cw4,cw5,cw2,cw7,cw8])
def s311 : SearchState := (0,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw41,cw1,cw6,cw4,cw5,cw2,cw7,cw8])
def s312 : SearchState := (0,0x3f0000000000000000000000000,[cw22,cw41,cw4,cw6,cw1,cw5,cw2,cw7,cw8])
def s313 : SearchState := (0,0xfc0fffffffc0000f3cf3cf3cf3cf3cf,[cw67,cw41,cw4,cw6,cw1,cw5,cw2,cw7,cw8])
def s314 : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw41,cw5,cw6,cw1,cw4,cw2,cw7,cw8])
def s315 : SearchState := (0,0xfff03f03ffc00007df7df7df7df7df7,[cw68,cw41,cw5,cw6,cw1,cw4,cw2,cw7,cw8])
def s316 : SearchState := (0,0x2082082082082082,[cw69,cw41,cw2,cw6,cw1,cw4,cw5,cw7,cw8])
def s317 : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw2,cw6,cw1,cw4,cw5,cw7,cw8])
def s318 : SearchState := (0,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw41,cw2,cw6,cw1,cw4,cw5,cw7,cw8])
def s319 : SearchState := (0,0xfc00000000000000000000,[cw60,cw41,cw7,cw6,cw1,cw4,cw5,cw2,cw8])
def s320 : SearchState := (0,0xfc0fff03ffc0fc075d75d75d75d75d7,[cw70,cw41,cw7,cw6,cw1,cw4,cw5,cw2,cw8])
def s321 : SearchState := (0,0x3f0000000000000000000000,[cw53,cw41,cw8,cw6,cw1,cw4,cw5,cw2,cw7])
def s322 : SearchState := (0,0xfc003f03ffff000fbefbefbefbefbef,[cw71,cw41,cw8,cw6,cw1,cw4,cw5,cw2,cw7])
def s323 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw41,cw4,cw5,cw2,cw7,cw8])
def s324 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw41,cw4,cw5,cw2,cw7,cw8])
def s325 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw41,cw4,cw5,cw2,cw7,cw8])
def s326 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw1,cw41,cw4,cw5,cw2,cw7,cw8])
def s327 : SearchState := (1,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw4,cw41,cw1,cw5,cw2,cw7,cw8])
def s328 : SearchState := (0,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw6,cw4,cw41,cw1,cw5,cw2,cw7,cw8])
def s329 : SearchState := (1,0xfff03f0000000005d75d75d75d75d75,[cw90,cw5,cw41,cw1,cw4,cw2,cw7,cw8])
def s330 : SearchState := (0,0xfff03f0000000005d75d75d75d75d75,[cw90,cw6,cw5,cw41,cw1,cw4,cw2,cw7,cw8])
def s331 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw41,cw1,cw4,cw5,cw7,cw8])
def s332 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw6,cw2,cw41,cw1,cw4,cw5,cw7,cw8])
def s333 : SearchState := (1,0xfc0fff000fc0fc05555555555555555,[cw91,cw7,cw41,cw1,cw4,cw5,cw2,cw8])
def s334 : SearchState := (0,0xfc0fff000fc0fc05555555555555555,[cw91,cw6,cw7,cw41,cw1,cw4,cw5,cw2,cw8])
def s335 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw41,cw6,cw5,cw2,cw7,cw8])
def s336 : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw41,cw6,cw4,cw2,cw7,cw8])
def s337 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw41,cw6,cw4,cw5,cw7,cw8])
def s338 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw41,cw6,cw4,cw5,cw7,cw8])
def s339 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw41,cw6,cw4,cw5,cw2,cw8])
def s340 : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw41,cw6,cw4,cw5,cw2,cw7])
def s341 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw41,cw6,cw1,cw2,cw7,cw8])
def s342 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw5,cw41,cw6,cw1,cw2,cw7,cw8])
def s343 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw41,cw6,cw1,cw5,cw7,cw8])
def s344 : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw41,cw6,cw1,cw4,cw7,cw8])
def s345 : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw41,cw6,cw1,cw4,cw2,cw8])
def s346 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw41,cw6,cw1,cw4,cw2,cw8])
def s347 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw41,cw6,cw1,cw4,cw2,cw8])
def s348 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw41,cw6,cw1,cw4,cw2,cw8])
def s349 : SearchState := (2,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw41,cw6,cw1,cw4,cw2,cw7])
def s350 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw41,cw6,cw1,cw4,cw2,cw7])
def s351 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw41,cw6,cw1,cw4,cw2,cw7])
def s352 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw8,cw41,cw6,cw1,cw4,cw2,cw7])
def s353 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw41,cw6,cw1,cw4,cw5,cw8])
def s354 : SearchState := (0,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw41,cw6,cw1,cw4,cw5,cw7])
def s355 : SearchState := (1,0xfc00000000000000000000,[cw60,cw3,cw7,cw1,cw4,cw5,cw2,cw6,cw8])
def s356 : SearchState := (1,0xf000000000ffffff1041041041041041,[cw92,cw3,cw7,cw4,cw5,cw2,cw6,cw8])
def s357 : SearchState := (0,0xf000000000ffffff1041041041041041,[cw92,cw60,cw3,cw7,cw4,cw5,cw2,cw6,cw8])
def s358 : SearchState := (0,0xf000000000ffffff1041041041041041,[cw92,cw1,cw3,cw7,cw4,cw5,cw2,cw6,cw8])
def s359 : SearchState := (1,0xffffc0fc00008208208208208208,[cw93,cw3,cw7,cw1,cw5,cw2,cw6,cw8])
def s360 : SearchState := (0,0xffffc0fc00008208208208208208,[cw93,cw60,cw3,cw7,cw1,cw5,cw2,cw6,cw8])
def s361 : SearchState := (0,0xffffc0fc00008208208208208208,[cw93,cw4,cw3,cw7,cw1,cw5,cw2,cw6,cw8])
def s362 : SearchState := (1,0xfff000000fc00000c30c30c30c30c30,[cw94,cw3,cw7,cw1,cw4,cw2,cw6,cw8])
def s363 : SearchState := (0,0xfff000000fc00000c30c30c30c30c30,[cw94,cw60,cw3,cw7,cw1,cw4,cw2,cw6,cw8])
def s364 : SearchState := (0,0xfff000000fc00000c30c30c30c30c30,[cw94,cw5,cw3,cw7,cw1,cw4,cw2,cw6,cw8])
def s365 : SearchState := (1,0xf03f000fc0fc003f2082082082082082,[cw95,cw3,cw7,cw1,cw4,cw5,cw6,cw8])
def s366 : SearchState := (0,0xf03f000fc0fc003f2082082082082082,[cw95,cw60,cw3,cw7,cw1,cw4,cw5,cw6,cw8])
def s367 : SearchState := (0,0xf03f000fc0fc003f2082082082082082,[cw95,cw2,cw3,cw7,cw1,cw4,cw5,cw6,cw8])
def s368 : SearchState := (1,0xfc003f000fc00005145145145145145,[cw96,cw3,cw7,cw1,cw4,cw5,cw2,cw8])
def s369 : SearchState := (0,0xfc003f000fc00005145145145145145,[cw96,cw60,cw3,cw7,cw1,cw4,cw5,cw2,cw8])
def s370 : SearchState := (0,0xfc003f000fc00005145145145145145,[cw96,cw6,cw3,cw7,cw1,cw4,cw5,cw2,cw8])
def s371 : SearchState := (1,0x3ffff0008a28a28a28a28a28,[cw97,cw3,cw7,cw1,cw4,cw5,cw2,cw6])
def s372 : SearchState := (0,0x3ffff0008a28a28a28a28a28,[cw97,cw60,cw3,cw7,cw1,cw4,cw5,cw2,cw6])
def s373 : SearchState := (0,0x3ffff0008a28a28a28a28a28,[cw97,cw8,cw3,cw7,cw1,cw4,cw5,cw2,cw6])
def s374 : SearchState := (1,0xfc003ffc0fc06596596596596596,[cw98,cw60,cw1,cw4,cw5,cw2,cw6,cw8])
def s375 : SearchState := (0,0xfc003ffc0fc06596596596596596,[cw98,cw3,cw60,cw1,cw4,cw5,cw2,cw6,cw8])
def s376 : SearchState := (0,0xfc003ffc0fc06596596596596596,[cw98,cw7,cw60,cw1,cw4,cw5,cw2,cw6,cw8])
def s377 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw60,cw7,cw4,cw5,cw2,cw6,cw8])
def s378 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw60,cw7,cw1,cw4,cw5,cw6,cw8])
def s379 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw60,cw7,cw1,cw4,cw5,cw6,cw8])
def s380 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw60,cw7,cw1,cw4,cw5,cw6,cw8])
def s381 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw60,cw7,cw1,cw4,cw5,cw2,cw8])
def s382 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw60,cw7,cw1,cw4,cw5,cw2,cw8])
def s383 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw60,cw7,cw1,cw4,cw5,cw2,cw8])
def s384 : SearchState := (0,0x3f0000000000000000000000,[cw53,cw8,cw60,cw7,cw1,cw4,cw5,cw2,cw6])
def s385 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw60,cw3,cw1,cw4,cw2,cw6,cw8])
def s386 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw60,cw3,cw1,cw4,cw2,cw6,cw8])
def s387 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw60,cw3,cw1,cw4,cw2,cw6,cw8])
def s388 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw60,cw3,cw1,cw4,cw5,cw6,cw8])
def s389 : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw60,cw3,cw1,cw4,cw5,cw2,cw6])
def s390 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw60,cw3,cw7,cw4,cw5,cw2,cw8])
def s391 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw60,cw3,cw7,cw4,cw5,cw2,cw8])
def s392 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw60,cw3,cw7,cw4,cw5,cw2,cw8])
def s393 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw60,cw3,cw7,cw1,cw2,cw6,cw8])
def s394 : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw60,cw3,cw7,cw1,cw5,cw2,cw6])
def s395 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw60,cw3,cw7,cw1,cw5,cw2,cw6])
def s396 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw60,cw3,cw7,cw1,cw5,cw2,cw6])
def s397 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw60,cw3,cw7,cw1,cw4,cw2,cw6])
def s398 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw60,cw3,cw7,cw1,cw4,cw2,cw6])
def s399 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw60,cw3,cw7,cw1,cw4,cw2,cw6])
def s400 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw60,cw3,cw7,cw1,cw4,cw5,cw8])
def s401 : SearchState := (1,0x3f0000000000000000000000,[cw53,cw3,cw8,cw1,cw4,cw5,cw2,cw6,cw7])
def s402 : SearchState := (1,0xf00000003f03ffff1041041041041041,[cw99,cw3,cw8,cw4,cw5,cw2,cw6,cw7])
def s403 : SearchState := (0,0xf00000003f03ffff1041041041041041,[cw99,cw53,cw3,cw8,cw4,cw5,cw2,cw6,cw7])
def s404 : SearchState := (0,0xf00000003f03ffff1041041041041041,[cw99,cw1,cw3,cw8,cw4,cw5,cw2,cw6,cw7])
def s405 : SearchState := (1,0xffffff0000008208208208208208,[cw100,cw3,cw8,cw1,cw5,cw2,cw6,cw7])
def s406 : SearchState := (0,0xffffff0000008208208208208208,[cw100,cw53,cw3,cw8,cw1,cw5,cw2,cw6,cw7])
def s407 : SearchState := (0,0xffffff0000008208208208208208,[cw100,cw4,cw3,cw8,cw1,cw5,cw2,cw6,cw7])
def s408 : SearchState := (1,0xfff00003f0000000c30c30c30c30c30,[cw101,cw3,cw8,cw1,cw4,cw2,cw6,cw7])
def s409 : SearchState := (0,0xfff00003f0000000c30c30c30c30c30,[cw101,cw53,cw3,cw8,cw1,cw4,cw2,cw6,cw7])
def s410 : SearchState := (0,0xfff00003f0000000c30c30c30c30c30,[cw101,cw5,cw3,cw8,cw1,cw4,cw2,cw6,cw7])
def s411 : SearchState := (1,0xf03f000fff00003f2082082082082082,[cw102,cw3,cw8,cw1,cw4,cw5,cw6,cw7])
def s412 : SearchState := (0,0xf03f000fff00003f2082082082082082,[cw102,cw53,cw3,cw8,cw1,cw4,cw5,cw6,cw7])
def s413 : SearchState := (0,0xf03f000fff00003f2082082082082082,[cw102,cw2,cw3,cw8,cw1,cw4,cw5,cw6,cw7])
def s414 : SearchState := (1,0xfc003f03f0000005145145145145145,[cw103,cw3,cw8,cw1,cw4,cw5,cw2,cw7])
def s415 : SearchState := (0,0xfc003f03f0000005145145145145145,[cw103,cw53,cw3,cw8,cw1,cw4,cw5,cw2,cw7])
def s416 : SearchState := (0,0xfc003f03f0000005145145145145145,[cw103,cw6,cw3,cw8,cw1,cw4,cw5,cw2,cw7])
def s417 : SearchState := (1,0xfc003ffc0fc00410410410410410,[cw104,cw3,cw8,cw1,cw4,cw5,cw2,cw6])
def s418 : SearchState := (0,0xfc003ffc0fc00410410410410410,[cw104,cw53,cw3,cw8,cw1,cw4,cw5,cw2,cw6])
def s419 : SearchState := (0,0xfc003ffc0fc00410410410410410,[cw104,cw7,cw3,cw8,cw1,cw4,cw5,cw2,cw6])
def s420 : SearchState := (1,0x3ffff000ebaebaebaebaebae,[cw105,cw53,cw1,cw4,cw5,cw2,cw6,cw7])
def s421 : SearchState := (0,0x3ffff000ebaebaebaebaebae,[cw105,cw3,cw53,cw1,cw4,cw5,cw2,cw6,cw7])
def s422 : SearchState := (0,0x3ffff000ebaebaebaebaebae,[cw105,cw8,cw53,cw1,cw4,cw5,cw2,cw6,cw7])
def s423 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw53,cw8,cw4,cw5,cw2,cw6,cw7])
def s424 : SearchState := (0,0xfffffffc0000e38e38e38e38e38e,[cw106,cw4,cw53,cw8,cw1,cw5,cw2,cw6,cw7])
def s425 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw53,cw8,cw1,cw4,cw5,cw6,cw7])
def s426 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw53,cw8,cw1,cw4,cw5,cw6,cw7])
def s427 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw53,cw8,cw1,cw4,cw5,cw6,cw7])
def s428 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw53,cw8,cw1,cw4,cw5,cw2,cw7])
def s429 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw53,cw8,cw1,cw4,cw5,cw2,cw7])
def s430 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw53,cw8,cw1,cw4,cw5,cw2,cw7])
def s431 : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw53,cw3,cw1,cw5,cw2,cw6,cw7])
def s432 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw53,cw3,cw1,cw5,cw2,cw6,cw7])
def s433 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw53,cw3,cw1,cw5,cw2,cw6,cw7])
def s434 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw53,cw3,cw1,cw4,cw2,cw6,cw7])
def s435 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw53,cw3,cw1,cw4,cw2,cw6,cw7])
def s436 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw53,cw3,cw1,cw4,cw2,cw6,cw7])
def s437 : SearchState := (0,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw53,cw3,cw1,cw4,cw5,cw6,cw7])
def s438 : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw53,cw3,cw1,cw4,cw5,cw2,cw6])
def s439 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw53,cw3,cw8,cw4,cw5,cw2,cw7])
def s440 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw53,cw3,cw8,cw4,cw5,cw2,cw7])
def s441 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw53,cw3,cw8,cw4,cw5,cw2,cw7])
def s442 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw53,cw3,cw8,cw1,cw2,cw6,cw7])
def s443 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw53,cw3,cw8,cw1,cw4,cw2,cw6])
def s444 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw53,cw3,cw8,cw1,cw4,cw2,cw6])
def s445 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw53,cw3,cw8,cw1,cw4,cw2,cw6])
def s446 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw53,cw3,cw8,cw1,cw4,cw5,cw7])
def s447 : SearchState := (2,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw1,cw3,cw2,cw6,cw7,cw8])
def s448 : SearchState := (0,0xffffffffc003ffff9e79e79e79e79e79,[cw107,cw42,cw1,cw4,cw3,cw2,cw6,cw7,cw8])
def s449 : SearchState := (0,0xffffffffffc0000efbefbefbefbefbe,[cw108,cw42,cw3,cw4,cw1,cw2,cw6,cw7,cw8])
def s450 : SearchState := (0,0x3f000fc00000000000000000000000,[cw109,cw42,cw2,cw4,cw1,cw3,cw6,cw7,cw8])
def s451 : SearchState := (0,0xffffffffc000003faebaebaebaebaeba,[cw110,cw42,cw2,cw4,cw1,cw3,cw6,cw7,cw8])
def s452 : SearchState := (1,0xfc003f0000000000000000000000000,[cw111,cw42,cw4,cw1,cw3,cw2,cw7,cw8])
def s453 : SearchState := (0,0xfc003f0000000000000000000000000,[cw111,cw42,cw6,cw4,cw1,cw3,cw2,cw7,cw8])
def s454 : SearchState := (0,0xfffffffc0000000df7df7df7df7df7d,[cw112,cw42,cw6,cw4,cw1,cw3,cw2,cw7,cw8])
def s455 : SearchState := (0,0xfc00000000000410410410410410,[cw113,cw42,cw7,cw4,cw1,cw3,cw2,cw6,cw8])
def s456 : SearchState := (1,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw7,cw4,cw1,cw3,cw2,cw6,cw8])
def s457 : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw42,cw7,cw4,cw1,cw3,cw2,cw6,cw8])
def s458 : SearchState := (0,0x8a28a28a28a28a28,[cw114,cw42,cw8,cw4,cw1,cw3,cw2,cw6,cw7])
def s459 : SearchState := (2,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw4,cw1,cw3,cw2,cw6,cw7])
def s460 : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw42,cw4,cw1,cw3,cw2,cw6,cw7])
def s461 : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw8,cw4,cw1,cw3,cw2,cw6,cw7])
def s462 : SearchState := (0,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw42,cw8,cw4,cw1,cw3,cw2,cw6,cw7])
def s463 : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw42,cw3,cw2,cw6,cw7,cw8])
def s464 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw4,cw1,cw42,cw3,cw2,cw6,cw7,cw8])
def s465 : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw2,cw42,cw1,cw3,cw6,cw7,cw8])
def s466 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw42,cw1,cw3,cw6,cw7,cw8])
def s467 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw42,cw4,cw2,cw6,cw7,cw8])
def s468 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw42,cw4,cw2,cw6,cw7,cw8])
def s469 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw42,cw4,cw3,cw6,cw7,cw8])
def s470 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw42,cw4,cw3,cw6,cw7,cw8])
def s471 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw42,cw4,cw3,cw2,cw7,cw8])
def s472 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw42,cw4,cw3,cw2,cw7,cw8])
def s473 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw42,cw4,cw3,cw2,cw7,cw8])
def s474 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw42,cw4,cw3,cw2,cw7,cw8])
def s475 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw42,cw4,cw3,cw2,cw6,cw8])
def s476 : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw42,cw4,cw3,cw2,cw6,cw7])
def s477 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw42,cw4,cw1,cw6,cw7,cw8])
def s478 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw42,cw4,cw1,cw6,cw7,cw8])
def s479 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw42,cw4,cw1,cw6,cw7,cw8])
def s480 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw42,cw4,cw1,cw6,cw7,cw8])
def s481 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw42,cw4,cw1,cw3,cw7,cw8])
def s482 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw42,cw4,cw1,cw3,cw7,cw8])
def s483 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw42,cw4,cw1,cw3,cw6,cw8])
def s484 : SearchState := (0,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw42,cw4,cw1,cw3,cw6,cw7])
def s485 : SearchState := (1,0xfc00000000000000000000000,[cw55,cw4,cw2,cw1,cw3,cw5,cw6,cw7,cw8])
def s486 : SearchState := (1,0xf000000fc003ffff1041041041041041,[cw115,cw4,cw2,cw3,cw5,cw6,cw7,cw8])
def s487 : SearchState := (0,0xf000000fc003ffff1041041041041041,[cw115,cw55,cw4,cw2,cw3,cw5,cw6,cw7,cw8])
def s488 : SearchState := (0,0xf000000fc003ffff1041041041041041,[cw115,cw1,cw4,cw2,cw3,cw5,cw6,cw7,cw8])
def s489 : SearchState := (1,0xffffc00006186186186186186,[cw116,cw4,cw2,cw1,cw5,cw6,cw7,cw8])
def s490 : SearchState := (0,0xffffc00006186186186186186,[cw116,cw55,cw4,cw2,cw1,cw5,cw6,cw7,cw8])
def s491 : SearchState := (0,0xffffc00006186186186186186,[cw116,cw3,cw4,cw2,cw1,cw5,cw6,cw7,cw8])
def s492 : SearchState := (1,0xfff000fc00000000c30c30c30c30c30,[cw117,cw4,cw2,cw1,cw3,cw6,cw7,cw8])
def s493 : SearchState := (0,0xfff000fc00000000c30c30c30c30c30,[cw117,cw55,cw4,cw2,cw1,cw3,cw6,cw7,cw8])
def s494 : SearchState := (0,0xfff000fc00000000c30c30c30c30c30,[cw117,cw5,cw4,cw2,cw1,cw3,cw6,cw7,cw8])
def s495 : SearchState := (1,0xfc003ffc00000005145145145145145,[cw118,cw4,cw2,cw1,cw3,cw5,cw7,cw8])
def s496 : SearchState := (0,0xfc003ffc00000005145145145145145,[cw118,cw55,cw4,cw2,cw1,cw3,cw5,cw7,cw8])
def s497 : SearchState := (0,0xfc003ffc00000005145145145145145,[cw118,cw6,cw4,cw2,cw1,cw3,cw5,cw7,cw8])
def s498 : SearchState := (1,0xfc0fc0fc0fc00410410410410410,[cw119,cw4,cw2,cw1,cw3,cw5,cw6,cw8])
def s499 : SearchState := (0,0xfc0fc0fc0fc00410410410410410,[cw119,cw55,cw4,cw2,cw1,cw3,cw5,cw6,cw8])
def s500 : SearchState := (0,0xfc0fc0fc0fc00410410410410410,[cw119,cw7,cw4,cw2,cw1,cw3,cw5,cw6,cw8])
def s501 : SearchState := (1,0xfff03f0008a28a28a28a28a28,[cw120,cw4,cw2,cw1,cw3,cw5,cw6,cw7])
def s502 : SearchState := (0,0xfff03f0008a28a28a28a28a28,[cw120,cw55,cw4,cw2,cw1,cw3,cw5,cw6,cw7])
def s503 : SearchState := (0,0xfff03f0008a28a28a28a28a28,[cw120,cw8,cw4,cw2,cw1,cw3,cw5,cw6,cw7])
def s504 : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw55,cw1,cw3,cw5,cw6,cw7,cw8])
def s505 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw55,cw1,cw3,cw5,cw6,cw7,cw8])
def s506 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw2,cw55,cw1,cw3,cw5,cw6,cw7,cw8])
def s507 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw55,cw2,cw1,cw3,cw6,cw7,cw8])
def s508 : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw55,cw2,cw1,cw3,cw5,cw6,cw7])
def s509 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw55,cw2,cw1,cw3,cw5,cw6,cw7])
def s510 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw55,cw2,cw1,cw3,cw5,cw6,cw7])
def s511 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw55,cw4,cw1,cw5,cw6,cw7,cw8])
def s512 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw55,cw4,cw1,cw5,cw6,cw7,cw8])
def s513 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw55,cw4,cw1,cw5,cw6,cw7,cw8])
def s514 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw55,cw4,cw1,cw3,cw5,cw7,cw8])
def s515 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw55,cw4,cw2,cw5,cw6,cw7,cw8])
def s516 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw55,cw4,cw2,cw3,cw5,cw7,cw8])
def s517 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw55,cw4,cw2,cw3,cw5,cw7,cw8])
def s518 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw55,cw4,cw2,cw3,cw5,cw7,cw8])
def s519 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw55,cw4,cw2,cw1,cw5,cw7,cw8])
def s520 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw55,cw4,cw2,cw1,cw5,cw7,cw8])
def s521 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw55,cw4,cw2,cw1,cw5,cw7,cw8])
def s522 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw55,cw4,cw2,cw1,cw3,cw6,cw8])
def s523 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw55,cw4,cw2,cw1,cw3,cw6,cw8])
def s524 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw55,cw4,cw2,cw1,cw3,cw6,cw8])
def s525 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw55,cw4,cw2,cw1,cw3,cw6,cw7])
def s526 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw55,cw4,cw2,cw1,cw3,cw6,cw7])
def s527 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw55,cw4,cw2,cw1,cw3,cw6,cw7])
def s528 : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw55,cw4,cw2,cw1,cw3,cw5,cw6])
def s529 : SearchState := (1,0x3f0000000000000000000000000,[cw22,cw4,cw6,cw1,cw3,cw5,cw2,cw7,cw8])
def s530 : SearchState := (1,0xf00003f00003ffff1041041041041041,[cw121,cw4,cw6,cw3,cw5,cw2,cw7,cw8])
def s531 : SearchState := (0,0xf00003f00003ffff1041041041041041,[cw121,cw22,cw4,cw6,cw3,cw5,cw2,cw7,cw8])
def s532 : SearchState := (0,0xf00003f00003ffff1041041041041041,[cw121,cw1,cw4,cw6,cw3,cw5,cw2,cw7,cw8])
def s533 : SearchState := (1,0x3f03ffc00006186186186186186,[cw122,cw4,cw6,cw1,cw5,cw2,cw7,cw8])
def s534 : SearchState := (0,0x3f03ffc00006186186186186186,[cw122,cw22,cw4,cw6,cw1,cw5,cw2,cw7,cw8])
def s535 : SearchState := (0,0x3f03ffc00006186186186186186,[cw122,cw3,cw4,cw6,cw1,cw5,cw2,cw7,cw8])
def s536 : SearchState := (1,0xfff03f0000000000c30c30c30c30c30,[cw123,cw4,cw6,cw1,cw3,cw2,cw7,cw8])
def s537 : SearchState := (0,0xfff03f0000000000c30c30c30c30c30,[cw123,cw22,cw4,cw6,cw1,cw3,cw2,cw7,cw8])
def s538 : SearchState := (0,0xfff03f0000000000c30c30c30c30c30,[cw123,cw5,cw4,cw6,cw1,cw3,cw2,cw7,cw8])
def s539 : SearchState := (1,0xf03f03ffc000003f2082082082082082,[cw124,cw4,cw6,cw1,cw3,cw5,cw7,cw8])
def s540 : SearchState := (0,0xf03f03ffc000003f2082082082082082,[cw124,cw22,cw4,cw6,cw1,cw3,cw5,cw7,cw8])
def s541 : SearchState := (0,0xf03f03ffc000003f2082082082082082,[cw124,cw2,cw4,cw6,cw1,cw3,cw5,cw7,cw8])
def s542 : SearchState := (1,0xfff000fc0fc00410410410410410,[cw125,cw4,cw6,cw1,cw3,cw5,cw2,cw8])
def s543 : SearchState := (0,0xfff000fc0fc00410410410410410,[cw125,cw22,cw4,cw6,cw1,cw3,cw5,cw2,cw8])
def s544 : SearchState := (0,0xfff000fc0fc00410410410410410,[cw125,cw7,cw4,cw6,cw1,cw3,cw5,cw2,cw8])
def s545 : SearchState := (1,0x3f03f03f0008a28a28a28a28a28,[cw126,cw4,cw6,cw1,cw3,cw5,cw2,cw7])
def s546 : SearchState := (0,0x3f03f03f0008a28a28a28a28a28,[cw126,cw22,cw4,cw6,cw1,cw3,cw5,cw2,cw7])
def s547 : SearchState := (0,0x3f03f03f0008a28a28a28a28a28,[cw126,cw8,cw4,cw6,cw1,cw3,cw5,cw2,cw7])
def s548 : SearchState := (1,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw22,cw1,cw3,cw5,cw2,cw7,cw8])
def s549 : SearchState := (0,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw4,cw22,cw1,cw3,cw5,cw2,cw7,cw8])
def s550 : SearchState := (0,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw6,cw22,cw1,cw3,cw5,cw2,cw7,cw8])
def s551 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw22,cw6,cw3,cw5,cw2,cw7,cw8])
def s552 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw22,cw6,cw1,cw3,cw2,cw7,cw8])
def s553 : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw22,cw6,cw1,cw3,cw5,cw2,cw7])
def s554 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw22,cw6,cw1,cw3,cw5,cw2,cw7])
def s555 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw22,cw6,cw1,cw3,cw5,cw2,cw7])
def s556 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw22,cw4,cw3,cw5,cw2,cw7,cw8])
def s557 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw22,cw4,cw3,cw5,cw2,cw7,cw8])
def s558 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw22,cw4,cw3,cw5,cw2,cw7,cw8])
def s559 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw22,cw4,cw1,cw5,cw2,cw7,cw8])
def s560 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw22,cw4,cw1,cw5,cw2,cw7,cw8])
def s561 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw22,cw4,cw1,cw5,cw2,cw7,cw8])
def s562 : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw5,cw22,cw4,cw1,cw3,cw2,cw7,cw8])
def s563 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw22,cw4,cw1,cw3,cw5,cw7,cw8])
def s564 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw22,cw4,cw6,cw5,cw2,cw7,cw8])
def s565 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw22,cw4,cw6,cw1,cw5,cw7,cw8])
def s566 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw22,cw4,cw6,cw1,cw5,cw7,cw8])
def s567 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw22,cw4,cw6,cw1,cw5,cw7,cw8])
def s568 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw22,cw4,cw6,cw1,cw3,cw2,cw8])
def s569 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw22,cw4,cw6,cw1,cw3,cw2,cw8])
def s570 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw22,cw4,cw6,cw1,cw3,cw2,cw8])
def s571 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw22,cw4,cw6,cw1,cw3,cw2,cw7])
def s572 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw22,cw4,cw6,cw1,cw3,cw2,cw7])
def s573 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw22,cw4,cw6,cw1,cw3,cw2,cw7])
def s574 : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw22,cw4,cw6,cw1,cw3,cw5,cw2])
def s575 : SearchState := (1,0xfc00000000000000000000000000,[cw75,cw4,cw7,cw1,cw3,cw5,cw2,cw6,cw8])
def s576 : SearchState := (1,0xf000fc000003ffff1041041041041041,[cw127,cw4,cw7,cw3,cw5,cw2,cw6,cw8])
def s577 : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw75,cw4,cw7,cw3,cw5,cw2,cw6,cw8])
def s578 : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw1,cw4,cw7,cw3,cw5,cw2,cw6,cw8])
def s579 : SearchState := (1,0xfc003ffc00006186186186186186,[cw128,cw4,cw7,cw1,cw5,cw2,cw6,cw8])
def s580 : SearchState := (0,0xf000fc003fffffff71c71c71c71c71c7,[cw129,cw1,cw4,cw7,cw5,cw2,cw6,cw8])
def s581 : SearchState := (1,0xf03ffc0ffffc003f6186186186186186,[cw130,cw4,cw7,cw1,cw5,cw6,cw8])
def s582 : SearchState := (0,0xf03ffc0ffffc003f6186186186186186,[cw130,cw128,cw4,cw7,cw1,cw5,cw6,cw8])
def s583 : SearchState := (0,0xf03ffc0ffffc003f6186186186186186,[cw130,cw2,cw4,cw7,cw1,cw5,cw6,cw8])
def s584 : SearchState := (1,0xfc0fff03ffc000071c71c71c71c71c7,[cw131,cw4,cw7,cw1,cw5,cw2,cw8])
def s585 : SearchState := (0,0xfc0fff03ffc000071c71c71c71c71c7,[cw131,cw128,cw4,cw7,cw1,cw5,cw2,cw8])
def s586 : SearchState := (0,0xfc0fff03ffc000071c71c71c71c71c7,[cw131,cw6,cw4,cw7,cw1,cw5,cw2,cw8])
def s587 : SearchState := (1,0xffffc0fc0fc08618618618618618,[cw132,cw128,cw1,cw5,cw2,cw6,cw8])
def s588 : SearchState := (0,0xffffc0fc0fc08618618618618618,[cw132,cw4,cw128,cw1,cw5,cw2,cw6,cw8])
def s589 : SearchState := (0,0xffffc0fc0fc08618618618618618,[cw132,cw7,cw128,cw1,cw5,cw2,cw6,cw8])
def s590 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw128,cw7,cw1,cw2,cw6,cw8])
def s591 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw128,cw7,cw1,cw2,cw6,cw8])
def s592 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw5,cw128,cw7,cw1,cw2,cw6,cw8])
def s593 : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw128,cw7,cw1,cw5,cw2,cw6])
def s594 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw128,cw7,cw1,cw5,cw2,cw6])
def s595 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw128,cw7,cw1,cw5,cw2,cw6])
def s596 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw128,cw4,cw1,cw2,cw6,cw8])
def s597 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw128,cw4,cw1,cw2,cw6,cw8])
def s598 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw128,cw4,cw1,cw2,cw6,cw8])
def s599 : SearchState := (1,0xfc003fffffc08e38e38e38e38e38,[cw40,cw128,cw4,cw1,cw5,cw2,cw6])
def s600 : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw128,cw4,cw1,cw5,cw2,cw6])
def s601 : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw8,cw128,cw4,cw1,cw5,cw2,cw6])
def s602 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw128,cw4,cw7,cw5,cw2,cw8])
def s603 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw128,cw4,cw7,cw5,cw2,cw8])
def s604 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw128,cw4,cw7,cw5,cw2,cw8])
def s605 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw128,cw4,cw7,cw1,cw2,cw6])
def s606 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw128,cw4,cw7,cw1,cw2,cw6])
def s607 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw128,cw4,cw7,cw1,cw2,cw6])
def s608 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw128,cw4,cw7,cw1,cw5,cw8])
def s609 : SearchState := (0,0xfc003ffc00006186186186186186,[cw128,cw75,cw4,cw7,cw1,cw5,cw2,cw6,cw8])
def s610 : SearchState := (0,0xfc003ffc00006186186186186186,[cw128,cw3,cw4,cw7,cw1,cw5,cw2,cw6,cw8])
def s611 : SearchState := (1,0xffffc00000000000c30c30c30c30c30,[cw133,cw4,cw7,cw1,cw3,cw2,cw6,cw8])
def s612 : SearchState := (0,0xffffc00000000000c30c30c30c30c30,[cw133,cw75,cw4,cw7,cw1,cw3,cw2,cw6,cw8])
def s613 : SearchState := (0,0xffffc00000000000c30c30c30c30c30,[cw133,cw5,cw4,cw7,cw1,cw3,cw2,cw6,cw8])
def s614 : SearchState := (1,0xf03ffc0fc000003f2082082082082082,[cw134,cw4,cw7,cw1,cw3,cw5,cw6,cw8])
def s615 : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw75,cw4,cw7,cw1,cw3,cw5,cw6,cw8])
def s616 : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw2,cw4,cw7,cw1,cw3,cw5,cw6,cw8])
def s617 : SearchState := (1,0xfc0fff0000000005145145145145145,[cw135,cw4,cw7,cw1,cw3,cw5,cw2,cw8])
def s618 : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw75,cw4,cw7,cw1,cw3,cw5,cw2,cw8])
def s619 : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw6,cw4,cw7,cw1,cw3,cw5,cw2,cw8])
def s620 : SearchState := (1,0xfc003f03f0008a28a28a28a28a28,[cw136,cw4,cw7,cw1,cw3,cw5,cw2,cw6])
def s621 : SearchState := (0,0xfc003f03f0008a28a28a28a28a28,[cw136,cw75,cw4,cw7,cw1,cw3,cw5,cw2,cw6])
def s622 : SearchState := (0,0xfc003f03f0008a28a28a28a28a28,[cw136,cw8,cw4,cw7,cw1,cw3,cw5,cw2,cw6])
def s623 : SearchState := (1,0xffffc0fc0fc08618618618618618,[cw132,cw75,cw1,cw3,cw5,cw2,cw6,cw8])
def s624 : SearchState := (1,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw75,cw1,cw3,cw2,cw6,cw8])
def s625 : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw132,cw75,cw1,cw3,cw2,cw6,cw8])
def s626 : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw5,cw75,cw1,cw3,cw2,cw6,cw8])
def s627 : SearchState := (1,0xffffffffffc08e38e38e38e38e38,[cw137,cw75,cw1,cw3,cw5,cw2,cw6])
def s628 : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw132,cw75,cw1,cw3,cw5,cw2,cw6])
def s629 : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw8,cw75,cw1,cw3,cw5,cw2,cw6])
def s630 : SearchState := (1,0xf000fc000003ffff1041041041041041,[cw127,cw132,cw3,cw5,cw2,cw6,cw8])
def s631 : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw75,cw132,cw3,cw5,cw2,cw6,cw8])
def s632 : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw1,cw132,cw3,cw5,cw2,cw6,cw8])
def s633 : SearchState := (0,0xffffc00000000000c30c30c30c30c30,[cw133,cw75,cw132,cw1,cw3,cw2,cw6,cw8])
def s634 : SearchState := (1,0xf03ffc0fc000003f2082082082082082,[cw134,cw132,cw1,cw3,cw5,cw6,cw8])
def s635 : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw75,cw132,cw1,cw3,cw5,cw6,cw8])
def s636 : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw2,cw132,cw1,cw3,cw5,cw6,cw8])
def s637 : SearchState := (1,0xfc0fff0000000005145145145145145,[cw135,cw132,cw1,cw3,cw5,cw2,cw8])
def s638 : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw75,cw132,cw1,cw3,cw5,cw2,cw8])
def s639 : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw6,cw132,cw1,cw3,cw5,cw2,cw8])
def s640 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw132,cw75,cw5,cw2,cw6,cw8])
def s641 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw132,cw75,cw3,cw5,cw2,cw8])
def s642 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw132,cw75,cw3,cw5,cw2,cw8])
def s643 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw132,cw75,cw3,cw5,cw2,cw8])
def s644 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw132,cw75,cw1,cw5,cw6,cw8])
def s645 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw132,cw75,cw1,cw5,cw6,cw8])
def s646 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw132,cw75,cw1,cw5,cw6,cw8])
def s647 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw132,cw75,cw1,cw5,cw2,cw8])
def s648 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw132,cw75,cw1,cw5,cw2,cw8])
def s649 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw132,cw75,cw1,cw5,cw2,cw8])
def s650 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw132,cw75,cw1,cw3,cw2,cw6])
def s651 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw132,cw75,cw1,cw3,cw2,cw6])
def s652 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw132,cw75,cw1,cw3,cw2,cw6])
def s653 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw132,cw75,cw1,cw3,cw5,cw8])
def s654 : SearchState := (0,0xffffc0fc0fc08618618618618618,[cw132,cw4,cw75,cw1,cw3,cw5,cw2,cw6,cw8])
def s655 : SearchState := (0,0xffffc0fc0fc08618618618618618,[cw132,cw7,cw75,cw1,cw3,cw5,cw2,cw6,cw8])
def s656 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw75,cw7,cw1,cw3,cw2,cw6,cw8])
def s657 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw75,cw7,cw1,cw3,cw2,cw6,cw8])
def s658 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw5,cw75,cw7,cw1,cw3,cw2,cw6,cw8])
def s659 : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw75,cw7,cw1,cw3,cw5,cw2,cw6])
def s660 : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw43,cw75,cw1,cw3,cw5,cw2,cw6])
def s661 : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw7,cw75,cw1,cw3,cw5,cw2,cw6])
def s662 : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw75,cw7,cw1,cw3,cw2,cw6])
def s663 : SearchState := (0,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw75,cw7,cw1,cw3,cw2,cw6])
def s664 : SearchState := (0,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw5,cw75,cw7,cw1,cw3,cw2,cw6])
def s665 : SearchState := (1,0xf000fc000003ffff1041041041041041,[cw127,cw43,cw7,cw3,cw5,cw2,cw6])
def s666 : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw75,cw43,cw7,cw3,cw5,cw2,cw6])
def s667 : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw1,cw43,cw7,cw3,cw5,cw2,cw6])
def s668 : SearchState := (1,0xffffc00000000000c30c30c30c30c30,[cw133,cw43,cw7,cw1,cw3,cw2,cw6])
def s669 : SearchState := (0,0xffffc00000000000c30c30c30c30c30,[cw133,cw75,cw43,cw7,cw1,cw3,cw2,cw6])
def s670 : SearchState := (0,0xffffc00000000000c30c30c30c30c30,[cw133,cw5,cw43,cw7,cw1,cw3,cw2,cw6])
def s671 : SearchState := (1,0xf03ffc0fc000003f2082082082082082,[cw134,cw43,cw7,cw1,cw3,cw5,cw6])
def s672 : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw75,cw43,cw7,cw1,cw3,cw5,cw6])
def s673 : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw2,cw43,cw7,cw1,cw3,cw5,cw6])
def s674 : SearchState := (1,0xfc0fff0000000005145145145145145,[cw135,cw43,cw7,cw1,cw3,cw5,cw2])
def s675 : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw75,cw43,cw7,cw1,cw3,cw5,cw2])
def s676 : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw6,cw43,cw7,cw1,cw3,cw5,cw2])
def s677 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw43,cw75,cw1,cw3,cw2,cw6])
def s678 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw43,cw75,cw1,cw3,cw2,cw6])
def s679 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw43,cw75,cw1,cw3,cw2,cw6])
def s680 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw43,cw75,cw7,cw5,cw2,cw6])
def s681 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw43,cw75,cw7,cw3,cw5,cw2])
def s682 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw43,cw75,cw7,cw3,cw5,cw2])
def s683 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw43,cw75,cw7,cw3,cw5,cw2])
def s684 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw43,cw75,cw7,cw1,cw5,cw6])
def s685 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw43,cw75,cw7,cw1,cw5,cw6])
def s686 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw43,cw75,cw7,cw1,cw5,cw6])
def s687 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw43,cw75,cw7,cw1,cw5,cw2])
def s688 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw43,cw75,cw7,cw1,cw5,cw2])
def s689 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw43,cw75,cw7,cw1,cw5,cw2])
def s690 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw43,cw75,cw7,cw1,cw3,cw5])
def s691 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw75,cw7,cw1,cw3,cw5,cw2,cw6])
def s692 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw75,cw7,cw1,cw3,cw5,cw2,cw6])
def s693 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw75,cw4,cw1,cw3,cw2,cw6,cw8])
def s694 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw75,cw4,cw1,cw3,cw2,cw6,cw8])
def s695 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw75,cw4,cw1,cw3,cw2,cw6,cw8])
def s696 : SearchState := (1,0xfc003fffffc08e38e38e38e38e38,[cw40,cw75,cw4,cw1,cw3,cw5,cw2,cw6])
def s697 : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw40,cw75,cw1,cw3,cw5,cw2,cw6])
def s698 : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw4,cw75,cw1,cw3,cw5,cw2,cw6])
def s699 : SearchState := (0,0x3ffc00000000000000000000,[cw138,cw40,cw75,cw4,cw1,cw5,cw2,cw6])
def s700 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw75,cw4,cw1,cw3,cw2,cw6])
def s701 : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw40,cw75,cw4,cw1,cw3,cw2,cw6])
def s702 : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw5,cw75,cw4,cw1,cw3,cw2,cw6])
def s703 : SearchState := (1,0xf000fc000003ffff1041041041041041,[cw127,cw40,cw4,cw3,cw5,cw2,cw6])
def s704 : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw75,cw40,cw4,cw3,cw5,cw2,cw6])
def s705 : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw1,cw40,cw4,cw3,cw5,cw2,cw6])
def s706 : SearchState := (1,0xffffc00000000000c30c30c30c30c30,[cw133,cw40,cw4,cw1,cw3,cw2,cw6])
def s707 : SearchState := (0,0xffffc00000000000c30c30c30c30c30,[cw133,cw75,cw40,cw4,cw1,cw3,cw2,cw6])
def s708 : SearchState := (0,0xffffc00000000000c30c30c30c30c30,[cw133,cw5,cw40,cw4,cw1,cw3,cw2,cw6])
def s709 : SearchState := (1,0xf03ffc0fc000003f2082082082082082,[cw134,cw40,cw4,cw1,cw3,cw5,cw6])
def s710 : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw75,cw40,cw4,cw1,cw3,cw5,cw6])
def s711 : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw2,cw40,cw4,cw1,cw3,cw5,cw6])
def s712 : SearchState := (1,0xfc0fff0000000005145145145145145,[cw135,cw40,cw4,cw1,cw3,cw5,cw2])
def s713 : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw75,cw40,cw4,cw1,cw3,cw5,cw2])
def s714 : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw6,cw40,cw4,cw1,cw3,cw5,cw2])
def s715 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw40,cw75,cw1,cw3,cw2,cw6])
def s716 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw40,cw75,cw1,cw3,cw2,cw6])
def s717 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw5,cw40,cw75,cw1,cw3,cw2,cw6])
def s718 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw40,cw75,cw4,cw5,cw2,cw6])
def s719 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw40,cw75,cw4,cw3,cw5,cw2])
def s720 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw40,cw75,cw4,cw3,cw5,cw2])
def s721 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw40,cw75,cw4,cw3,cw5,cw2])
def s722 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw40,cw75,cw4,cw1,cw5,cw6])
def s723 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw40,cw75,cw4,cw1,cw5,cw6])
def s724 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw40,cw75,cw4,cw1,cw5,cw6])
def s725 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw40,cw75,cw4,cw1,cw5,cw2])
def s726 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw40,cw75,cw4,cw1,cw5,cw2])
def s727 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw40,cw75,cw4,cw1,cw5,cw2])
def s728 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw40,cw75,cw4,cw1,cw3,cw5])
def s729 : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw75,cw4,cw1,cw3,cw5,cw2,cw6])
def s730 : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw8,cw75,cw4,cw1,cw3,cw5,cw2,cw6])
def s731 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw75,cw4,cw7,cw5,cw2,cw6,cw8])
def s732 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw75,cw4,cw7,cw3,cw5,cw2,cw8])
def s733 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw75,cw4,cw7,cw3,cw5,cw2,cw8])
def s734 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw75,cw4,cw7,cw3,cw5,cw2,cw8])
def s735 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw75,cw4,cw7,cw1,cw5,cw6,cw8])
def s736 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw75,cw4,cw7,cw1,cw5,cw6,cw8])
def s737 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw75,cw4,cw7,cw1,cw5,cw6,cw8])
def s738 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw75,cw4,cw7,cw1,cw5,cw2,cw8])
def s739 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw75,cw4,cw7,cw1,cw5,cw2,cw8])
def s740 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw75,cw4,cw7,cw1,cw5,cw2,cw8])
def s741 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw75,cw4,cw7,cw1,cw3,cw2,cw6])
def s742 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw75,cw4,cw7,cw1,cw3,cw2,cw6])
def s743 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw75,cw4,cw7,cw1,cw3,cw2,cw6])
def s744 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw75,cw4,cw7,cw1,cw3,cw5,cw8])
def s745 : SearchState := (3,0xffffff03f0008a28a28a28a28a28,[cw43,cw1,cw3,cw5,cw2,cw6,cw7])
def s746 : SearchState := (1,0x3f0000000000000000000,[cw29,cw43,cw1,cw3,cw5,cw2,cw6,cw7])
def s747 : SearchState := (1,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw43,cw1,cw3,cw5,cw2,cw6,cw7])
def s748 : SearchState := (1,0x3f0000000000000000000000,[cw53,cw43,cw3,cw1,cw5,cw2,cw6,cw7])
def s749 : SearchState := (1,0xfffffffff000ebaebaebaebaebae,[cw140,cw43,cw3,cw1,cw5,cw2,cw6,cw7])
def s750 : SearchState := (1,0x820820820820820,[cw78,cw43,cw5,cw1,cw3,cw2,cw6,cw7])
def s751 : SearchState := (2,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw1,cw3,cw2,cw6,cw7])
def s752 : SearchState := (0,0x3f0000000000000000000,[cw29,cw85,cw1,cw43,cw3,cw2,cw6,cw7])
def s753 : SearchState := (0,0xffffffffff03ffff9e79e79e79e79e79,[cw141,cw85,cw1,cw43,cw3,cw2,cw6,cw7])
def s754 : SearchState := (0,0x3f0000000000000000000000,[cw53,cw85,cw3,cw43,cw1,cw2,cw6,cw7])
def s755 : SearchState := (0,0xffffffffffff000efbefbefbefbefbe,[cw142,cw85,cw3,cw43,cw1,cw2,cw6,cw7])
def s756 : SearchState := (0,0x3f000fc00000000000000000000000,[cw109,cw85,cw2,cw43,cw1,cw3,cw6,cw7])
def s757 : SearchState := (0,0xffffffffff03f03faebaebaebaebaeba,[cw143,cw85,cw2,cw43,cw1,cw3,cw6,cw7])
def s758 : SearchState := (1,0xfc003f0000000000000000000000000,[cw111,cw85,cw43,cw1,cw3,cw2,cw7])
def s759 : SearchState := (0,0xfc003f0000000000000000000000000,[cw111,cw85,cw6,cw43,cw1,cw3,cw2,cw7])
def s760 : SearchState := (0,0xfffffffff03f000df7df7df7df7df7d,[cw144,cw85,cw6,cw43,cw1,cw3,cw2,cw7])
def s761 : SearchState := (0,0xfc00000000000410410410410410,[cw113,cw85,cw7,cw43,cw1,cw3,cw2,cw6])
def s762 : SearchState := (1,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw7,cw43,cw1,cw3,cw2,cw6])
def s763 : SearchState := (0,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw85,cw7,cw43,cw1,cw3,cw2,cw6])
def s764 : SearchState := (1,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw1,cw85,cw3,cw2,cw6,cw7])
def s765 : SearchState := (0,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw43,cw1,cw85,cw3,cw2,cw6,cw7])
def s766 : SearchState := (1,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw2,cw85,cw1,cw3,cw6,cw7])
def s767 : SearchState := (0,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw43,cw2,cw85,cw1,cw3,cw6,cw7])
def s768 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw85,cw43,cw2,cw6,cw7])
def s769 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw85,cw43,cw2,cw6,cw7])
def s770 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw85,cw43,cw3,cw6,cw7])
def s771 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw85,cw43,cw3,cw6,cw7])
def s772 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw85,cw43,cw3,cw2,cw7])
def s773 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw85,cw43,cw3,cw2,cw7])
def s774 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw85,cw43,cw3,cw2,cw7])
def s775 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw85,cw43,cw3,cw2,cw7])
def s776 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw85,cw43,cw3,cw2,cw6])
def s777 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw85,cw43,cw1,cw6,cw7])
def s778 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw85,cw43,cw1,cw6,cw7])
def s779 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw85,cw43,cw1,cw6,cw7])
def s780 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw85,cw43,cw1,cw6,cw7])
def s781 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw85,cw43,cw1,cw3,cw7])
def s782 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw85,cw43,cw1,cw3,cw7])
def s783 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw85,cw43,cw1,cw3,cw6])
def s784 : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw5,cw1,cw3,cw2,cw6,cw7])
def s785 : SearchState := (1,0xfc00000000000000000000000,[cw55,cw43,cw2,cw1,cw3,cw5,cw6,cw7])
def s786 : SearchState := (1,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw43,cw2,cw1,cw3,cw5,cw6,cw7])
def s787 : SearchState := (1,0x3f0000000000000000000000000,[cw22,cw43,cw6,cw1,cw3,cw5,cw2,cw7])
def s788 : SearchState := (1,0xfc0ffffff03f000db6db6db6db6db6d,[cw147,cw43,cw6,cw1,cw3,cw5,cw2,cw7])
def s789 : SearchState := (1,0xfc00000000000000000000000000,[cw75,cw43,cw7,cw1,cw3,cw5,cw2,cw6])
def s790 : SearchState := (1,0xfc003ffc00006186186186186186,[cw128,cw43,cw7,cw1,cw5,cw2,cw6])
def s791 : SearchState := (0,0xfc003ffc00006186186186186186,[cw128,cw75,cw43,cw7,cw1,cw5,cw2,cw6])
def s792 : SearchState := (0,0xfc003ffc00006186186186186186,[cw128,cw3,cw43,cw7,cw1,cw5,cw2,cw6])
def s793 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw75,cw43,cw1,cw3,cw2,cw6])
def s794 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw75,cw43,cw1,cw3,cw2,cw6])
def s795 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw75,cw43,cw1,cw3,cw2,cw6])
def s796 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw75,cw43,cw7,cw5,cw2,cw6])
def s797 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw75,cw43,cw7,cw3,cw5,cw2])
def s798 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw75,cw43,cw7,cw3,cw5,cw2])
def s799 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw75,cw43,cw7,cw3,cw5,cw2])
def s800 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw75,cw43,cw7,cw1,cw5,cw6])
def s801 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw75,cw43,cw7,cw1,cw5,cw6])
def s802 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw75,cw43,cw7,cw1,cw5,cw6])
def s803 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw75,cw43,cw7,cw1,cw5,cw2])
def s804 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw75,cw43,cw7,cw1,cw5,cw2])
def s805 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw75,cw43,cw7,cw1,cw5,cw2])
def s806 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw75,cw43,cw7,cw1,cw3,cw5])
def s807 : SearchState := (1,0xffffffffffc08e38e38e38e38e38,[cw137,cw43,cw7,cw1,cw3,cw5,cw2,cw6])
def s808 : SearchState := (2,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw43,cw5,cw2,cw6,cw7])
def s809 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw43,cw5,cw2,cw6,cw7])
def s810 : SearchState := (1,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw43,cw3,cw2,cw6,cw7])
def s811 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw43,cw3,cw5,cw6,cw7])
def s812 : SearchState := (1,0xf000ffffff03f03f8a28a28a28a28a28,[cw148,cw1,cw2,cw3,cw5,cw6,cw7])
def s813 : SearchState := (0,0xf000ffffff03f03f8a28a28a28a28a28,[cw148,cw0,cw1,cw2,cw3,cw5,cw6,cw7])
def s814 : SearchState := (0,0xf000ffffff03f03f8a28a28a28a28a28,[cw148,cw43,cw1,cw2,cw3,cw5,cw6,cw7])
def s815 : SearchState := (1,0xf00000003ffc003f6186186186186186,[cw9,cw1,cw2,cw43,cw5,cw6,cw7])
def s816 : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw0,cw1,cw2,cw43,cw5,cw6,cw7])
def s817 : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw3,cw1,cw2,cw43,cw5,cw6,cw7])
def s818 : SearchState := (1,0xffff00000000003f0c30c30c30c30c30,[cw11,cw1,cw2,cw43,cw3,cw6,cw7])
def s819 : SearchState := (0,0xffff00000000003f0c30c30c30c30c30,[cw11,cw0,cw1,cw2,cw43,cw3,cw6,cw7])
def s820 : SearchState := (0,0xffff00000000003f0c30c30c30c30c30,[cw11,cw5,cw1,cw2,cw43,cw3,cw6,cw7])
def s821 : SearchState := (1,0xffc003f00000003f5145145145145145,[cw12,cw1,cw2,cw43,cw3,cw5,cw7])
def s822 : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw0,cw1,cw2,cw43,cw3,cw5,cw7])
def s823 : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw6,cw1,cw2,cw43,cw3,cw5,cw7])
def s824 : SearchState := (1,0xf000fc0000fc0fff0410410410410410,[cw13,cw1,cw2,cw43,cw3,cw5,cw6])
def s825 : SearchState := (0,0xf000fc0000fc0fff0410410410410410,[cw13,cw0,cw1,cw2,cw43,cw3,cw5,cw6])
def s826 : SearchState := (0,0xf000fc0000fc0fff0410410410410410,[cw13,cw7,cw1,cw2,cw43,cw3,cw5,cw6])
def s827 : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw0,cw43,cw3,cw5,cw6,cw7])
def s828 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw0,cw43,cw3,cw5,cw6,cw7])
def s829 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw2,cw0,cw43,cw3,cw5,cw6,cw7])
def s830 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw0,cw2,cw43,cw5,cw6,cw7])
def s831 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw0,cw2,cw43,cw5,cw6,cw7])
def s832 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw3,cw0,cw2,cw43,cw5,cw6,cw7])
def s833 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw0,cw2,cw43,cw3,cw5,cw7])
def s834 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw0,cw2,cw43,cw3,cw5,cw7])
def s835 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw0,cw2,cw43,cw3,cw5,cw7])
def s836 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw0,cw1,cw43,cw5,cw6,cw7])
def s837 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw0,cw1,cw43,cw5,cw6,cw7])
def s838 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw0,cw1,cw43,cw5,cw6,cw7])
def s839 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw0,cw1,cw43,cw3,cw5,cw7])
def s840 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw0,cw1,cw43,cw3,cw5,cw7])
def s841 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw6,cw0,cw1,cw43,cw3,cw5,cw7])
def s842 : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw43,cw3,cw5,cw6,cw7])
def s843 : SearchState := (3,0xffc003f00003ffff5145145145145145,[cw17,cw43,cw3,cw5,cw2,cw7])
def s844 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw43,cw3,cw5,cw2,cw7])
def s845 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw43,cw3,cw5,cw2,cw7])
def s846 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw43,cw3,cw5,cw2,cw7])
def s847 : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw43,cw3,cw5,cw2,cw6])
def s848 : SearchState := (1,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw3,cw5,cw43,cw1,cw2,cw6,cw7])
def s849 : SearchState := (3,0xf03f000ffffc003f6186186186186186,[cw18,cw43,cw1,cw5,cw6,cw7])
def s850 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw43,cw1,cw5,cw6,cw7])
def s851 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw43,cw1,cw5,cw6,cw7])
def s852 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw43,cw1,cw5,cw6,cw7])
def s853 : SearchState := (3,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw43,cw1,cw5,cw2,cw7])
def s854 : SearchState := (1,0x3f03f0000000000000000000000,[cw149,cw41,cw43,cw1,cw5,cw2,cw7])
def s855 : SearchState := (1,0xfc0fffffffff000fbefbefbefbefbef,[cw150,cw41,cw43,cw1,cw5,cw2,cw7])
def s856 : SearchState := (1,0x1041041041041041,[cw66,cw41,cw1,cw43,cw5,cw2,cw7])
def s857 : SearchState := (2,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw1,cw43,cw5,cw2,cw7])
def s858 : SearchState := (1,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw41,cw1,cw43,cw5,cw2,cw7])
def s859 : SearchState := (1,0xfc00000000000000000000000000000,[cw24,cw41,cw5,cw43,cw1,cw2,cw7])
def s860 : SearchState := (1,0xfff03f03ffc00007df7df7df7df7df7,[cw68,cw41,cw5,cw43,cw1,cw2,cw7])
def s861 : SearchState := (1,0x2082082082082082,[cw69,cw41,cw2,cw43,cw1,cw5,cw7])
def s862 : SearchState := (2,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw2,cw43,cw1,cw5,cw7])
def s863 : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw41,cw2,cw43,cw1,cw5,cw7])
def s864 : SearchState := (1,0xfc00000000000000000000,[cw60,cw41,cw7,cw43,cw1,cw5,cw2])
def s865 : SearchState := (1,0xfc0fff03ffc0fc075d75d75d75d75d7,[cw70,cw41,cw7,cw43,cw1,cw5,cw2])
def s866 : SearchState := (1,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw43,cw1,cw41,cw5,cw2,cw7])
def s867 : SearchState := (2,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw41,cw1,cw2,cw7])
def s868 : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw5,cw41,cw1,cw2,cw7])
def s869 : SearchState := (1,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw43,cw2,cw41,cw1,cw5,cw7])
def s870 : SearchState := (1,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw41,cw43,cw2,cw7])
def s871 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw41,cw43,cw5,cw7])
def s872 : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw41,cw43,cw5,cw7])
def s873 : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw41,cw43,cw5,cw2])
def s874 : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw41,cw43,cw1,cw7])
def s875 : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw41,cw43,cw1,cw2])
def s876 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw41,cw43,cw1,cw2])
def s877 : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw41,cw43,cw1,cw5])
def s878 : SearchState := (2,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw43,cw1,cw5,cw2,cw7])
def s879 : SearchState := (2,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw43,cw1,cw5,cw2,cw7])
def s880 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw6,cw43,cw1,cw5,cw2,cw7])
def s881 : SearchState := (1,0x3f0000000000000000000000000000,[cw57,cw5,cw2,cw43,cw1,cw3,cw6,cw7])
def s882 : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw43,cw1,cw3,cw6,cw7])
def s883 : SearchState := (1,0xfc00000000000000000000000000000,[cw24,cw5,cw6,cw43,cw1,cw3,cw2,cw7])
def s884 : SearchState := (1,0xfff03f0000000005d75d75d75d75d75,[cw90,cw5,cw6,cw43,cw1,cw3,cw2,cw7])
def s885 : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw43,cw1,cw3,cw2,cw6])
def s886 : SearchState := (0,0xfc00000000000820820820820820,[cw151,cw39,cw43,cw7,cw1,cw3,cw2,cw6])
def s887 : SearchState := (1,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw43,cw7,cw1,cw3,cw2,cw6])
def s888 : SearchState := (0,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw39,cw43,cw7,cw1,cw3,cw2,cw6])
def s889 : SearchState := (0,0xfc00000000000000000,[cw27,cw39,cw1,cw7,cw43,cw3,cw2,cw6])
def s890 : SearchState := (0,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw39,cw1,cw7,cw43,cw3,cw2,cw6])
def s891 : SearchState := (0,0xfc00000000000000000000,[cw60,cw39,cw3,cw7,cw43,cw1,cw2,cw6])
def s892 : SearchState := (0,0xffffc003ffc0fc06db6db6db6db6db6,[cw152,cw39,cw3,cw7,cw43,cw1,cw2,cw6])
def s893 : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw39,cw2,cw7,cw43,cw1,cw3,cw6])
def s894 : SearchState := (0,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw39,cw2,cw7,cw43,cw1,cw3,cw6])
def s895 : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw39,cw6,cw7,cw43,cw1,cw3,cw2])
def s896 : SearchState := (0,0xffffff000fc0fc05d75d75d75d75d75,[cw153,cw39,cw6,cw7,cw43,cw1,cw3,cw2])
def s897 : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw39,cw43,cw3,cw2,cw6])
def s898 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw7,cw1,cw39,cw43,cw3,cw2,cw6])
def s899 : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw39,cw43,cw1,cw3,cw6])
def s900 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw7,cw2,cw39,cw43,cw1,cw3,cw6])
def s901 : SearchState := (0,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw43,cw1,cw39,cw7,cw3,cw2,cw6])
def s902 : SearchState := (0,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw43,cw2,cw39,cw7,cw1,cw3,cw6])
def s903 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw39,cw7,cw43,cw2,cw6])
def s904 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw39,cw7,cw43,cw2,cw6])
def s905 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw39,cw7,cw43,cw3,cw6])
def s906 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw39,cw7,cw43,cw3,cw6])
def s907 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw39,cw7,cw43,cw3,cw2])
def s908 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw39,cw7,cw43,cw3,cw2])
def s909 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw39,cw7,cw43,cw3,cw2])
def s910 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw39,cw7,cw43,cw3,cw2])
def s911 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw39,cw7,cw43,cw1,cw6])
def s912 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw39,cw7,cw43,cw1,cw6])
def s913 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw39,cw7,cw43,cw1,cw6])
def s914 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw39,cw7,cw43,cw1,cw6])
def s915 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw39,cw7,cw43,cw1,cw3])
def s916 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw39,cw7,cw43,cw1,cw3])
def s917 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw43,cw1,cw3,cw2,cw6])
def s918 : SearchState := (2,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw43,cw1,cw3,cw5,cw7])
def s919 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw43,cw1,cw3,cw5,cw7])
def s920 : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw43,cw1,cw3,cw5,cw6])
def s921 : SearchState := (1,0xfc0fff000fc0fc05555555555555555,[cw91,cw6,cw7,cw43,cw1,cw3,cw5,cw2])
def s922 : SearchState := (2,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw1,cw3,cw5,cw2,cw6,cw7])
def s923 : SearchState := (0,0x3f0000000000000000000,[cw29,cw43,cw1,cw4,cw3,cw5,cw2,cw6,cw7])
def s924 : SearchState := (0,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw43,cw1,cw4,cw3,cw5,cw2,cw6,cw7])
def s925 : SearchState := (0,0x3f0000000000000000000000,[cw53,cw43,cw3,cw4,cw1,cw5,cw2,cw6,cw7])
def s926 : SearchState := (0,0xfffffffff000ebaebaebaebaebae,[cw140,cw43,cw3,cw4,cw1,cw5,cw2,cw6,cw7])
def s927 : SearchState := (0,0x820820820820820,[cw78,cw43,cw5,cw4,cw1,cw3,cw2,cw6,cw7])
def s928 : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw4,cw1,cw3,cw2,cw6,cw7])
def s929 : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw5,cw4,cw1,cw3,cw2,cw6,cw7])
def s930 : SearchState := (0,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw5,cw4,cw1,cw3,cw2,cw6,cw7])
def s931 : SearchState := (0,0xfc00000000000000000000000,[cw55,cw43,cw2,cw4,cw1,cw3,cw5,cw6,cw7])
def s932 : SearchState := (0,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw43,cw2,cw4,cw1,cw3,cw5,cw6,cw7])
def s933 : SearchState := (0,0x3f0000000000000000000000000,[cw22,cw43,cw6,cw4,cw1,cw3,cw5,cw2,cw7])
def s934 : SearchState := (0,0xfc0ffffff03f000db6db6db6db6db6d,[cw147,cw43,cw6,cw4,cw1,cw3,cw5,cw2,cw7])
def s935 : SearchState := (0,0xfc00000000000000000000000000,[cw75,cw43,cw7,cw4,cw1,cw3,cw5,cw2,cw6])
def s936 : SearchState := (1,0xffffffffffc08e38e38e38e38e38,[cw137,cw7,cw4,cw1,cw3,cw5,cw2,cw6])
def s937 : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw43,cw7,cw4,cw1,cw3,cw5,cw2,cw6])
def s938 : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw43,cw3,cw5,cw2,cw6,cw7])
def s939 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw4,cw1,cw43,cw3,cw5,cw2,cw6,cw7])
def s940 : SearchState := (1,0xfffffffc0000e38e38e38e38e38e,[cw106,cw3,cw43,cw1,cw5,cw2,cw6,cw7])
def s941 : SearchState := (0,0xfffffffc0000e38e38e38e38e38e,[cw106,cw4,cw3,cw43,cw1,cw5,cw2,cw6,cw7])
def s942 : SearchState := (2,0xfffffffc00000008e38e38e38e38e38,[cw42,cw43,cw1,cw3,cw2,cw6,cw7])
def s943 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw43,cw1,cw3,cw2,cw6,cw7])
def s944 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw5,cw43,cw1,cw3,cw2,cw6,cw7])
def s945 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw5,cw43,cw1,cw3,cw2,cw6,cw7])
def s946 : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw2,cw43,cw1,cw3,cw5,cw6,cw7])
def s947 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw43,cw1,cw3,cw5,cw6,cw7])
def s948 : SearchState := (1,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw6,cw43,cw1,cw3,cw5,cw2,cw7])
def s949 : SearchState := (0,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw4,cw6,cw43,cw1,cw3,cw5,cw2,cw7])
def s950 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw43,cw4,cw5,cw2,cw6,cw7])
def s951 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw43,cw4,cw5,cw2,cw6,cw7])
def s952 : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw43,cw4,cw3,cw2,cw6,cw7])
def s953 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw43,cw4,cw3,cw5,cw6,cw7])
def s954 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw43,cw4,cw3,cw5,cw6,cw7])
def s955 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw43,cw4,cw3,cw5,cw2,cw7])
def s956 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw43,cw4,cw3,cw5,cw2,cw7])
def s957 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw43,cw4,cw3,cw5,cw2,cw7])
def s958 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw43,cw4,cw3,cw5,cw2,cw7])
def s959 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw43,cw4,cw3,cw5,cw2,cw6])
def s960 : SearchState := (0,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw3,cw5,cw43,cw4,cw1,cw2,cw6,cw7])
def s961 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw43,cw4,cw1,cw5,cw6,cw7])
def s962 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw43,cw4,cw1,cw5,cw6,cw7])
def s963 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw43,cw4,cw1,cw5,cw6,cw7])
def s964 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw43,cw4,cw1,cw5,cw6,cw7])
def s965 : SearchState := (2,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw43,cw4,cw1,cw5,cw2,cw7])
def s966 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw43,cw4,cw1,cw5,cw2,cw7])
def s967 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw43,cw4,cw1,cw5,cw2,cw7])
def s968 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw6,cw43,cw4,cw1,cw5,cw2,cw7])
def s969 : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw5,cw2,cw43,cw4,cw1,cw3,cw6,cw7])
def s970 : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw43,cw4,cw1,cw3,cw6,cw7])
def s971 : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw5,cw6,cw43,cw4,cw1,cw3,cw2,cw7])
def s972 : SearchState := (0,0xfff03f0000000005d75d75d75d75d75,[cw90,cw5,cw6,cw43,cw4,cw1,cw3,cw2,cw7])
def s973 : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw43,cw4,cw1,cw3,cw2,cw6])
def s974 : SearchState := (0,0xfc00000000000820820820820820,[cw151,cw39,cw43,cw4,cw1,cw3,cw2,cw6])
def s975 : SearchState := (1,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw39,cw4,cw1,cw3,cw2,cw6])
def s976 : SearchState := (0,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw39,cw43,cw4,cw1,cw3,cw2,cw6])
def s977 : SearchState := (1,0xfc00000000000000000000000000,[cw75,cw39,cw43,cw1,cw3,cw2,cw6])
def s978 : SearchState := (0,0xfc00000000000000000000000000,[cw75,cw39,cw4,cw43,cw1,cw3,cw2,cw6])
def s979 : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw39,cw4,cw43,cw1,cw3,cw2,cw6])
def s980 : SearchState := (0,0xfc00000000000000000,[cw27,cw39,cw1,cw43,cw4,cw3,cw2,cw6])
def s981 : SearchState := (0,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw39,cw1,cw43,cw4,cw3,cw2,cw6])
def s982 : SearchState := (0,0xfc00000000000000000000,[cw60,cw39,cw3,cw43,cw4,cw1,cw2,cw6])
def s983 : SearchState := (0,0xffffc003ffc0fc06db6db6db6db6db6,[cw152,cw39,cw3,cw43,cw4,cw1,cw2,cw6])
def s984 : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw39,cw2,cw43,cw4,cw1,cw3,cw6])
def s985 : SearchState := (0,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw39,cw2,cw43,cw4,cw1,cw3,cw6])
def s986 : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw39,cw6,cw43,cw4,cw1,cw3,cw2])
def s987 : SearchState := (0,0xffffff000fc0fc05d75d75d75d75d75,[cw153,cw39,cw6,cw43,cw4,cw1,cw3,cw2])
def s988 : SearchState := (0,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw43,cw1,cw39,cw4,cw3,cw2,cw6])
def s989 : SearchState := (0,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw43,cw2,cw39,cw4,cw1,cw3,cw6])
def s990 : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw39,cw43,cw3,cw2,cw6])
def s991 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw4,cw1,cw39,cw43,cw3,cw2,cw6])
def s992 : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw2,cw39,cw43,cw1,cw3,cw6])
def s993 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw39,cw43,cw1,cw3,cw6])
def s994 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw39,cw43,cw4,cw2,cw6])
def s995 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw39,cw43,cw4,cw2,cw6])
def s996 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw39,cw43,cw4,cw3,cw6])
def s997 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw39,cw43,cw4,cw3,cw6])
def s998 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw39,cw43,cw4,cw3,cw2])
def s999 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw39,cw43,cw4,cw3,cw2])
def s1000 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw39,cw43,cw4,cw3,cw2])
def s1001 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw39,cw43,cw4,cw3,cw2])
def s1002 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw39,cw43,cw4,cw1,cw6])
def s1003 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw39,cw43,cw4,cw1,cw6])
def s1004 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw39,cw43,cw4,cw1,cw6])
def s1005 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw39,cw43,cw4,cw1,cw6])
def s1006 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw39,cw43,cw4,cw1,cw3])
def s1007 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw39,cw43,cw4,cw1,cw3])
def s1008 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw43,cw4,cw1,cw3,cw2,cw6])
def s1009 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw43,cw4,cw1,cw3,cw2,cw6])
def s1010 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw43,cw4,cw1,cw3,cw2,cw6])
def s1011 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw43,cw4,cw1,cw3,cw5,cw7])
def s1012 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw43,cw4,cw1,cw3,cw5,cw7])
def s1013 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw43,cw4,cw1,cw3,cw5,cw6])
def s1014 : SearchState := (0,0xfc0fff000fc0fc05555555555555555,[cw91,cw6,cw7,cw43,cw4,cw1,cw3,cw5,cw2])
def s1015 : SearchState := (2,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw1,cw3,cw5,cw2,cw6,cw7])
def s1016 : SearchState := (0,0x3f0000000000000000000,[cw29,cw43,cw1,cw8,cw3,cw5,cw2,cw6,cw7])
def s1017 : SearchState := (0,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw43,cw1,cw8,cw3,cw5,cw2,cw6,cw7])
def s1018 : SearchState := (0,0x3f0000000000000000000000,[cw53,cw43,cw3,cw8,cw1,cw5,cw2,cw6,cw7])
def s1019 : SearchState := (0,0xfffffffff000ebaebaebaebaebae,[cw140,cw43,cw3,cw8,cw1,cw5,cw2,cw6,cw7])
def s1020 : SearchState := (0,0x820820820820820,[cw78,cw43,cw5,cw8,cw1,cw3,cw2,cw6,cw7])
def s1021 : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw8,cw1,cw3,cw2,cw6,cw7])
def s1022 : SearchState := (0,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw5,cw8,cw1,cw3,cw2,cw6,cw7])
def s1023 : SearchState := (0,0xfc00000000000000000000000,[cw55,cw43,cw2,cw8,cw1,cw3,cw5,cw6,cw7])
def s1024 : SearchState := (0,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw43,cw2,cw8,cw1,cw3,cw5,cw6,cw7])
def s1025 : SearchState := (0,0x3f0000000000000000000000000,[cw22,cw43,cw6,cw8,cw1,cw3,cw5,cw2,cw7])
def s1026 : SearchState := (0,0xfc0ffffff03f000db6db6db6db6db6d,[cw147,cw43,cw6,cw8,cw1,cw3,cw5,cw2,cw7])
def s1027 : SearchState := (0,0xfc00000000000000000000000000,[cw75,cw43,cw7,cw8,cw1,cw3,cw5,cw2,cw6])
def s1028 : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw43,cw7,cw8,cw1,cw3,cw5,cw2,cw6])
def s1029 : SearchState := (1,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw43,cw3,cw5,cw2,cw6,cw7])
def s1030 : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw8,cw1,cw43,cw3,cw5,cw2,cw6,cw7])
def s1031 : SearchState := (2,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw43,cw1,cw3,cw2,cw6,cw7])
def s1032 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw43,cw1,cw3,cw2,cw6,cw7])
def s1033 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw43,cw1,cw3,cw2,cw6,cw7])
def s1034 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw5,cw43,cw1,cw3,cw2,cw6,cw7])
def s1035 : SearchState := (1,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw43,cw1,cw3,cw5,cw6,cw7])
def s1036 : SearchState := (0,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw8,cw2,cw43,cw1,cw3,cw5,cw6,cw7])
def s1037 : SearchState := (1,0xfc003f03f03f000db6db6db6db6db6d,[cw154,cw6,cw43,cw1,cw3,cw5,cw2,cw7])
def s1038 : SearchState := (0,0xfc003f03f03f000db6db6db6db6db6d,[cw154,cw8,cw6,cw43,cw1,cw3,cw5,cw2,cw7])
def s1039 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw43,cw8,cw5,cw2,cw6,cw7])
def s1040 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw43,cw8,cw5,cw2,cw6,cw7])
def s1041 : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw43,cw8,cw3,cw2,cw6,cw7])
def s1042 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw43,cw8,cw3,cw5,cw6,cw7])
def s1043 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw43,cw8,cw3,cw5,cw6,cw7])
def s1044 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw43,cw8,cw3,cw5,cw2,cw7])
def s1045 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw43,cw8,cw3,cw5,cw2,cw7])
def s1046 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw43,cw8,cw3,cw5,cw2,cw7])
def s1047 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw43,cw8,cw3,cw5,cw2,cw7])
def s1048 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw43,cw8,cw3,cw5,cw2,cw6])
def s1049 : SearchState := (0,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw3,cw5,cw43,cw8,cw1,cw2,cw6,cw7])
def s1050 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw43,cw8,cw1,cw5,cw6,cw7])
def s1051 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw43,cw8,cw1,cw5,cw6,cw7])
def s1052 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw43,cw8,cw1,cw5,cw6,cw7])
def s1053 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw43,cw8,cw1,cw5,cw6,cw7])
def s1054 : SearchState := (2,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw43,cw8,cw1,cw5,cw2,cw7])
def s1055 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw43,cw8,cw1,cw5,cw2,cw7])
def s1056 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw43,cw8,cw1,cw5,cw2,cw7])
def s1057 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw6,cw43,cw8,cw1,cw5,cw2,cw7])
def s1058 : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw5,cw2,cw43,cw8,cw1,cw3,cw6,cw7])
def s1059 : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw43,cw8,cw1,cw3,cw6,cw7])
def s1060 : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw5,cw6,cw43,cw8,cw1,cw3,cw2,cw7])
def s1061 : SearchState := (0,0xfff03f0000000005d75d75d75d75d75,[cw90,cw5,cw6,cw43,cw8,cw1,cw3,cw2,cw7])
def s1062 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw43,cw8,cw1,cw3,cw2,cw6])
def s1063 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw43,cw8,cw1,cw3,cw2,cw6])
def s1064 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw43,cw8,cw1,cw3,cw5,cw7])
def s1065 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw43,cw8,cw1,cw3,cw5,cw7])
def s1066 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw43,cw8,cw1,cw3,cw5,cw6])
def s1067 : SearchState := (0,0xfc0fff000fc0fc05555555555555555,[cw91,cw6,cw7,cw43,cw8,cw1,cw3,cw5,cw2])
def s1068 : SearchState := (1,0x3f0000000000000000000000000000,[cw57,cw5,cw2,cw1,cw3,cw4,cw6,cw7,cw8])
def s1069 : SearchState := (1,0xf03f00000003ffff1041041041041041,[cw155,cw5,cw2,cw3,cw4,cw6,cw7,cw8])
def s1070 : SearchState := (0,0xf03f00000003ffff1041041041041041,[cw155,cw57,cw5,cw2,cw3,cw4,cw6,cw7,cw8])
def s1071 : SearchState := (0,0xf03f00000003ffff1041041041041041,[cw155,cw1,cw5,cw2,cw3,cw4,cw6,cw7,cw8])
def s1072 : SearchState := (1,0x3f00003ffc00006186186186186186,[cw156,cw5,cw2,cw1,cw4,cw6,cw7,cw8])
def s1073 : SearchState := (0,0x3f00003ffc00006186186186186186,[cw156,cw57,cw5,cw2,cw1,cw4,cw6,cw7,cw8])
def s1074 : SearchState := (0,0x3f00003ffc00006186186186186186,[cw156,cw3,cw5,cw2,cw1,cw4,cw6,cw7,cw8])
def s1075 : SearchState := (1,0x3fffffc00000008208208208208208,[cw157,cw5,cw2,cw1,cw3,cw6,cw7,cw8])
def s1076 : SearchState := (0,0x3fffffc00000008208208208208208,[cw157,cw57,cw5,cw2,cw1,cw3,cw6,cw7,cw8])
def s1077 : SearchState := (0,0x3fffffc00000008208208208208208,[cw157,cw4,cw5,cw2,cw1,cw3,cw6,cw7,cw8])
def s1078 : SearchState := (1,0xfff03f0000000005145145145145145,[cw158,cw5,cw2,cw1,cw3,cw4,cw7,cw8])
def s1079 : SearchState := (0,0xfff03f0000000005145145145145145,[cw158,cw57,cw5,cw2,cw1,cw3,cw4,cw7,cw8])
def s1080 : SearchState := (0,0xfff03f0000000005145145145145145,[cw158,cw6,cw5,cw2,cw1,cw3,cw4,cw7,cw8])
def s1081 : SearchState := (1,0x3ffc0000fc0fc00410410410410410,[cw159,cw5,cw2,cw1,cw3,cw4,cw6,cw8])
def s1082 : SearchState := (0,0x3ffc0000fc0fc00410410410410410,[cw159,cw57,cw5,cw2,cw1,cw3,cw4,cw6,cw8])
def s1083 : SearchState := (0,0x3ffc0000fc0fc00410410410410410,[cw159,cw7,cw5,cw2,cw1,cw3,cw4,cw6,cw8])
def s1084 : SearchState := (1,0x3f00003f03f0008a28a28a28a28a28,[cw160,cw5,cw2,cw1,cw3,cw4,cw6,cw7])
def s1085 : SearchState := (0,0x3f00003f03f0008a28a28a28a28a28,[cw160,cw57,cw5,cw2,cw1,cw3,cw4,cw6,cw7])
def s1086 : SearchState := (0,0x3f00003f03f0008a28a28a28a28a28,[cw160,cw8,cw5,cw2,cw1,cw3,cw4,cw6,cw7])
def s1087 : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw57,cw1,cw3,cw4,cw6,cw7,cw8])
def s1088 : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw57,cw1,cw3,cw4,cw6,cw7,cw8])
def s1089 : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw2,cw57,cw1,cw3,cw4,cw6,cw7,cw8])
def s1090 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw57,cw2,cw1,cw3,cw6,cw7,cw8])
def s1091 : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw6,cw57,cw2,cw1,cw3,cw4,cw7,cw8])
def s1092 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw57,cw2,cw1,cw3,cw4,cw6,cw8])
def s1093 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw57,cw2,cw1,cw3,cw4,cw6,cw8])
def s1094 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw57,cw2,cw1,cw3,cw4,cw6,cw8])
def s1095 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw57,cw2,cw1,cw3,cw4,cw6,cw7])
def s1096 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw57,cw2,cw1,cw3,cw4,cw6,cw7])
def s1097 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw57,cw2,cw1,cw3,cw4,cw6,cw7])
def s1098 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw57,cw5,cw1,cw4,cw6,cw7,cw8])
def s1099 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw57,cw5,cw1,cw4,cw6,cw7,cw8])
def s1100 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw57,cw5,cw1,cw4,cw6,cw7,cw8])
def s1101 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw57,cw5,cw1,cw3,cw4,cw7,cw8])
def s1102 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw7,cw57,cw5,cw1,cw3,cw4,cw6,cw8])
def s1103 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw57,cw5,cw2,cw4,cw6,cw7,cw8])
def s1104 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw57,cw5,cw2,cw3,cw4,cw7,cw8])
def s1105 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw57,cw5,cw2,cw3,cw4,cw7,cw8])
def s1106 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw57,cw5,cw2,cw3,cw4,cw7,cw8])
def s1107 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw57,cw5,cw2,cw1,cw4,cw7,cw8])
def s1108 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw57,cw5,cw2,cw1,cw4,cw7,cw8])
def s1109 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw57,cw5,cw2,cw1,cw4,cw7,cw8])
def s1110 : SearchState := (1,0xfc00000000000000000000000000000,[cw24,cw5,cw6,cw1,cw3,cw4,cw2,cw7,cw8])
def s1111 : SearchState := (1,0xffc000000003ffff1041041041041041,[cw161,cw5,cw6,cw3,cw4,cw2,cw7,cw8])
def s1112 : SearchState := (0,0xffc000000003ffff1041041041041041,[cw161,cw24,cw5,cw6,cw3,cw4,cw2,cw7,cw8])
def s1113 : SearchState := (0,0xffc000000003ffff1041041041041041,[cw161,cw1,cw5,cw6,cw3,cw4,cw2,cw7,cw8])
def s1114 : SearchState := (1,0xfc000003ffc00006186186186186186,[cw162,cw5,cw6,cw1,cw4,cw2,cw7,cw8])
def s1115 : SearchState := (0,0xfc000003ffc00006186186186186186,[cw162,cw24,cw5,cw6,cw1,cw4,cw2,cw7,cw8])
def s1116 : SearchState := (0,0xfc000003ffc00006186186186186186,[cw162,cw3,cw5,cw6,cw1,cw4,cw2,cw7,cw8])
def s1117 : SearchState := (1,0xfc0ffffc00000008208208208208208,[cw163,cw5,cw6,cw1,cw3,cw2,cw7,cw8])
def s1118 : SearchState := (0,0xfc0ffffc00000008208208208208208,[cw163,cw24,cw5,cw6,cw1,cw3,cw2,cw7,cw8])
def s1119 : SearchState := (0,0xfc0ffffc00000008208208208208208,[cw163,cw4,cw5,cw6,cw1,cw3,cw2,cw7,cw8])
def s1120 : SearchState := (1,0xffff000fc000003f2082082082082082,[cw164,cw5,cw6,cw1,cw3,cw4,cw7,cw8])
def s1121 : SearchState := (0,0xffff000fc000003f2082082082082082,[cw164,cw24,cw5,cw6,cw1,cw3,cw4,cw7,cw8])
def s1122 : SearchState := (0,0xffff000fc000003f2082082082082082,[cw164,cw2,cw5,cw6,cw1,cw3,cw4,cw7,cw8])
def s1123 : SearchState := (1,0xfc0fc0000fc0fc00410410410410410,[cw165,cw5,cw6,cw1,cw3,cw4,cw2,cw8])
def s1124 : SearchState := (0,0xfc0fc0000fc0fc00410410410410410,[cw165,cw24,cw5,cw6,cw1,cw3,cw4,cw2,cw8])
def s1125 : SearchState := (0,0xfc0fc0000fc0fc00410410410410410,[cw165,cw7,cw5,cw6,cw1,cw3,cw4,cw2,cw8])
def s1126 : SearchState := (1,0xfc000003f03f0008a28a28a28a28a28,[cw166,cw5,cw6,cw1,cw3,cw4,cw2,cw7])
def s1127 : SearchState := (0,0xfc000003f03f0008a28a28a28a28a28,[cw166,cw24,cw5,cw6,cw1,cw3,cw4,cw2,cw7])
def s1128 : SearchState := (0,0xfc000003f03f0008a28a28a28a28a28,[cw166,cw8,cw5,cw6,cw1,cw3,cw4,cw2,cw7])
def s1129 : SearchState := (1,0xfff03f0000000005d75d75d75d75d75,[cw90,cw24,cw1,cw3,cw4,cw2,cw7,cw8])
def s1130 : SearchState := (0,0xfff03f0000000005d75d75d75d75d75,[cw90,cw5,cw24,cw1,cw3,cw4,cw2,cw7,cw8])
def s1131 : SearchState := (0,0xfff03f0000000005d75d75d75d75d75,[cw90,cw6,cw24,cw1,cw3,cw4,cw2,cw7,cw8])
def s1132 : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw24,cw6,cw3,cw4,cw2,cw7,cw8])
def s1133 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw24,cw6,cw1,cw3,cw2,cw7,cw8])
def s1134 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw24,cw6,cw1,cw3,cw4,cw2,cw8])
def s1135 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw24,cw6,cw1,cw3,cw4,cw2,cw8])
def s1136 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw24,cw6,cw1,cw3,cw4,cw2,cw8])
def s1137 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw24,cw6,cw1,cw3,cw4,cw2,cw7])
def s1138 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw24,cw6,cw1,cw3,cw4,cw2,cw7])
def s1139 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw24,cw6,cw1,cw3,cw4,cw2,cw7])
def s1140 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw24,cw5,cw3,cw4,cw2,cw7,cw8])
def s1141 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw24,cw5,cw3,cw4,cw2,cw7,cw8])
def s1142 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw24,cw5,cw3,cw4,cw2,cw7,cw8])
def s1143 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw24,cw5,cw1,cw4,cw2,cw7,cw8])
def s1144 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw24,cw5,cw1,cw4,cw2,cw7,cw8])
def s1145 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw24,cw5,cw1,cw4,cw2,cw7,cw8])
def s1146 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw24,cw5,cw1,cw3,cw4,cw7,cw8])
def s1147 : SearchState := (0,0xfc0fff000fc0fc05555555555555555,[cw91,cw7,cw24,cw5,cw1,cw3,cw4,cw2,cw8])
def s1148 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw24,cw5,cw6,cw4,cw2,cw7,cw8])
def s1149 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw24,cw5,cw6,cw1,cw4,cw7,cw8])
def s1150 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw24,cw5,cw6,cw1,cw4,cw7,cw8])
def s1151 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw24,cw5,cw6,cw1,cw4,cw7,cw8])
def s1152 : SearchState := (3,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw1,cw3,cw4,cw2,cw6,cw8])
def s1153 : SearchState := (1,0xfc00000000000000000,[cw27,cw39,cw1,cw3,cw4,cw2,cw6,cw8])
def s1154 : SearchState := (1,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw39,cw1,cw3,cw4,cw2,cw6,cw8])
def s1155 : SearchState := (1,0xfc00000000000000000000,[cw60,cw39,cw3,cw1,cw4,cw2,cw6,cw8])
def s1156 : SearchState := (1,0xffffc003ffc0fc06db6db6db6db6db6,[cw152,cw39,cw3,cw1,cw4,cw2,cw6,cw8])
def s1157 : SearchState := (1,0xfc00000000000000000000000000,[cw75,cw39,cw4,cw1,cw3,cw2,cw6,cw8])
def s1158 : SearchState := (1,0xf000fc000003ffff1041041041041041,[cw127,cw39,cw4,cw3,cw2,cw6,cw8])
def s1159 : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw75,cw39,cw4,cw3,cw2,cw6,cw8])
def s1160 : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw1,cw39,cw4,cw3,cw2,cw6,cw8])
def s1161 : SearchState := (1,0xfc003ffc00006186186186186186,[cw128,cw39,cw4,cw1,cw2,cw6,cw8])
def s1162 : SearchState := (0,0xfc003ffc00006186186186186186,[cw128,cw75,cw39,cw4,cw1,cw2,cw6,cw8])
def s1163 : SearchState := (0,0xfc003ffc00006186186186186186,[cw128,cw3,cw39,cw4,cw1,cw2,cw6,cw8])
def s1164 : SearchState := (1,0xf03ffc0fc000003f2082082082082082,[cw134,cw39,cw4,cw1,cw3,cw6,cw8])
def s1165 : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw75,cw39,cw4,cw1,cw3,cw6,cw8])
def s1166 : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw2,cw39,cw4,cw1,cw3,cw6,cw8])
def s1167 : SearchState := (1,0xfc0fff0000000005145145145145145,[cw135,cw39,cw4,cw1,cw3,cw2,cw8])
def s1168 : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw75,cw39,cw4,cw1,cw3,cw2,cw8])
def s1169 : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw6,cw39,cw4,cw1,cw3,cw2,cw8])
def s1170 : SearchState := (1,0xfc003f03f0008a28a28a28a28a28,[cw136,cw39,cw4,cw1,cw3,cw2,cw6])
def s1171 : SearchState := (0,0xfc003f03f0008a28a28a28a28a28,[cw136,cw75,cw39,cw4,cw1,cw3,cw2,cw6])
def s1172 : SearchState := (0,0xfc003f03f0008a28a28a28a28a28,[cw136,cw8,cw39,cw4,cw1,cw3,cw2,cw6])
def s1173 : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw39,cw75,cw1,cw3,cw2,cw6,cw8])
def s1174 : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw4,cw75,cw1,cw3,cw2,cw6,cw8])
def s1175 : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw75,cw4,cw1,cw3,cw2,cw6])
def s1176 : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw8,cw75,cw4,cw1,cw3,cw2,cw6])
def s1177 : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw75,cw39,cw1,cw3,cw2,cw6])
def s1178 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw75,cw39,cw1,cw3,cw2,cw6])
def s1179 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw75,cw39,cw1,cw3,cw2,cw6])
def s1180 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw75,cw39,cw4,cw2,cw6,cw8])
def s1181 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw75,cw39,cw4,cw3,cw2,cw8])
def s1182 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw75,cw39,cw4,cw3,cw2,cw8])
def s1183 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw75,cw39,cw4,cw3,cw2,cw8])
def s1184 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw75,cw39,cw4,cw1,cw6,cw8])
def s1185 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw75,cw39,cw4,cw1,cw6,cw8])
def s1186 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw75,cw39,cw4,cw1,cw6,cw8])
def s1187 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw75,cw39,cw4,cw1,cw2,cw8])
def s1188 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw75,cw39,cw4,cw1,cw2,cw8])
def s1189 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw75,cw39,cw4,cw1,cw2,cw8])
def s1190 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw75,cw39,cw4,cw1,cw3,cw8])
def s1191 : SearchState := (1,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw39,cw4,cw1,cw3,cw2,cw6,cw8])
def s1192 : SearchState := (1,0x3f0000000000000000000000000000,[cw57,cw39,cw2,cw1,cw3,cw4,cw6,cw8])
def s1193 : SearchState := (1,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw39,cw2,cw1,cw3,cw4,cw6,cw8])
def s1194 : SearchState := (1,0xfc00000000000000000000000000000,[cw24,cw39,cw6,cw1,cw3,cw4,cw2,cw8])
def s1195 : SearchState := (1,0xffffff000fc0fc05d75d75d75d75d75,[cw153,cw39,cw6,cw1,cw3,cw4,cw2,cw8])
def s1196 : SearchState := (1,0x820820820820820,[cw78,cw39,cw8,cw1,cw3,cw4,cw2,cw6])
def s1197 : SearchState := (2,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw1,cw3,cw4,cw2,cw6])
def s1198 : SearchState := (0,0x3ffc00000000000000000,[cw167,cw79,cw1,cw39,cw3,cw4,cw2,cw6])
def s1199 : SearchState := (0,0xfffffc003fffffff9e79e79e79e79e79,[cw168,cw79,cw1,cw39,cw3,cw4,cw2,cw6])
def s1200 : SearchState := (1,0x3ffc00000000000000000000,[cw138,cw79,cw39,cw1,cw4,cw2,cw6])
def s1201 : SearchState := (0,0x3ffc00000000000000000000,[cw138,cw79,cw3,cw39,cw1,cw4,cw2,cw6])
def s1202 : SearchState := (0,0xffffc003fffffc0efbefbefbefbefbe,[cw169,cw79,cw3,cw39,cw1,cw4,cw2,cw6])
def s1203 : SearchState := (0,0xfc00000000008208208208208208,[cw170,cw79,cw4,cw39,cw1,cw3,cw2,cw6])
def s1204 : SearchState := (1,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw4,cw39,cw1,cw3,cw2,cw6])
def s1205 : SearchState := (0,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw79,cw4,cw39,cw1,cw3,cw2,cw6])
def s1206 : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw79,cw2,cw39,cw1,cw3,cw4,cw6])
def s1207 : SearchState := (0,0xfffffc0fffffffffaebaebaebaebaeba,[cw171,cw79,cw2,cw39,cw1,cw3,cw4,cw6])
def s1208 : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw79,cw6,cw39,cw1,cw3,cw4,cw2])
def s1209 : SearchState := (0,0xffffff03fffffc0df7df7df7df7df7d,[cw172,cw79,cw6,cw39,cw1,cw3,cw4,cw2])
def s1210 : SearchState := (1,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw1,cw79,cw3,cw4,cw2,cw6])
def s1211 : SearchState := (0,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw39,cw1,cw79,cw3,cw4,cw2,cw6])
def s1212 : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw39,cw4,cw79,cw1,cw3,cw2,cw6])
def s1213 : SearchState := (1,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw2,cw79,cw1,cw3,cw4,cw6])
def s1214 : SearchState := (0,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw39,cw2,cw79,cw1,cw3,cw4,cw6])
def s1215 : SearchState := (1,0xffffff000fc0fc05d75d75d75d75d75,[cw153,cw6,cw79,cw1,cw3,cw4,cw2])
def s1216 : SearchState := (0,0xffffff000fc0fc05d75d75d75d75d75,[cw153,cw39,cw6,cw79,cw1,cw3,cw4,cw2])
def s1217 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw79,cw39,cw4,cw2,cw6])
def s1218 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw79,cw39,cw4,cw2,cw6])
def s1219 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw79,cw39,cw3,cw2,cw6])
def s1220 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw79,cw39,cw3,cw4,cw6])
def s1221 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw79,cw39,cw3,cw4,cw6])
def s1222 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw79,cw39,cw3,cw4,cw2])
def s1223 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw79,cw39,cw3,cw4,cw2])
def s1224 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw79,cw39,cw3,cw4,cw2])
def s1225 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw79,cw39,cw3,cw4,cw2])
def s1226 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw79,cw39,cw1,cw4,cw6])
def s1227 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw79,cw39,cw1,cw4,cw6])
def s1228 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw79,cw39,cw1,cw4,cw6])
def s1229 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw79,cw39,cw1,cw4,cw6])
def s1230 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw79,cw39,cw1,cw3,cw6])
def s1231 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw79,cw39,cw1,cw3,cw4])
def s1232 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw79,cw39,cw1,cw3,cw4])
def s1233 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw8,cw1,cw3,cw4,cw2,cw6])
def s1234 : SearchState := (2,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw39,cw4,cw2,cw6,cw8])
def s1235 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw39,cw4,cw2,cw6,cw8])
def s1236 : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw39,cw3,cw2,cw6,cw8])
def s1237 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw39,cw3,cw4,cw6,cw8])
def s1238 : SearchState := (1,0xfffffc0000fc0fff0c30c30c30c30c30,[cw173,cw1,cw2,cw3,cw4,cw6,cw8])
def s1239 : SearchState := (0,0xfffffc0000fc0fff0c30c30c30c30c30,[cw173,cw0,cw1,cw2,cw3,cw4,cw6,cw8])
def s1240 : SearchState := (0,0xfffffc0000fc0fff0c30c30c30c30c30,[cw173,cw39,cw1,cw2,cw3,cw4,cw6,cw8])
def s1241 : SearchState := (1,0xf00000003ffc003f6186186186186186,[cw9,cw1,cw2,cw39,cw4,cw6,cw8])
def s1242 : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw0,cw1,cw2,cw39,cw4,cw6,cw8])
def s1243 : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw3,cw1,cw2,cw39,cw4,cw6,cw8])
def s1244 : SearchState := (1,0xf000ffffc000003f8208208208208208,[cw10,cw1,cw2,cw39,cw3,cw6,cw8])
def s1245 : SearchState := (0,0xf000ffffc000003f8208208208208208,[cw10,cw0,cw1,cw2,cw39,cw3,cw6,cw8])
def s1246 : SearchState := (0,0xf000ffffc000003f8208208208208208,[cw10,cw4,cw1,cw2,cw39,cw3,cw6,cw8])
def s1247 : SearchState := (1,0xffc003f00000003f5145145145145145,[cw12,cw1,cw2,cw39,cw3,cw4,cw8])
def s1248 : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw0,cw1,cw2,cw39,cw3,cw4,cw8])
def s1249 : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw6,cw1,cw2,cw39,cw3,cw4,cw8])
def s1250 : SearchState := (1,0xf00000003f03f03f8a28a28a28a28a28,[cw14,cw1,cw2,cw39,cw3,cw4,cw6])
def s1251 : SearchState := (0,0xf00000003f03f03f8a28a28a28a28a28,[cw14,cw0,cw1,cw2,cw39,cw3,cw4,cw6])
def s1252 : SearchState := (0,0xf00000003f03f03f8a28a28a28a28a28,[cw14,cw8,cw1,cw2,cw39,cw3,cw4,cw6])
def s1253 : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw0,cw39,cw3,cw4,cw6,cw8])
def s1254 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw0,cw39,cw3,cw4,cw6,cw8])
def s1255 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw2,cw0,cw39,cw3,cw4,cw6,cw8])
def s1256 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw0,cw2,cw39,cw4,cw6,cw8])
def s1257 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw0,cw2,cw39,cw4,cw6,cw8])
def s1258 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw3,cw0,cw2,cw39,cw4,cw6,cw8])
def s1259 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw0,cw2,cw39,cw3,cw4,cw8])
def s1260 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw0,cw2,cw39,cw3,cw4,cw8])
def s1261 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw0,cw2,cw39,cw3,cw4,cw8])
def s1262 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw0,cw1,cw39,cw4,cw6,cw8])
def s1263 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw0,cw1,cw39,cw4,cw6,cw8])
def s1264 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw0,cw1,cw39,cw4,cw6,cw8])
def s1265 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw0,cw1,cw39,cw3,cw4,cw8])
def s1266 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw0,cw1,cw39,cw3,cw4,cw8])
def s1267 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw6,cw0,cw1,cw39,cw3,cw4,cw8])
def s1268 : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw39,cw3,cw4,cw6,cw8])
def s1269 : SearchState := (3,0xffc003f00003ffff5145145145145145,[cw17,cw39,cw3,cw4,cw2,cw8])
def s1270 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw39,cw3,cw4,cw2,cw8])
def s1271 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw39,cw3,cw4,cw2,cw8])
def s1272 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw39,cw3,cw4,cw2,cw8])
def s1273 : SearchState := (1,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw39,cw3,cw4,cw2,cw6])
def s1274 : SearchState := (3,0xf03f000ffffc003f6186186186186186,[cw18,cw39,cw1,cw4,cw6,cw8])
def s1275 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw39,cw1,cw4,cw6,cw8])
def s1276 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw39,cw1,cw4,cw6,cw8])
def s1277 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw39,cw1,cw4,cw6,cw8])
def s1278 : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw39,cw1,cw3,cw6,cw8])
def s1279 : SearchState := (2,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw39,cw1,cw3,cw4,cw8])
def s1280 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw39,cw1,cw3,cw4,cw8])
def s1281 : SearchState := (1,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw39,cw1,cw3,cw4,cw6])
def s1282 : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw1,cw3,cw4,cw2,cw6,cw8])
def s1283 : SearchState := (0,0xfc00000000000000000,[cw27,cw39,cw1,cw5,cw3,cw4,cw2,cw6,cw8])
def s1284 : SearchState := (0,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw39,cw1,cw5,cw3,cw4,cw2,cw6,cw8])
def s1285 : SearchState := (0,0xfc00000000000000000000,[cw60,cw39,cw3,cw5,cw1,cw4,cw2,cw6,cw8])
def s1286 : SearchState := (0,0xffffc003ffc0fc06db6db6db6db6db6,[cw152,cw39,cw3,cw5,cw1,cw4,cw2,cw6,cw8])
def s1287 : SearchState := (0,0xfc00000000000000000000000000,[cw75,cw39,cw4,cw5,cw1,cw3,cw2,cw6,cw8])
def s1288 : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw39,cw4,cw5,cw1,cw3,cw2,cw6,cw8])
def s1289 : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw39,cw2,cw5,cw1,cw3,cw4,cw6,cw8])
def s1290 : SearchState := (0,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw39,cw2,cw5,cw1,cw3,cw4,cw6,cw8])
def s1291 : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw39,cw6,cw5,cw1,cw3,cw4,cw2,cw8])
def s1292 : SearchState := (0,0xffffff000fc0fc05d75d75d75d75d75,[cw153,cw39,cw6,cw5,cw1,cw3,cw4,cw2,cw8])
def s1293 : SearchState := (0,0x820820820820820,[cw78,cw39,cw8,cw5,cw1,cw3,cw4,cw2,cw6])
def s1294 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw5,cw1,cw3,cw4,cw2,cw6])
def s1295 : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw8,cw5,cw1,cw3,cw4,cw2,cw6])
def s1296 : SearchState := (1,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw39,cw3,cw4,cw2,cw6,cw8])
def s1297 : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw5,cw1,cw39,cw3,cw4,cw2,cw6,cw8])
def s1298 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw39,cw1,cw3,cw2,cw6,cw8])
def s1299 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw5,cw4,cw39,cw1,cw3,cw2,cw6,cw8])
def s1300 : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw2,cw39,cw1,cw3,cw4,cw6,cw8])
def s1301 : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw39,cw1,cw3,cw4,cw6,cw8])
def s1302 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw39,cw5,cw4,cw2,cw6,cw8])
def s1303 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw39,cw5,cw4,cw2,cw6,cw8])
def s1304 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw39,cw5,cw3,cw2,cw6,cw8])
def s1305 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw39,cw5,cw3,cw4,cw6,cw8])
def s1306 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw39,cw5,cw3,cw4,cw6,cw8])
def s1307 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw39,cw5,cw3,cw4,cw2,cw8])
def s1308 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw39,cw5,cw3,cw4,cw2,cw8])
def s1309 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw39,cw5,cw3,cw4,cw2,cw8])
def s1310 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw39,cw5,cw3,cw4,cw2,cw8])
def s1311 : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw39,cw5,cw3,cw4,cw2,cw6])
def s1312 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw39,cw5,cw1,cw4,cw6,cw8])
def s1313 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw39,cw5,cw1,cw4,cw6,cw8])
def s1314 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw39,cw5,cw1,cw4,cw6,cw8])
def s1315 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw39,cw5,cw1,cw4,cw6,cw8])
def s1316 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw39,cw5,cw1,cw3,cw6,cw8])
def s1317 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw39,cw5,cw1,cw3,cw4,cw8])
def s1318 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw39,cw5,cw1,cw3,cw4,cw8])
def s1319 : SearchState := (0,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw39,cw5,cw1,cw3,cw4,cw6])
def s1320 : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw1,cw3,cw4,cw2,cw6,cw8])
def s1321 : SearchState := (0,0xfc00000000000000000,[cw27,cw39,cw1,cw7,cw3,cw4,cw2,cw6,cw8])
def s1322 : SearchState := (0,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw39,cw1,cw7,cw3,cw4,cw2,cw6,cw8])
def s1323 : SearchState := (0,0xfc00000000000000000000,[cw60,cw39,cw3,cw7,cw1,cw4,cw2,cw6,cw8])
def s1324 : SearchState := (0,0xffffc003ffc0fc06db6db6db6db6db6,[cw152,cw39,cw3,cw7,cw1,cw4,cw2,cw6,cw8])
def s1325 : SearchState := (0,0xfc00000000000000000000000000,[cw75,cw39,cw4,cw7,cw1,cw3,cw2,cw6,cw8])
def s1326 : SearchState := (1,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw4,cw7,cw1,cw3,cw2,cw6,cw8])
def s1327 : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw39,cw4,cw7,cw1,cw3,cw2,cw6,cw8])
def s1328 : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw39,cw2,cw7,cw1,cw3,cw4,cw6,cw8])
def s1329 : SearchState := (0,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw39,cw2,cw7,cw1,cw3,cw4,cw6,cw8])
def s1330 : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw39,cw6,cw7,cw1,cw3,cw4,cw2,cw8])
def s1331 : SearchState := (0,0xffffff000fc0fc05d75d75d75d75d75,[cw153,cw39,cw6,cw7,cw1,cw3,cw4,cw2,cw8])
def s1332 : SearchState := (0,0x820820820820820,[cw78,cw39,cw8,cw7,cw1,cw3,cw4,cw2,cw6])
def s1333 : SearchState := (2,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw7,cw1,cw3,cw4,cw2,cw6])
def s1334 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw7,cw1,cw3,cw4,cw2,cw6])
def s1335 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw8,cw7,cw1,cw3,cw4,cw2,cw6])
def s1336 : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw8,cw7,cw1,cw3,cw4,cw2,cw6])
def s1337 : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw39,cw3,cw4,cw2,cw6,cw8])
def s1338 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw7,cw1,cw39,cw3,cw4,cw2,cw6,cw8])
def s1339 : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw39,cw1,cw3,cw4,cw6,cw8])
def s1340 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw7,cw2,cw39,cw1,cw3,cw4,cw6,cw8])
def s1341 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw39,cw7,cw4,cw2,cw6,cw8])
def s1342 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw39,cw7,cw4,cw2,cw6,cw8])
def s1343 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw39,cw7,cw3,cw2,cw6,cw8])
def s1344 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw39,cw7,cw3,cw4,cw6,cw8])
def s1345 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw39,cw7,cw3,cw4,cw6,cw8])
def s1346 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw39,cw7,cw3,cw4,cw2,cw8])
def s1347 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw39,cw7,cw3,cw4,cw2,cw8])
def s1348 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw39,cw7,cw3,cw4,cw2,cw8])
def s1349 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw39,cw7,cw3,cw4,cw2,cw8])
def s1350 : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw39,cw7,cw3,cw4,cw2,cw6])
def s1351 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw39,cw7,cw1,cw4,cw6,cw8])
def s1352 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw39,cw7,cw1,cw4,cw6,cw8])
def s1353 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw39,cw7,cw1,cw4,cw6,cw8])
def s1354 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw39,cw7,cw1,cw4,cw6,cw8])
def s1355 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw39,cw7,cw1,cw3,cw6,cw8])
def s1356 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw39,cw7,cw1,cw3,cw4,cw8])
def s1357 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw39,cw7,cw1,cw3,cw4,cw8])
def s1358 : SearchState := (0,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw39,cw7,cw1,cw3,cw4,cw6])
def s1359 : SearchState := (3,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw1,cw3,cw4,cw2,cw6,cw7])
def s1360 : SearchState := (1,0x3f0000000000000000000,[cw29,cw44,cw1,cw3,cw4,cw2,cw6,cw7])
def s1361 : SearchState := (1,0xffff00003f03ffff9e79e79e79e79e79,[cw83,cw44,cw1,cw3,cw4,cw2,cw6,cw7])
def s1362 : SearchState := (1,0x3f0000000000000000000000,[cw53,cw44,cw3,cw1,cw4,cw2,cw6,cw7])
def s1363 : SearchState := (1,0xfff00003ffff000efbefbefbefbefbe,[cw174,cw44,cw3,cw1,cw4,cw2,cw6,cw7])
def s1364 : SearchState := (1,0x8208208208208208,[cw84,cw44,cw4,cw1,cw3,cw2,cw6,cw7])
def s1365 : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw44,cw4,cw1,cw3,cw2,cw6,cw7])
def s1366 : SearchState := (1,0x3f0000000000000000000000000000,[cw57,cw44,cw2,cw1,cw3,cw4,cw6,cw7])
def s1367 : SearchState := (1,0xffff000fff03f03faebaebaebaebaeba,[cw86,cw44,cw2,cw1,cw3,cw4,cw6,cw7])
def s1368 : SearchState := (1,0xfc00000000000000000000000000000,[cw24,cw44,cw6,cw1,cw3,cw4,cw2,cw7])
def s1369 : SearchState := (1,0xfff03f03f03f000df7df7df7df7df7d,[cw175,cw44,cw6,cw1,cw3,cw4,cw2,cw7])
def s1370 : SearchState := (1,0x410410410410410,[cw87,cw44,cw7,cw1,cw3,cw4,cw2,cw6])
def s1371 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw44,cw7,cw1,cw3,cw4,cw2,cw6])
def s1372 : SearchState := (2,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw44,cw4,cw2,cw6,cw7])
def s1373 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw44,cw4,cw2,cw6,cw7])
def s1374 : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw44,cw3,cw2,cw6,cw7])
def s1375 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw44,cw3,cw4,cw6,cw7])
def s1376 : SearchState := (1,0xffff00003f03f03f8e38e38e38e38e38,[cw176,cw1,cw2,cw3,cw4,cw6,cw7])
def s1377 : SearchState := (0,0xffff00003f03f03f8e38e38e38e38e38,[cw176,cw0,cw1,cw2,cw3,cw4,cw6,cw7])
def s1378 : SearchState := (0,0xffff00003f03f03f8e38e38e38e38e38,[cw176,cw44,cw1,cw2,cw3,cw4,cw6,cw7])
def s1379 : SearchState := (1,0xf00000003ffc003f6186186186186186,[cw9,cw1,cw2,cw44,cw4,cw6,cw7])
def s1380 : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw0,cw1,cw2,cw44,cw4,cw6,cw7])
def s1381 : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw3,cw1,cw2,cw44,cw4,cw6,cw7])
def s1382 : SearchState := (1,0xf000ffffc000003f8208208208208208,[cw10,cw1,cw2,cw44,cw3,cw6,cw7])
def s1383 : SearchState := (0,0xf000ffffc000003f8208208208208208,[cw10,cw0,cw1,cw2,cw44,cw3,cw6,cw7])
def s1384 : SearchState := (0,0xf000ffffc000003f8208208208208208,[cw10,cw4,cw1,cw2,cw44,cw3,cw6,cw7])
def s1385 : SearchState := (1,0xffc003f00000003f5145145145145145,[cw12,cw1,cw2,cw44,cw3,cw4,cw7])
def s1386 : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw0,cw1,cw2,cw44,cw3,cw4,cw7])
def s1387 : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw6,cw1,cw2,cw44,cw3,cw4,cw7])
def s1388 : SearchState := (1,0xf000fc0000fc0fff0410410410410410,[cw13,cw1,cw2,cw44,cw3,cw4,cw6])
def s1389 : SearchState := (0,0xf000fc0000fc0fff0410410410410410,[cw13,cw0,cw1,cw2,cw44,cw3,cw4,cw6])
def s1390 : SearchState := (0,0xf000fc0000fc0fff0410410410410410,[cw13,cw7,cw1,cw2,cw44,cw3,cw4,cw6])
def s1391 : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw0,cw44,cw3,cw4,cw6,cw7])
def s1392 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw0,cw44,cw3,cw4,cw6,cw7])
def s1393 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw2,cw0,cw44,cw3,cw4,cw6,cw7])
def s1394 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw0,cw2,cw44,cw4,cw6,cw7])
def s1395 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw0,cw2,cw44,cw4,cw6,cw7])
def s1396 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw3,cw0,cw2,cw44,cw4,cw6,cw7])
def s1397 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw0,cw2,cw44,cw3,cw4,cw7])
def s1398 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw0,cw2,cw44,cw3,cw4,cw7])
def s1399 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw0,cw2,cw44,cw3,cw4,cw7])
def s1400 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw0,cw1,cw44,cw4,cw6,cw7])
def s1401 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw0,cw1,cw44,cw4,cw6,cw7])
def s1402 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw0,cw1,cw44,cw4,cw6,cw7])
def s1403 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw0,cw1,cw44,cw3,cw4,cw7])
def s1404 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw0,cw1,cw44,cw3,cw4,cw7])
def s1405 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw6,cw0,cw1,cw44,cw3,cw4,cw7])
def s1406 : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw44,cw3,cw4,cw6,cw7])
def s1407 : SearchState := (3,0xffc003f00003ffff5145145145145145,[cw17,cw44,cw3,cw4,cw2,cw7])
def s1408 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw44,cw3,cw4,cw2,cw7])
def s1409 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw44,cw3,cw4,cw2,cw7])
def s1410 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw44,cw3,cw4,cw2,cw7])
def s1411 : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw44,cw3,cw4,cw2,cw6])
def s1412 : SearchState := (3,0xf03f000ffffc003f6186186186186186,[cw18,cw44,cw1,cw4,cw6,cw7])
def s1413 : SearchState := (1,0x3f00003f0000000000000000000000,[cw177,cw18,cw44,cw1,cw4,cw6,cw7])
def s1414 : SearchState := (1,0xffff000ffffff03fefbefbefbefbefbe,[cw178,cw18,cw44,cw1,cw4,cw6,cw7])
def s1415 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw18,cw1,cw44,cw4,cw6,cw7])
def s1416 : SearchState := (1,0xf03f000fffffffff71c71c71c71c71c7,[cw54,cw18,cw1,cw44,cw4,cw6,cw7])
def s1417 : SearchState := (1,0xfc00000000000000000000000,[cw55,cw18,cw4,cw44,cw1,cw6,cw7])
def s1418 : SearchState := (1,0xf03ffffffffc003fe38e38e38e38e38e,[cw56,cw18,cw4,cw44,cw1,cw6,cw7])
def s1419 : SearchState := (1,0x4104104104104104,[cw20,cw18,cw6,cw44,cw1,cw4,cw7])
def s1420 : SearchState := (2,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw18,cw44,cw1,cw4,cw7])
def s1421 : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw18,cw6,cw44,cw1,cw4,cw7])
def s1422 : SearchState := (1,0xfc00000000000000000000,[cw60,cw18,cw7,cw44,cw1,cw4,cw6])
def s1423 : SearchState := (1,0xf03ffc0ffffc0fff6596596596596596,[cw61,cw18,cw7,cw44,cw1,cw4,cw6])
def s1424 : SearchState := (1,0xffff00003f03ffff9e79e79e79e79e79,[cw83,cw44,cw1,cw18,cw4,cw6,cw7])
def s1425 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw18,cw44,cw4,cw7])
def s1426 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw18,cw44,cw4,cw7])
def s1427 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw44,cw1,cw4,cw6,cw7])
def s1428 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw44,cw1,cw4,cw6,cw7])
def s1429 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw44,cw1,cw4,cw6,cw7])
def s1430 : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw44,cw1,cw3,cw6,cw7])
def s1431 : SearchState := (2,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw44,cw1,cw3,cw4,cw7])
def s1432 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw44,cw1,cw3,cw4,cw7])
def s1433 : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw44,cw1,cw3,cw4,cw6])
def s1434 : SearchState := (2,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw1,cw3,cw4,cw2,cw6,cw7])
def s1435 : SearchState := (0,0x3f0000000000000000000,[cw29,cw44,cw1,cw5,cw3,cw4,cw2,cw6,cw7])
def s1436 : SearchState := (0,0xffff00003f03ffff9e79e79e79e79e79,[cw83,cw44,cw1,cw5,cw3,cw4,cw2,cw6,cw7])
def s1437 : SearchState := (0,0x3f0000000000000000000000,[cw53,cw44,cw3,cw5,cw1,cw4,cw2,cw6,cw7])
def s1438 : SearchState := (0,0xfff00003ffff000efbefbefbefbefbe,[cw174,cw44,cw3,cw5,cw1,cw4,cw2,cw6,cw7])
def s1439 : SearchState := (0,0x8208208208208208,[cw84,cw44,cw4,cw5,cw1,cw3,cw2,cw6,cw7])
def s1440 : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw4,cw5,cw1,cw3,cw2,cw6,cw7])
def s1441 : SearchState := (0,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw44,cw4,cw5,cw1,cw3,cw2,cw6,cw7])
def s1442 : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw44,cw2,cw5,cw1,cw3,cw4,cw6,cw7])
def s1443 : SearchState := (0,0xffff000fff03f03faebaebaebaebaeba,[cw86,cw44,cw2,cw5,cw1,cw3,cw4,cw6,cw7])
def s1444 : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw44,cw6,cw5,cw1,cw3,cw4,cw2,cw7])
def s1445 : SearchState := (0,0xfff03f03f03f000df7df7df7df7df7d,[cw175,cw44,cw6,cw5,cw1,cw3,cw4,cw2,cw7])
def s1446 : SearchState := (0,0x410410410410410,[cw87,cw44,cw7,cw5,cw1,cw3,cw4,cw2,cw6])
def s1447 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw7,cw5,cw1,cw3,cw4,cw2,cw6])
def s1448 : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw44,cw7,cw5,cw1,cw3,cw4,cw2,cw6])
def s1449 : SearchState := (1,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw44,cw3,cw4,cw2,cw6,cw7])
def s1450 : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw5,cw1,cw44,cw3,cw4,cw2,cw6,cw7])
def s1451 : SearchState := (1,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw3,cw44,cw1,cw4,cw2,cw6,cw7])
def s1452 : SearchState := (0,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw5,cw3,cw44,cw1,cw4,cw2,cw6,cw7])
def s1453 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw44,cw1,cw3,cw2,cw6,cw7])
def s1454 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw5,cw4,cw44,cw1,cw3,cw2,cw6,cw7])
def s1455 : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw2,cw44,cw1,cw3,cw4,cw6,cw7])
def s1456 : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw44,cw1,cw3,cw4,cw6,cw7])
def s1457 : SearchState := (1,0xfff03f0000000005d75d75d75d75d75,[cw90,cw6,cw44,cw1,cw3,cw4,cw2,cw7])
def s1458 : SearchState := (0,0xfff03f0000000005d75d75d75d75d75,[cw90,cw5,cw6,cw44,cw1,cw3,cw4,cw2,cw7])
def s1459 : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw44,cw1,cw3,cw4,cw2,cw6])
def s1460 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw44,cw1,cw3,cw4,cw2,cw6])
def s1461 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw44,cw1,cw3,cw4,cw2,cw6])
def s1462 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw44,cw1,cw3,cw4,cw2,cw6])
def s1463 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw44,cw5,cw4,cw2,cw6,cw7])
def s1464 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw44,cw5,cw4,cw2,cw6,cw7])
def s1465 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw44,cw5,cw3,cw2,cw6,cw7])
def s1466 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw44,cw5,cw3,cw4,cw6,cw7])
def s1467 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw44,cw5,cw3,cw4,cw6,cw7])
def s1468 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw44,cw5,cw3,cw4,cw2,cw7])
def s1469 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw44,cw5,cw3,cw4,cw2,cw7])
def s1470 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw44,cw5,cw3,cw4,cw2,cw7])
def s1471 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw44,cw5,cw3,cw4,cw2,cw7])
def s1472 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw44,cw5,cw3,cw4,cw2,cw6])
def s1473 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw44,cw5,cw1,cw4,cw6,cw7])
def s1474 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw44,cw5,cw1,cw4,cw6,cw7])
def s1475 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw44,cw5,cw1,cw4,cw6,cw7])
def s1476 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw44,cw5,cw1,cw4,cw6,cw7])
def s1477 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw44,cw5,cw1,cw3,cw6,cw7])
def s1478 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw44,cw5,cw1,cw3,cw4,cw7])
def s1479 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw44,cw5,cw1,cw3,cw4,cw7])
def s1480 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw44,cw5,cw1,cw3,cw4,cw6])
def s1481 : SearchState := (2,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw1,cw3,cw4,cw5,cw2,cw6])
def s1482 : SearchState := (0,0x3ffc00000000000000000,[cw167,cw40,cw1,cw7,cw3,cw4,cw5,cw2,cw6])
def s1483 : SearchState := (0,0xf000fc003fffffff9e79e79e79e79e79,[cw179,cw40,cw1,cw7,cw3,cw4,cw5,cw2,cw6])
def s1484 : SearchState := (1,0x3ffc00000000000000000000,[cw138,cw40,cw7,cw1,cw4,cw5,cw2,cw6])
def s1485 : SearchState := (0,0x3ffc00000000000000000000,[cw138,cw40,cw3,cw7,cw1,cw4,cw5,cw2,cw6])
def s1486 : SearchState := (0,0xfc003fffffc0efbefbefbefbefbe,[cw180,cw40,cw3,cw7,cw1,cw4,cw5,cw2,cw6])
def s1487 : SearchState := (0,0xfc00000000008208208208208208,[cw170,cw40,cw4,cw7,cw1,cw3,cw5,cw2,cw6])
def s1488 : SearchState := (1,0xffffffffffc08e38e38e38e38e38,[cw137,cw4,cw7,cw1,cw3,cw5,cw2,cw6])
def s1489 : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw40,cw4,cw7,cw1,cw3,cw5,cw2,cw6])
def s1490 : SearchState := (0,0xc30c30c30c30c30,[cw181,cw40,cw5,cw7,cw1,cw3,cw4,cw2,cw6])
def s1491 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw40,cw7,cw1,cw3,cw4,cw2,cw6])
def s1492 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw5,cw7,cw1,cw3,cw4,cw2,cw6])
def s1493 : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw40,cw5,cw7,cw1,cw3,cw4,cw2,cw6])
def s1494 : SearchState := (0,0xf03ffc0fffffffffaebaebaebaebaeba,[cw182,cw40,cw2,cw7,cw1,cw3,cw4,cw5,cw6])
def s1495 : SearchState := (0,0xfc0fff03fffffc0df7df7df7df7df7d,[cw183,cw40,cw6,cw7,cw1,cw3,cw4,cw5,cw2])
def s1496 : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw40,cw3,cw4,cw5,cw2,cw6])
def s1497 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw7,cw1,cw40,cw3,cw4,cw5,cw2,cw6])
def s1498 : SearchState := (0,0xffffc0fc0fc08618618618618618,[cw132,cw7,cw4,cw40,cw1,cw3,cw5,cw2,cw6])
def s1499 : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw40,cw1,cw3,cw4,cw2,cw6])
def s1500 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw40,cw1,cw3,cw4,cw2,cw6])
def s1501 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw40,cw1,cw3,cw4,cw2,cw6])
def s1502 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw5,cw40,cw1,cw3,cw4,cw2,cw6])
def s1503 : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw40,cw1,cw3,cw4,cw5,cw6])
def s1504 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw7,cw2,cw40,cw1,cw3,cw4,cw5,cw6])
def s1505 : SearchState := (1,0xfc0fff000fc0fc05555555555555555,[cw91,cw6,cw40,cw1,cw3,cw4,cw5,cw2])
def s1506 : SearchState := (0,0xfc0fff000fc0fc05555555555555555,[cw91,cw7,cw6,cw40,cw1,cw3,cw4,cw5,cw2])
def s1507 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw40,cw7,cw4,cw5,cw2,cw6])
def s1508 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw40,cw7,cw4,cw5,cw2,cw6])
def s1509 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw40,cw7,cw3,cw5,cw2,cw6])
def s1510 : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw40,cw7,cw3,cw4,cw2,cw6])
def s1511 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw40,cw7,cw3,cw4,cw5,cw6])
def s1512 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw40,cw7,cw3,cw4,cw5,cw6])
def s1513 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw40,cw7,cw3,cw4,cw5,cw2])
def s1514 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw40,cw7,cw3,cw4,cw5,cw2])
def s1515 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw40,cw7,cw3,cw4,cw5,cw2])
def s1516 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw40,cw7,cw3,cw4,cw5,cw2])
def s1517 : SearchState := (0,0xfffffffc0000e38e38e38e38e38e,[cw106,cw3,cw4,cw40,cw7,cw1,cw5,cw2,cw6])
def s1518 : SearchState := (0,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw3,cw5,cw40,cw7,cw1,cw4,cw2,cw6])
def s1519 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw40,cw7,cw1,cw4,cw5,cw6])
def s1520 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw40,cw7,cw1,cw4,cw5,cw6])
def s1521 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw40,cw7,cw1,cw4,cw5,cw6])
def s1522 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw40,cw7,cw1,cw4,cw5,cw6])
def s1523 : SearchState := (2,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw40,cw7,cw1,cw4,cw5,cw2])
def s1524 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw40,cw7,cw1,cw4,cw5,cw2])
def s1525 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw40,cw7,cw1,cw4,cw5,cw2])
def s1526 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw6,cw40,cw7,cw1,cw4,cw5,cw2])
def s1527 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw40,cw7,cw1,cw3,cw2,cw6])
def s1528 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw5,cw40,cw7,cw1,cw3,cw2,cw6])
def s1529 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw40,cw7,cw1,cw3,cw5,cw6])
def s1530 : SearchState := (0,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw4,cw6,cw40,cw7,cw1,cw3,cw5,cw2])
def s1531 : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw5,cw2,cw40,cw7,cw1,cw3,cw4,cw6])
def s1532 : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw40,cw7,cw1,cw3,cw4,cw6])
def s1533 : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw5,cw6,cw40,cw7,cw1,cw3,cw4,cw2])
def s1534 : SearchState := (0,0xfff03f0000000005d75d75d75d75d75,[cw90,cw5,cw6,cw40,cw7,cw1,cw3,cw4,cw2])
def s1535 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw40,cw7,cw1,cw3,cw4,cw5])
def s1536 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw40,cw7,cw1,cw3,cw4,cw5])

def tab0 : List (ℕ × ℕ × List W) :=
  [(2, 0xf00000003fffffff71c71c71c71c71c7, [0xf00000003fffffff71c71c71c71c71c7, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab1 : List (ℕ × ℕ × List W) :=
  [(1, 0xf00000003fffffff71c71c71c71c71c7, [0xf00000003fffffff71c71c71c71c71c7, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab2 : List (ℕ × ℕ × List W) :=
  [(1, 0xf000ffffc003ffff9249249249249249, [0xf000ffffc003ffff9249249249249249, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab3 : List (ℕ × ℕ × List W) :=
  [(1, 0xffff00000003ffff1c71c71c71c71c71, [0xffff00000003ffff1c71c71c71c71c71, 0xf00000000003ffff1041041041041041, 0xfff0000000000000c30c30c30c30c30, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab4 : List (ℕ × ℕ × List W) :=
  [(1, 0xf00000000000003f0000000000000000, [0xf00000000000003f0000000000000000, 0xf00000000003ffff1041041041041041, 0xf03f000fc000003f2082082082082082, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab5 : List (ℕ × ℕ × List W) :=
  [(1, 0xf03f000fc003ffff30c30c30c30c30c3, [0xf03f000fc003ffff30c30c30c30c30c3, 0xf00000000003ffff1041041041041041, 0xf03f000fc000003f2082082082082082, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab6 : List (ℕ × ℕ × List W) :=
  [(1, 0x1041041041041041, [0x1041041041041041, 0xf00000000003ffff1041041041041041, 0xfc003f0000000005145145145145145, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab7 : List (ℕ × ℕ × List W) :=
  [(3, 0xffc003f00003ffff5145145145145145, [0xffc003f00003ffff5145145145145145, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab8 : List (ℕ × ℕ × List W) :=
  [(2, 0xffc003f00003ffff5145145145145145, [0xffc003f00003ffff5145145145145145, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab9 : List (ℕ × ℕ × List W) :=
  [(2, 0xffc003f00003ffff5145145145145145, [0xffc003f00003ffff5145145145145145, 0xfc003f0000000005145145145145145, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab10 : List (ℕ × ℕ × List W) :=
  [(1, 0xffc003f00003ffff5145145145145145, [0xffc003f00003ffff5145145145145145, 0xf00000000003ffff1041041041041041, 0xfc003f0000000005145145145145145, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab11 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc00000000000000000, [0xfc00000000000000000, 0xf00000000003ffff1041041041041041, 0xfc0000fc0fc00410410410410410, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab12 : List (ℕ × ℕ × List W) :=
  [(1, 0xf000fc0000ffffff1451451451451451, [0xf000fc0000ffffff1451451451451451, 0xf00000000003ffff1041041041041041, 0xfc0000fc0fc00410410410410410, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab13 : List (ℕ × ℕ × List W) :=
  [(1, 0x3f0000000000000000000, [0x3f0000000000000000000, 0xf00000000003ffff1041041041041041, 0x3f03f0008a28a28a28a28a28, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab14 : List (ℕ × ℕ × List W) :=
  [(1, 0xf00000003f03ffff9a69a69a69a69a69, [0xf00000003f03ffff9a69a69a69a69a69, 0xf00000000003ffff1041041041041041, 0x3f03f0008a28a28a28a28a28, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab15 : List (ℕ × ℕ × List W) :=
  [(1, 0xfffffffc0000e38e38e38e38e38e, [0xfffffffc0000e38e38e38e38e38e, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf00000000003ffff1041041041041041, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab16 : List (ℕ × ℕ × List W) :=
  [(1, 0xfff00003ffc00006db6db6db6db6db6, [0xfff00003ffc00006db6db6db6db6db6, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab17 : List (ℕ × ℕ × List W) :=
  [(1, 0x2082082082082082, [0x2082082082082082, 0x3ffc00006186186186186186, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab18 : List (ℕ × ℕ × List W) :=
  [(3, 0xf03f000ffffc003f6186186186186186, [0xf03f000ffffc003f6186186186186186, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab19 : List (ℕ × ℕ × List W) :=
  [(2, 0xf03f000ffffc003f6186186186186186, [0xf03f000ffffc003f6186186186186186, 0x3ffc00006186186186186186, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab20 : List (ℕ × ℕ × List W) :=
  [(2, 0xf03f000ffffc003f6186186186186186, [0xf03f000ffffc003f6186186186186186, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab21 : List (ℕ × ℕ × List W) :=
  [(1, 0xf03f000ffffc003f6186186186186186, [0xf03f000ffffc003f6186186186186186, 0x3ffc00006186186186186186, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab22 : List (ℕ × ℕ × List W) :=
  [(1, 0x4104104104104104, [0x4104104104104104, 0x3ffc00006186186186186186, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab23 : List (ℕ × ℕ × List W) :=
  [(3, 0xfc003f03ffc000071c71c71c71c71c7, [0xfc003f03ffc000071c71c71c71c71c7, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab24 : List (ℕ × ℕ × List W) :=
  [(2, 0xfc003f03ffc000071c71c71c71c71c7, [0xfc003f03ffc000071c71c71c71c71c7, 0x3ffc00006186186186186186, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab25 : List (ℕ × ℕ × List W) :=
  [(2, 0xfc003f03ffc000071c71c71c71c71c7, [0xfc003f03ffc000071c71c71c71c71c7, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab26 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc003f03ffc000071c71c71c71c71c7, [0xfc003f03ffc000071c71c71c71c71c7, 0x3ffc00006186186186186186, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab27 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc00000000000000000000, [0xfc00000000000000000000, 0x3ffc00006186186186186186, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab28 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc003ffc0fc06596596596596596, [0xfc003ffc0fc06596596596596596, 0x3ffc00006186186186186186, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab29 : List (ℕ × ℕ × List W) :=
  [(1, 0x3f0000000000000000000000, [0x3f0000000000000000000000, 0x3ffc00006186186186186186, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab30 : List (ℕ × ℕ × List W) :=
  [(1, 0x3ffff000ebaebaebaebaebae, [0x3ffff000ebaebaebaebaebae, 0x3ffc00006186186186186186, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab31 : List (ℕ × ℕ × List W) :=
  [(2, 0xfffffffc00000008e38e38e38e38e38, [0xfffffffc00000008e38e38e38e38e38, 0xffffc00000008208208208208208, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab32 : List (ℕ × ℕ × List W) :=
  [(1, 0xfffffffc00000008e38e38e38e38e38, [0xfffffffc00000008e38e38e38e38e38, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab33 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc00000000000000000000000, [0xfc00000000000000000000000, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab34 : List (ℕ × ℕ × List W) :=
  [(1, 0xf03fffffc000003fa28a28a28a28a28a, [0xf03fffffc000003fa28a28a28a28a28a, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab35 : List (ℕ × ℕ × List W) :=
  [(1, 0x3f0000000000000000000000000, [0x3f0000000000000000000000000, 0xffffc00000008208208208208208, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab36 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc0ffffc0000000d34d34d34d34d34d, [0xfc0ffffc0000000d34d34d34d34d34d, 0xffffc00000008208208208208208, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab37 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc00000000000000000000000000, [0xfc00000000000000000000000000, 0xffffc00000008208208208208208, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab38 : List (ℕ × ℕ × List W) :=
  [(1, 0xffffc0fc0fc08618618618618618, [0xffffc0fc0fc08618618618618618, 0xffffc00000008208208208208208, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab39 : List (ℕ × ℕ × List W) :=
  [(1, 0x8208208208208208, [0x8208208208208208, 0xffffc00000008208208208208208, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab40 : List (ℕ × ℕ × List W) :=
  [(3, 0xffffff03f0008a28a28a28a28a28, [0xffffff03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab41 : List (ℕ × ℕ × List W) :=
  [(2, 0xffffff03f0008a28a28a28a28a28, [0xffffff03f0008a28a28a28a28a28, 0xffffc00000008208208208208208, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab42 : List (ℕ × ℕ × List W) :=
  [(2, 0xffffff03f0008a28a28a28a28a28, [0xffffff03f0008a28a28a28a28a28, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab43 : List (ℕ × ℕ × List W) :=
  [(1, 0xffffff03f0008a28a28a28a28a28, [0xffffff03f0008a28a28a28a28a28, 0xffffc00000008208208208208208, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab44 : List (ℕ × ℕ × List W) :=
  [(1, 0x3f0000000000000000000000000000, [0x3f0000000000000000000000000000, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab45 : List (ℕ × ℕ × List W) :=
  [(1, 0xffff000fc000003f2cb2cb2cb2cb2cb2, [0xffff000fc000003f2cb2cb2cb2cb2cb2, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab46 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc00000000000000000000000000000, [0xfc00000000000000000000000000000, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab47 : List (ℕ × ℕ × List W) :=
  [(1, 0xfff03f0000000005d75d75d75d75d75, [0xfff03f0000000005d75d75d75d75d75, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab48 : List (ℕ × ℕ × List W) :=
  [(1, 0x410410410410410, [0x410410410410410, 0xfff0000000000000c30c30c30c30c30, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab49 : List (ℕ × ℕ × List W) :=
  [(3, 0xffffc0000fc0fc00c30c30c30c30c30, [0xffffc0000fc0fc00c30c30c30c30c30, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab50 : List (ℕ × ℕ × List W) :=
  [(2, 0xffffc0000fc0fc00c30c30c30c30c30, [0xffffc0000fc0fc00c30c30c30c30c30, 0xfff0000000000000c30c30c30c30c30, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab51 : List (ℕ × ℕ × List W) :=
  [(2, 0xffffc0000fc0fc00c30c30c30c30c30, [0xffffc0000fc0fc00c30c30c30c30c30, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab52 : List (ℕ × ℕ × List W) :=
  [(1, 0xffffc0000fc0fc00c30c30c30c30c30, [0xffffc0000fc0fc00c30c30c30c30c30, 0xfff0000000000000c30c30c30c30c30, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab53 : List (ℕ × ℕ × List W) :=
  [(1, 0x820820820820820, [0x820820820820820, 0xfff0000000000000c30c30c30c30c30, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab54 : List (ℕ × ℕ × List W) :=
  [(3, 0xfff00003f03f0008e38e38e38e38e38, [0xfff00003f03f0008e38e38e38e38e38, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab55 : List (ℕ × ℕ × List W) :=
  [(2, 0xfff00003f03f0008e38e38e38e38e38, [0xfff00003f03f0008e38e38e38e38e38, 0xfff0000000000000c30c30c30c30c30, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab56 : List (ℕ × ℕ × List W) :=
  [(2, 0xfff00003f03f0008e38e38e38e38e38, [0xfff00003f03f0008e38e38e38e38e38, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab57 : List (ℕ × ℕ × List W) :=
  [(1, 0xfff00003f03f0008e38e38e38e38e38, [0xfff00003f03f0008e38e38e38e38e38, 0xfff0000000000000c30c30c30c30c30, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab58 : List (ℕ × ℕ × List W) :=
  [(2, 0xffff03ffc000003f71c71c71c71c71c7, [0xffff03ffc000003f71c71c71c71c71c7, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab59 : List (ℕ × ℕ × List W) :=
  [(1, 0xffff03ffc000003f71c71c71c71c71c7, [0xffff03ffc000003f71c71c71c71c71c7, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab60 : List (ℕ × ℕ × List W) :=
  [(1, 0xf03ffc0fc0fc0fff2492492492492492, [0xf03ffc0fc0fc0fff2492492492492492, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab61 : List (ℕ × ℕ × List W) :=
  [(1, 0xf03f000fff03f03faaaaaaaaaaaaaaaa, [0xf03f000fff03f03faaaaaaaaaaaaaaaa, 0xf03f000fc000003f2082082082082082, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab62 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc0fff000fc0fc05555555555555555, [0xfc0fff000fc0fc05555555555555555, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0x3f03f0008a28a28a28a28a28])]

def tab63 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc003f03f03f000db6db6db6db6db6d, [0xfc003f03f03f000db6db6db6db6db6d, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410])]

def tab64 : List (ℕ × ℕ × List W) :=
  [(2, 0xfc003fffffc08e38e38e38e38e38, [0xfc003fffffc08e38e38e38e38e38, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145])]

def tab65 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc003fffffc08e38e38e38e38e38, [0xfc003fffffc08e38e38e38e38e38, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145])]

def table : List (ℕ × ℕ × List W) := tab0 ++ tab1 ++ tab2 ++ tab3 ++ tab4 ++ tab5 ++ tab6 ++ tab7 ++ tab8 ++ tab9 ++ tab10 ++ tab11 ++ tab12 ++ tab13 ++ tab14 ++ tab15 ++ tab16 ++ tab17 ++ tab18 ++ tab19 ++ tab20 ++ tab21 ++ tab22 ++ tab23 ++ tab24 ++ tab25 ++ tab26 ++ tab27 ++ tab28 ++ tab29 ++ tab30 ++ tab31 ++ tab32 ++ tab33 ++ tab34 ++ tab35 ++ tab36 ++ tab37 ++ tab38 ++ tab39 ++ tab40 ++ tab41 ++ tab42 ++ tab43 ++ tab44 ++ tab45 ++ tab46 ++ tab47 ++ tab48 ++ tab49 ++ tab50 ++ tab51 ++ tab52 ++ tab53 ++ tab54 ++ tab55 ++ tab56 ++ tab57 ++ tab58 ++ tab59 ++ tab60 ++ tab61 ++ tab62 ++ tab63 ++ tab64 ++ tab65

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1 : result 8 s1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f2 : result 8 s2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f3 : result 8 s3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f4 : result 8 s4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f5 : result 8 s5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f6 : result 8 s6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f7 : result 8 s7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f8 : result 8 s8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f9 : result 8 s9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f10 : result 8 s10 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f11 : result 8 s11 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f12 : result 8 s12 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f13 : result 8 s13 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f14 : result 8 s14 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f15 : result 8 s15 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f16 : result 8 s16 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f17 : result 8 s17 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f18 : result 8 s18 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f19 : result 8 s19 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f20 : result 8 s20 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f21 : result 8 s21 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f22 : result 8 s22 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f23 : result 8 s23 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f24 : result 8 s24 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f25 : result 8 s25 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f26 : result 8 s26 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f27 : result 8 s27 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f28 : result 8 s28 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f29 : result 8 s29 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f30 : result 8 s30 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f31 : result 8 s31 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f32 : result 8 s32 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f33 : result 8 s33 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j0 : List SearchState := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33]
theorem f0 : result 9 s0 = false := by
  apply coverResult (k := 6) (states := j0)
  · change j0.all (fun c => !(result 8 c)) = true
    simp only [j0, List.all_cons, List.all_nil, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f35 : result 8 s35 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f36 : result 8 s36 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f37 : result 8 s37 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f38 : result 8 s38 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f39 : result 8 s39 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f40 : result 8 s40 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f41 : result 8 s41 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f42 : result 8 s42 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f43 : result 8 s43 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f44 : result 8 s44 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f45 : result 8 s45 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f46 : result 8 s46 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f47 : result 8 s47 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f48 : result 8 s48 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j34 : List SearchState := [s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48]
theorem f34 : result 9 s34 = false := by
  apply coverResult (k := 6) (states := j34)
  · change j34.all (fun c => !(result 8 c)) = true
    simp only [j34, List.all_cons, List.all_nil, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f50 : result 8 s50 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f51 : result 8 s51 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f52 : result 8 s52 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f53 : result 8 s53 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f54 : result 8 s54 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f55 : result 8 s55 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f56 : result 8 s56 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f57 : result 8 s57 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f58 : result 8 s58 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f59 : result 8 s59 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f60 : result 8 s60 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f61 : result 8 s61 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f62 : result 8 s62 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f63 : result 8 s63 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f64 : result 8 s64 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f65 : result 8 s65 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f66 : result 8 s66 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f67 : result 8 s67 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f68 : result 8 s68 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f69 : result 8 s69 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f70 : result 8 s70 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f71 : result 8 s71 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f72 : result 8 s72 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f73 : result 8 s73 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f74 : result 8 s74 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f75 : result 8 s75 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f76 : result 8 s76 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f77 : result 8 s77 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f78 : result 8 s78 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f79 : result 8 s79 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f80 : result 8 s80 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f81 : result 8 s81 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f82 : result 8 s82 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f83 : result 8 s83 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f84 : result 8 s84 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f85 : result 8 s85 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f86 : result 8 s86 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f87 : result 8 s87 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f88 : result 8 s88 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f89 : result 8 s89 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f90 : result 8 s90 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f91 : result 8 s91 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f92 : result 8 s92 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j49 : List SearchState := [s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92]
theorem f49 : result 9 s49 = false := by
  apply coverResult (k := 6) (states := j49)
  · change j49.all (fun c => !(result 8 c)) = true
    simp only [j49, List.all_cons, List.all_nil, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, f64, f65, f66, f67, f68, f69, f70, f71, f72, f73, f74, f75, f76, f77, f78, f79, f80, f81, f82, f83, f84, f85, f86, f87, f88, f89, f90, f91, f92, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f94 : result 8 s94 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f95 : result 8 s95 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f96 : result 8 s96 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f97 : result 8 s97 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f98 : result 8 s98 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f99 : result 8 s99 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f100 : result 8 s100 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f101 : result 8 s101 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f102 : result 8 s102 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f103 : result 8 s103 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f104 : result 8 s104 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f105 : result 8 s105 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f106 : result 8 s106 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f107 : result 8 s107 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f108 : result 8 s108 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f109 : result 8 s109 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f110 : result 8 s110 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f111 : result 8 s111 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f112 : result 8 s112 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f113 : result 8 s113 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f114 : result 8 s114 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f115 : result 8 s115 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f116 : result 8 s116 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f117 : result 8 s117 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f118 : result 8 s118 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f119 : result 8 s119 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f120 : result 8 s120 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f121 : result 8 s121 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f122 : result 8 s122 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f123 : result 8 s123 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f124 : result 8 s124 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f125 : result 8 s125 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f126 : result 8 s126 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f127 : result 8 s127 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f128 : result 8 s128 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f129 : result 8 s129 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f130 : result 8 s130 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f131 : result 8 s131 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f132 : result 8 s132 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f133 : result 8 s133 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f134 : result 8 s134 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f135 : result 8 s135 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f136 : result 8 s136 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f137 : result 8 s137 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f138 : result 8 s138 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j93 : List SearchState := [s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132,s133,s134,s135,s136,s137,s138]
theorem f93 : result 9 s93 = false := by
  apply coverResult (k := 6) (states := j93)
  · change j93.all (fun c => !(result 8 c)) = true
    simp only [j93, List.all_cons, List.all_nil, f94, f95, f96, f97, f98, f99, f100, f101, f102, f103, f104, f105, f106, f107, f108, f109, f110, f111, f112, f113, f114, f115, f116, f117, f118, f119, f120, f121, f122, f123, f124, f125, f126, f127, f128, f129, f130, f131, f132, f133, f134, f135, f136, f137, f138, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f140 : result 8 s140 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f141 : result 8 s141 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f142 : result 8 s142 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f143 : result 8 s143 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f144 : result 8 s144 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f145 : result 8 s145 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f146 : result 8 s146 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f147 : result 8 s147 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f148 : result 8 s148 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f149 : result 8 s149 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f150 : result 8 s150 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f151 : result 8 s151 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f152 : result 8 s152 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f153 : result 8 s153 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f154 : result 8 s154 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f155 : result 8 s155 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j139 : List SearchState := [s140,s141,s142,s143,s144,s145,s146,s147,s148,s149,s150,s151,s152,s153,s154,s155]
theorem f139 : result 9 s139 = false := by
  apply coverResult (k := 6) (states := j139)
  · change j139.all (fun c => !(result 8 c)) = true
    simp only [j139, List.all_cons, List.all_nil, f140, f141, f142, f143, f144, f145, f146, f147, f148, f149, f150, f151, f152, f153, f154, f155, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f157 : result 8 s157 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f158 : result 8 s158 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f159 : result 8 s159 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f160 : result 8 s160 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f161 : result 8 s161 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f162 : result 8 s162 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f163 : result 8 s163 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f164 : result 8 s164 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f165 : result 8 s165 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f166 : result 8 s166 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f167 : result 8 s167 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f168 : result 8 s168 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f169 : result 8 s169 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f170 : result 8 s170 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f171 : result 8 s171 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f172 : result 8 s172 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f173 : result 8 s173 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f174 : result 8 s174 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f175 : result 8 s175 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f176 : result 8 s176 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f177 : result 8 s177 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f178 : result 8 s178 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f179 : result 8 s179 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f180 : result 8 s180 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f181 : result 8 s181 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f182 : result 8 s182 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f183 : result 8 s183 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f184 : result 8 s184 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f185 : result 8 s185 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f186 : result 8 s186 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f187 : result 8 s187 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j156 : List SearchState := [s157,s158,s159,s160,s161,s162,s163,s164,s165,s166,s167,s168,s169,s170,s171,s172,s173,s174,s175,s176,s177,s178,s179,s180,s181,s182,s183,s184,s185,s186,s187]
theorem f156 : result 9 s156 = false := by
  apply coverResult (k := 6) (states := j156)
  · change j156.all (fun c => !(result 8 c)) = true
    simp only [j156, List.all_cons, List.all_nil, f157, f158, f159, f160, f161, f162, f163, f164, f165, f166, f167, f168, f169, f170, f171, f172, f173, f174, f175, f176, f177, f178, f179, f180, f181, f182, f183, f184, f185, f186, f187, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f189 : result 8 s189 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f190 : result 8 s190 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f191 : result 8 s191 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f192 : result 8 s192 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f193 : result 8 s193 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f194 : result 8 s194 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f195 : result 8 s195 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f196 : result 8 s196 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f197 : result 8 s197 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f198 : result 8 s198 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f199 : result 8 s199 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f200 : result 8 s200 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f201 : result 8 s201 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f202 : result 8 s202 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f203 : result 8 s203 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f204 : result 8 s204 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f205 : result 8 s205 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f206 : result 8 s206 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f207 : result 8 s207 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f208 : result 8 s208 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f209 : result 8 s209 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f210 : result 8 s210 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f211 : result 8 s211 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f213 : result 7 s213 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f214 : result 7 s214 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f215 : result 7 s215 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f216 : result 7 s216 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f217 : result 7 s217 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f218 : result 7 s218 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f219 : result 7 s219 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f220 : result 7 s220 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f221 : result 7 s221 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f222 : result 7 s222 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f223 : result 7 s223 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f224 : result 7 s224 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f225 : result 7 s225 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f226 : result 7 s226 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f227 : result 7 s227 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f228 : result 7 s228 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f229 : result 7 s229 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f230 : result 7 s230 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f231 : result 7 s231 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f232 : result 7 s232 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f233 : result 7 s233 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j212 : List SearchState := [s213,s214,s215,s216,s217,s218,s219,s220,s221,s222,s223,s224,s225,s226,s227,s228,s229,s230,s231,s232,s233]
theorem f212 : result 8 s212 = false := by
  apply coverResult (k := 5) (states := j212)
  · change j212.all (fun c => !(result 7 c)) = true
    simp only [j212, List.all_cons, List.all_nil, f213, f214, f215, f216, f217, f218, f219, f220, f221, f222, f223, f224, f225, f226, f227, f228, f229, f230, f231, f232, f233, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f234 : result 8 s234 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f235 : result 8 s235 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f236 : result 8 s236 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f238 : result 7 s238 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f239 : result 7 s239 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f240 : result 7 s240 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f241 : result 7 s241 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f242 : result 7 s242 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f243 : result 7 s243 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f244 : result 7 s244 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f245 : result 7 s245 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f246 : result 7 s246 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f247 : result 7 s247 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f248 : result 7 s248 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f249 : result 7 s249 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f250 : result 7 s250 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f251 : result 7 s251 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f252 : result 7 s252 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f253 : result 7 s253 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f254 : result 7 s254 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f255 : result 7 s255 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f256 : result 7 s256 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f257 : result 7 s257 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f258 : result 7 s258 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f259 : result 7 s259 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j237 : List SearchState := [s238,s239,s240,s241,s242,s243,s244,s245,s246,s247,s248,s249,s250,s251,s252,s253,s254,s255,s256,s257,s258,s259]
theorem f237 : result 8 s237 = false := by
  apply coverResult (k := 5) (states := j237)
  · change j237.all (fun c => !(result 7 c)) = true
    simp only [j237, List.all_cons, List.all_nil, f238, f239, f240, f241, f242, f243, f244, f245, f246, f247, f248, f249, f250, f251, f252, f253, f254, f255, f256, f257, f258, f259, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f260 : result 8 s260 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f261 : result 8 s261 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f262 : result 8 s262 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f263 : result 8 s263 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f264 : result 8 s264 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j188 : List SearchState := [s189,s190,s191,s192,s193,s194,s195,s196,s165,s197,s198,s199,s200,s201,s202,s203,s204,s205,s206,s207,s208,s209,s210,s211,s212,s234,s235,s236,s237,s260,s261,s262,s263,s264]
theorem f188 : result 9 s188 = false := by
  apply coverResult (k := 6) (states := j188)
  · change j188.all (fun c => !(result 8 c)) = true
    simp only [j188, List.all_cons, List.all_nil, f189, f190, f191, f192, f193, f194, f195, f196, f165, f197, f198, f199, f200, f201, f202, f203, f204, f205, f206, f207, f208, f209, f210, f211, f212, f234, f235, f236, f237, f260, f261, f262, f263, f264, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f266 : result 8 s266 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f267 : result 8 s267 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f268 : result 8 s268 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f269 : result 8 s269 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f270 : result 8 s270 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f271 : result 8 s271 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f272 : result 8 s272 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f273 : result 8 s273 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f274 : result 8 s274 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f275 : result 8 s275 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f276 : result 8 s276 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f277 : result 8 s277 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f278 : result 8 s278 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f279 : result 8 s279 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f280 : result 8 s280 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f281 : result 8 s281 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f282 : result 8 s282 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f283 : result 8 s283 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f284 : result 8 s284 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f285 : result 8 s285 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f286 : result 8 s286 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f287 : result 8 s287 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f288 : result 8 s288 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f289 : result 8 s289 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f290 : result 8 s290 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f291 : result 8 s291 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f292 : result 8 s292 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f293 : result 8 s293 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f294 : result 8 s294 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f295 : result 8 s295 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f296 : result 8 s296 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f297 : result 8 s297 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f298 : result 8 s298 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f299 : result 8 s299 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f300 : result 8 s300 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f301 : result 8 s301 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f302 : result 8 s302 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f303 : result 8 s303 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f304 : result 8 s304 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f305 : result 8 s305 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f306 : result 8 s306 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f307 : result 8 s307 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j265 : List SearchState := [s266,s267,s268,s269,s270,s271,s272,s273,s274,s275,s276,s277,s278,s279,s280,s281,s282,s283,s284,s285,s286,s287,s288,s289,s290,s291,s292,s293,s294,s295,s296,s297,s298,s299,s300,s301,s302,s303,s304,s305,s306,s307]
theorem f265 : result 9 s265 = false := by
  apply coverResult (k := 6) (states := j265)
  · change j265.all (fun c => !(result 8 c)) = true
    simp only [j265, List.all_cons, List.all_nil, f266, f267, f268, f269, f270, f271, f272, f273, f274, f275, f276, f277, f278, f279, f280, f281, f282, f283, f284, f285, f286, f287, f288, f289, f290, f291, f292, f293, f294, f295, f296, f297, f298, f299, f300, f301, f302, f303, f304, f305, f306, f307, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f309 : result 8 s309 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f310 : result 8 s310 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f311 : result 8 s311 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f312 : result 8 s312 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f313 : result 8 s313 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f314 : result 8 s314 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f315 : result 8 s315 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f316 : result 8 s316 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f317 : result 8 s317 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f318 : result 8 s318 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f319 : result 8 s319 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f320 : result 8 s320 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f321 : result 8 s321 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f322 : result 8 s322 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f323 : result 8 s323 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f324 : result 8 s324 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f325 : result 8 s325 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f326 : result 8 s326 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f327 : result 8 s327 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f328 : result 8 s328 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f329 : result 8 s329 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f330 : result 8 s330 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f331 : result 8 s331 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f332 : result 8 s332 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f333 : result 8 s333 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f334 : result 8 s334 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f335 : result 8 s335 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f336 : result 8 s336 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f337 : result 8 s337 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f338 : result 8 s338 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f339 : result 8 s339 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f340 : result 8 s340 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f341 : result 8 s341 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f342 : result 8 s342 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f343 : result 8 s343 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f344 : result 8 s344 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f345 : result 8 s345 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f346 : result 8 s346 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f347 : result 8 s347 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f348 : result 8 s348 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f349 : result 8 s349 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f350 : result 8 s350 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f351 : result 8 s351 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f352 : result 8 s352 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f353 : result 8 s353 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f354 : result 8 s354 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j308 : List SearchState := [s309,s310,s311,s312,s313,s314,s315,s316,s317,s318,s319,s320,s321,s322,s323,s324,s325,s326,s327,s328,s329,s330,s331,s332,s333,s334,s335,s336,s337,s338,s339,s340,s341,s342,s343,s344,s345,s346,s347,s348,s349,s350,s351,s352,s353,s354]
theorem f308 : result 9 s308 = false := by
  apply coverResult (k := 6) (states := j308)
  · change j308.all (fun c => !(result 8 c)) = true
    simp only [j308, List.all_cons, List.all_nil, f309, f310, f311, f312, f313, f314, f315, f316, f317, f318, f319, f320, f321, f322, f323, f324, f325, f326, f327, f328, f329, f330, f331, f332, f333, f334, f335, f336, f337, f338, f339, f340, f341, f342, f343, f344, f345, f346, f347, f348, f349, f350, f351, f352, f353, f354, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f356 : result 8 s356 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f357 : result 8 s357 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f358 : result 8 s358 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f359 : result 8 s359 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f360 : result 8 s360 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f361 : result 8 s361 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f362 : result 8 s362 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f363 : result 8 s363 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f364 : result 8 s364 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f365 : result 8 s365 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f366 : result 8 s366 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f367 : result 8 s367 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f368 : result 8 s368 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f369 : result 8 s369 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f370 : result 8 s370 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f371 : result 8 s371 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f372 : result 8 s372 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f373 : result 8 s373 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f374 : result 8 s374 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f375 : result 8 s375 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f376 : result 8 s376 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f377 : result 8 s377 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f378 : result 8 s378 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f379 : result 8 s379 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f380 : result 8 s380 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f381 : result 8 s381 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f382 : result 8 s382 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f383 : result 8 s383 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f384 : result 8 s384 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f385 : result 8 s385 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f386 : result 8 s386 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f387 : result 8 s387 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f388 : result 8 s388 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f389 : result 8 s389 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f390 : result 8 s390 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f391 : result 8 s391 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f392 : result 8 s392 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f393 : result 8 s393 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f394 : result 8 s394 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f395 : result 8 s395 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f396 : result 8 s396 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f397 : result 8 s397 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f398 : result 8 s398 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f399 : result 8 s399 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f400 : result 8 s400 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j355 : List SearchState := [s356,s357,s358,s359,s360,s361,s362,s363,s364,s365,s366,s367,s368,s369,s370,s371,s372,s373,s374,s375,s376,s377,s378,s379,s380,s381,s382,s383,s384,s385,s386,s387,s388,s389,s390,s391,s392,s393,s394,s395,s396,s397,s398,s399,s400]
theorem f355 : result 9 s355 = false := by
  apply coverResult (k := 6) (states := j355)
  · change j355.all (fun c => !(result 8 c)) = true
    simp only [j355, List.all_cons, List.all_nil, f356, f357, f358, f359, f360, f361, f362, f363, f364, f365, f366, f367, f368, f369, f370, f371, f372, f373, f374, f375, f376, f377, f378, f379, f380, f381, f382, f383, f384, f385, f386, f387, f388, f389, f390, f391, f392, f393, f394, f395, f396, f397, f398, f399, f400, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f402 : result 8 s402 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f403 : result 8 s403 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f404 : result 8 s404 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f405 : result 8 s405 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f406 : result 8 s406 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f407 : result 8 s407 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f408 : result 8 s408 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f409 : result 8 s409 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f410 : result 8 s410 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f411 : result 8 s411 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f412 : result 8 s412 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f413 : result 8 s413 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f414 : result 8 s414 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f415 : result 8 s415 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f416 : result 8 s416 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f417 : result 8 s417 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f418 : result 8 s418 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f419 : result 8 s419 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f420 : result 8 s420 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f421 : result 8 s421 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f422 : result 8 s422 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f423 : result 8 s423 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f424 : result 8 s424 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f425 : result 8 s425 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f426 : result 8 s426 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f427 : result 8 s427 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f428 : result 8 s428 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f429 : result 8 s429 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f430 : result 8 s430 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f431 : result 8 s431 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f432 : result 8 s432 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f433 : result 8 s433 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f434 : result 8 s434 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f435 : result 8 s435 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f436 : result 8 s436 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f437 : result 8 s437 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f438 : result 8 s438 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f439 : result 8 s439 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f440 : result 8 s440 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f441 : result 8 s441 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f442 : result 8 s442 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f443 : result 8 s443 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f444 : result 8 s444 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f445 : result 8 s445 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f446 : result 8 s446 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j401 : List SearchState := [s402,s403,s404,s405,s406,s407,s408,s409,s410,s411,s412,s413,s414,s415,s416,s417,s418,s419,s420,s421,s422,s423,s424,s425,s426,s427,s428,s429,s430,s431,s432,s433,s434,s435,s436,s437,s438,s439,s440,s441,s442,s443,s444,s445,s446]
theorem f401 : result 9 s401 = false := by
  apply coverResult (k := 6) (states := j401)
  · change j401.all (fun c => !(result 8 c)) = true
    simp only [j401, List.all_cons, List.all_nil, f402, f403, f404, f405, f406, f407, f408, f409, f410, f411, f412, f413, f414, f415, f416, f417, f418, f419, f420, f421, f422, f423, f424, f425, f426, f427, f428, f429, f430, f431, f432, f433, f434, f435, f436, f437, f438, f439, f440, f441, f442, f443, f444, f445, f446, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f448 : result 8 s448 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f449 : result 8 s449 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f450 : result 8 s450 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f451 : result 8 s451 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f452 : result 8 s452 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f453 : result 8 s453 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f454 : result 8 s454 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f455 : result 8 s455 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f456 : result 8 s456 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f457 : result 8 s457 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f458 : result 8 s458 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f459 : result 8 s459 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f460 : result 8 s460 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f461 : result 8 s461 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f462 : result 8 s462 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f463 : result 8 s463 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f464 : result 8 s464 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f465 : result 8 s465 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f466 : result 8 s466 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f467 : result 8 s467 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f468 : result 8 s468 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f469 : result 8 s469 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f470 : result 8 s470 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f471 : result 8 s471 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f472 : result 8 s472 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f473 : result 8 s473 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f474 : result 8 s474 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f475 : result 8 s475 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f476 : result 8 s476 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f477 : result 8 s477 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f478 : result 8 s478 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f479 : result 8 s479 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f480 : result 8 s480 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f481 : result 8 s481 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f482 : result 8 s482 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f483 : result 8 s483 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f484 : result 8 s484 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j447 : List SearchState := [s448,s449,s450,s451,s452,s453,s454,s455,s456,s457,s458,s459,s460,s461,s462,s463,s464,s465,s466,s467,s468,s469,s470,s471,s472,s473,s474,s475,s476,s477,s478,s479,s480,s481,s482,s483,s484]
theorem f447 : result 9 s447 = false := by
  apply coverResult (k := 6) (states := j447)
  · change j447.all (fun c => !(result 8 c)) = true
    simp only [j447, List.all_cons, List.all_nil, f448, f449, f450, f451, f452, f453, f454, f455, f456, f457, f458, f459, f460, f461, f462, f463, f464, f465, f466, f467, f468, f469, f470, f471, f472, f473, f474, f475, f476, f477, f478, f479, f480, f481, f482, f483, f484, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f486 : result 8 s486 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f487 : result 8 s487 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f488 : result 8 s488 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f489 : result 8 s489 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f490 : result 8 s490 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f491 : result 8 s491 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f492 : result 8 s492 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f493 : result 8 s493 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f494 : result 8 s494 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f495 : result 8 s495 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f496 : result 8 s496 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f497 : result 8 s497 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f498 : result 8 s498 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f499 : result 8 s499 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f500 : result 8 s500 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f501 : result 8 s501 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f502 : result 8 s502 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f503 : result 8 s503 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f504 : result 8 s504 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f505 : result 8 s505 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f506 : result 8 s506 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f507 : result 8 s507 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f508 : result 8 s508 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f509 : result 8 s509 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f510 : result 8 s510 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f511 : result 8 s511 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f512 : result 8 s512 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f513 : result 8 s513 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f514 : result 8 s514 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f515 : result 8 s515 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f516 : result 8 s516 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f517 : result 8 s517 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f518 : result 8 s518 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f519 : result 8 s519 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f520 : result 8 s520 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f521 : result 8 s521 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f522 : result 8 s522 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f523 : result 8 s523 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f524 : result 8 s524 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f525 : result 8 s525 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f526 : result 8 s526 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f527 : result 8 s527 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f528 : result 8 s528 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j485 : List SearchState := [s486,s487,s488,s489,s490,s491,s492,s493,s494,s495,s496,s497,s498,s499,s500,s501,s502,s503,s504,s505,s506,s507,s508,s509,s510,s511,s512,s513,s514,s515,s516,s517,s518,s519,s520,s521,s522,s523,s524,s525,s526,s527,s528]
theorem f485 : result 9 s485 = false := by
  apply coverResult (k := 6) (states := j485)
  · change j485.all (fun c => !(result 8 c)) = true
    simp only [j485, List.all_cons, List.all_nil, f486, f487, f488, f489, f490, f491, f492, f493, f494, f495, f496, f497, f498, f499, f500, f501, f502, f503, f504, f505, f506, f507, f508, f509, f510, f511, f512, f513, f514, f515, f516, f517, f518, f519, f520, f521, f522, f523, f524, f525, f526, f527, f528, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f530 : result 8 s530 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f531 : result 8 s531 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f532 : result 8 s532 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f533 : result 8 s533 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f534 : result 8 s534 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f535 : result 8 s535 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f536 : result 8 s536 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f537 : result 8 s537 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f538 : result 8 s538 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f539 : result 8 s539 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f540 : result 8 s540 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f541 : result 8 s541 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f542 : result 8 s542 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f543 : result 8 s543 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f544 : result 8 s544 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f545 : result 8 s545 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f546 : result 8 s546 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f547 : result 8 s547 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f548 : result 8 s548 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f549 : result 8 s549 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f550 : result 8 s550 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f551 : result 8 s551 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f552 : result 8 s552 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f553 : result 8 s553 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f554 : result 8 s554 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f555 : result 8 s555 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f556 : result 8 s556 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f557 : result 8 s557 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f558 : result 8 s558 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f559 : result 8 s559 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f560 : result 8 s560 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f561 : result 8 s561 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f562 : result 8 s562 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f563 : result 8 s563 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f564 : result 8 s564 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f565 : result 8 s565 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f566 : result 8 s566 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f567 : result 8 s567 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f568 : result 8 s568 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f569 : result 8 s569 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f570 : result 8 s570 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f571 : result 8 s571 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f572 : result 8 s572 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f573 : result 8 s573 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f574 : result 8 s574 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j529 : List SearchState := [s530,s531,s532,s533,s534,s535,s536,s537,s538,s539,s540,s541,s542,s543,s544,s545,s546,s547,s548,s549,s550,s551,s552,s553,s554,s555,s556,s557,s558,s559,s560,s561,s562,s563,s564,s565,s566,s567,s568,s569,s570,s571,s572,s573,s574]
theorem f529 : result 9 s529 = false := by
  apply coverResult (k := 6) (states := j529)
  · change j529.all (fun c => !(result 8 c)) = true
    simp only [j529, List.all_cons, List.all_nil, f530, f531, f532, f533, f534, f535, f536, f537, f538, f539, f540, f541, f542, f543, f544, f545, f546, f547, f548, f549, f550, f551, f552, f553, f554, f555, f556, f557, f558, f559, f560, f561, f562, f563, f564, f565, f566, f567, f568, f569, f570, f571, f572, f573, f574, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f576 : result 8 s576 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f577 : result 8 s577 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f578 : result 8 s578 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f580 : result 7 s580 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f581 : result 7 s581 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f582 : result 7 s582 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f583 : result 7 s583 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f584 : result 7 s584 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f585 : result 7 s585 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f586 : result 7 s586 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f587 : result 7 s587 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f588 : result 7 s588 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f589 : result 7 s589 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f590 : result 7 s590 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f591 : result 7 s591 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f592 : result 7 s592 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f593 : result 7 s593 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f594 : result 7 s594 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f595 : result 7 s595 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f596 : result 7 s596 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f597 : result 7 s597 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f598 : result 7 s598 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f599 : result 7 s599 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f600 : result 7 s600 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f601 : result 7 s601 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f602 : result 7 s602 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f603 : result 7 s603 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f604 : result 7 s604 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f605 : result 7 s605 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f606 : result 7 s606 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f607 : result 7 s607 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f608 : result 7 s608 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j579 : List SearchState := [s580,s581,s582,s583,s584,s585,s586,s587,s588,s589,s590,s591,s592,s593,s594,s595,s596,s597,s598,s599,s600,s601,s602,s603,s604,s605,s606,s607,s608]
theorem f579 : result 8 s579 = false := by
  apply coverResult (k := 5) (states := j579)
  · change j579.all (fun c => !(result 7 c)) = true
    simp only [j579, List.all_cons, List.all_nil, f580, f581, f582, f583, f584, f585, f586, f587, f588, f589, f590, f591, f592, f593, f594, f595, f596, f597, f598, f599, f600, f601, f602, f603, f604, f605, f606, f607, f608, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f609 : result 8 s609 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f610 : result 8 s610 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f611 : result 8 s611 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f612 : result 8 s612 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f613 : result 8 s613 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f614 : result 8 s614 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f615 : result 8 s615 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f616 : result 8 s616 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f617 : result 8 s617 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f618 : result 8 s618 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f619 : result 8 s619 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f620 : result 8 s620 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f621 : result 8 s621 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f622 : result 8 s622 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f624 : result 7 s624 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f625 : result 7 s625 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f626 : result 7 s626 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f627 : result 7 s627 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f628 : result 7 s628 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f629 : result 7 s629 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f630 : result 7 s630 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f631 : result 7 s631 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f632 : result 7 s632 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f633 : result 7 s633 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f634 : result 7 s634 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f635 : result 7 s635 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f636 : result 7 s636 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f637 : result 7 s637 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f638 : result 7 s638 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f639 : result 7 s639 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f640 : result 7 s640 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f641 : result 7 s641 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f642 : result 7 s642 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f643 : result 7 s643 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f644 : result 7 s644 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f645 : result 7 s645 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f646 : result 7 s646 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f647 : result 7 s647 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f648 : result 7 s648 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f649 : result 7 s649 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f650 : result 7 s650 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f651 : result 7 s651 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f652 : result 7 s652 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f653 : result 7 s653 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j623 : List SearchState := [s624,s625,s626,s627,s628,s629,s630,s631,s632,s633,s634,s635,s636,s637,s638,s639,s640,s641,s642,s643,s644,s645,s646,s647,s648,s649,s650,s651,s652,s653]
theorem f623 : result 8 s623 = false := by
  apply coverResult (k := 5) (states := j623)
  · change j623.all (fun c => !(result 7 c)) = true
    simp only [j623, List.all_cons, List.all_nil, f624, f625, f626, f627, f628, f629, f630, f631, f632, f633, f634, f635, f636, f637, f638, f639, f640, f641, f642, f643, f644, f645, f646, f647, f648, f649, f650, f651, f652, f653, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f654 : result 8 s654 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f655 : result 8 s655 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f656 : result 8 s656 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f657 : result 8 s657 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f658 : result 8 s658 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f660 : result 7 s660 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f661 : result 7 s661 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f662 : result 7 s662 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f663 : result 7 s663 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f664 : result 7 s664 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f665 : result 7 s665 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f666 : result 7 s666 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f667 : result 7 s667 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f668 : result 7 s668 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f669 : result 7 s669 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f670 : result 7 s670 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f671 : result 7 s671 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f672 : result 7 s672 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f673 : result 7 s673 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f674 : result 7 s674 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f675 : result 7 s675 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f676 : result 7 s676 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f677 : result 7 s677 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f678 : result 7 s678 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f679 : result 7 s679 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f680 : result 7 s680 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f681 : result 7 s681 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f682 : result 7 s682 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f683 : result 7 s683 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f684 : result 7 s684 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f685 : result 7 s685 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f686 : result 7 s686 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f687 : result 7 s687 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f688 : result 7 s688 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f689 : result 7 s689 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f690 : result 7 s690 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j659 : List SearchState := [s627,s660,s661,s662,s663,s664,s665,s666,s667,s668,s669,s670,s671,s672,s673,s674,s675,s676,s677,s678,s679,s680,s681,s682,s683,s684,s685,s686,s687,s688,s689,s690]
theorem f659 : result 8 s659 = false := by
  apply coverResult (k := 5) (states := j659)
  · change j659.all (fun c => !(result 7 c)) = true
    simp only [j659, List.all_cons, List.all_nil, f627, f660, f661, f662, f663, f664, f665, f666, f667, f668, f669, f670, f671, f672, f673, f674, f675, f676, f677, f678, f679, f680, f681, f682, f683, f684, f685, f686, f687, f688, f689, f690, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f691 : result 8 s691 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f692 : result 8 s692 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f693 : result 8 s693 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f694 : result 8 s694 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f695 : result 8 s695 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f697 : result 7 s697 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f698 : result 7 s698 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f699 : result 7 s699 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f700 : result 7 s700 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f701 : result 7 s701 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f702 : result 7 s702 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f703 : result 7 s703 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f704 : result 7 s704 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f705 : result 7 s705 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f706 : result 7 s706 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f707 : result 7 s707 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f708 : result 7 s708 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f709 : result 7 s709 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f710 : result 7 s710 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f711 : result 7 s711 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f712 : result 7 s712 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f713 : result 7 s713 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f714 : result 7 s714 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f715 : result 7 s715 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f716 : result 7 s716 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f717 : result 7 s717 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f718 : result 7 s718 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f719 : result 7 s719 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f720 : result 7 s720 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f721 : result 7 s721 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f722 : result 7 s722 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f723 : result 7 s723 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f724 : result 7 s724 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f725 : result 7 s725 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f726 : result 7 s726 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f727 : result 7 s727 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f728 : result 7 s728 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j696 : List SearchState := [s627,s697,s698,s699,s700,s701,s702,s703,s704,s705,s706,s707,s708,s709,s710,s711,s712,s713,s714,s715,s716,s717,s718,s719,s720,s721,s722,s723,s724,s725,s726,s727,s728]
theorem f696 : result 8 s696 = false := by
  apply coverResult (k := 5) (states := j696)
  · change j696.all (fun c => !(result 7 c)) = true
    simp only [j696, List.all_cons, List.all_nil, f627, f697, f698, f699, f700, f701, f702, f703, f704, f705, f706, f707, f708, f709, f710, f711, f712, f713, f714, f715, f716, f717, f718, f719, f720, f721, f722, f723, f724, f725, f726, f727, f728, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f729 : result 8 s729 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f730 : result 8 s730 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f731 : result 8 s731 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f732 : result 8 s732 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f733 : result 8 s733 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f734 : result 8 s734 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f735 : result 8 s735 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f736 : result 8 s736 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f737 : result 8 s737 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f738 : result 8 s738 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f739 : result 8 s739 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f740 : result 8 s740 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f741 : result 8 s741 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f742 : result 8 s742 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f743 : result 8 s743 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f744 : result 8 s744 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j575 : List SearchState := [s576,s577,s578,s579,s609,s610,s611,s612,s613,s614,s615,s616,s617,s618,s619,s620,s621,s622,s623,s654,s655,s656,s657,s658,s659,s691,s692,s693,s694,s695,s696,s729,s730,s731,s732,s733,s734,s735,s736,s737,s738,s739,s740,s741,s742,s743,s744]
theorem f575 : result 9 s575 = false := by
  apply coverResult (k := 6) (states := j575)
  · change j575.all (fun c => !(result 8 c)) = true
    simp only [j575, List.all_cons, List.all_nil, f576, f577, f578, f579, f609, f610, f611, f612, f613, f614, f615, f616, f617, f618, f619, f620, f621, f622, f623, f654, f655, f656, f657, f658, f659, f691, f692, f693, f694, f695, f696, f729, f730, f731, f732, f733, f734, f735, f736, f737, f738, f739, f740, f741, f742, f743, f744, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f746 : result 8 s746 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f747 : result 8 s747 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f748 : result 8 s748 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f749 : result 8 s749 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f750 : result 8 s750 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f752 : result 7 s752 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f753 : result 7 s753 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f754 : result 7 s754 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f755 : result 7 s755 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f756 : result 7 s756 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f757 : result 7 s757 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f758 : result 7 s758 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f759 : result 7 s759 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f760 : result 7 s760 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f761 : result 7 s761 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f762 : result 7 s762 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f763 : result 7 s763 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f764 : result 7 s764 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f765 : result 7 s765 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f766 : result 7 s766 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f767 : result 7 s767 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f768 : result 7 s768 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f769 : result 7 s769 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f770 : result 7 s770 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f771 : result 7 s771 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f772 : result 7 s772 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f773 : result 7 s773 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f774 : result 7 s774 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f775 : result 7 s775 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f776 : result 7 s776 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f777 : result 7 s777 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f778 : result 7 s778 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f779 : result 7 s779 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f780 : result 7 s780 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f781 : result 7 s781 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f782 : result 7 s782 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f783 : result 7 s783 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j751 : List SearchState := [s752,s753,s754,s755,s756,s757,s758,s759,s760,s761,s762,s763,s764,s765,s766,s767,s768,s769,s770,s771,s772,s773,s774,s775,s776,s777,s778,s779,s780,s781,s782,s783]
theorem f751 : result 8 s751 = false := by
  apply coverResult (k := 5) (states := j751)
  · change j751.all (fun c => !(result 7 c)) = true
    simp only [j751, List.all_cons, List.all_nil, f752, f753, f754, f755, f756, f757, f758, f759, f760, f761, f762, f763, f764, f765, f766, f767, f768, f769, f770, f771, f772, f773, f774, f775, f776, f777, f778, f779, f780, f781, f782, f783, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f784 : result 8 s784 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f785 : result 8 s785 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f786 : result 8 s786 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f787 : result 8 s787 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f788 : result 8 s788 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f790 : result 7 s790 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f791 : result 7 s791 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f792 : result 7 s792 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f793 : result 7 s793 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f794 : result 7 s794 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f795 : result 7 s795 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f796 : result 7 s796 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f797 : result 7 s797 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f798 : result 7 s798 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f799 : result 7 s799 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f800 : result 7 s800 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f801 : result 7 s801 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f802 : result 7 s802 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f803 : result 7 s803 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f804 : result 7 s804 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f805 : result 7 s805 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f806 : result 7 s806 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j789 : List SearchState := [s665,s666,s667,s790,s791,s792,s668,s669,s670,s671,s672,s673,s674,s675,s676,s627,s660,s661,s662,s663,s664,s793,s794,s795,s796,s797,s798,s799,s800,s801,s802,s803,s804,s805,s806]
theorem f789 : result 8 s789 = false := by
  apply coverResult (k := 5) (states := j789)
  · change j789.all (fun c => !(result 7 c)) = true
    simp only [j789, List.all_cons, List.all_nil, f665, f666, f667, f790, f791, f792, f668, f669, f670, f671, f672, f673, f674, f675, f676, f627, f660, f661, f662, f663, f664, f793, f794, f795, f796, f797, f798, f799, f800, f801, f802, f803, f804, f805, f806, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f807 : result 8 s807 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f808 : result 8 s808 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f809 : result 8 s809 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f810 : result 8 s810 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f812 : result 7 s812 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f813 : result 7 s813 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f814 : result 7 s814 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f815 : result 7 s815 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f816 : result 7 s816 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f817 : result 7 s817 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f818 : result 7 s818 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f819 : result 7 s819 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f820 : result 7 s820 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f821 : result 7 s821 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f822 : result 7 s822 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f823 : result 7 s823 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f824 : result 7 s824 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f825 : result 7 s825 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f826 : result 7 s826 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f827 : result 7 s827 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f828 : result 7 s828 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f829 : result 7 s829 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f830 : result 7 s830 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f831 : result 7 s831 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f832 : result 7 s832 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f833 : result 7 s833 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f834 : result 7 s834 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f835 : result 7 s835 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f836 : result 7 s836 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f837 : result 7 s837 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f838 : result 7 s838 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f839 : result 7 s839 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f840 : result 7 s840 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f841 : result 7 s841 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j811 : List SearchState := [s812,s813,s814,s815,s816,s817,s818,s819,s820,s821,s822,s823,s824,s825,s826,s827,s828,s829,s830,s831,s832,s833,s834,s835,s836,s837,s838,s839,s840,s841]
theorem f811 : result 8 s811 = false := by
  apply coverResult (k := 5) (states := j811)
  · change j811.all (fun c => !(result 7 c)) = true
    simp only [j811, List.all_cons, List.all_nil, f812, f813, f814, f815, f816, f817, f818, f819, f820, f821, f822, f823, f824, f825, f826, f827, f828, f829, f830, f831, f832, f833, f834, f835, f836, f837, f838, f839, f840, f841, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f842 : result 8 s842 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f843 : result 8 s843 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f844 : result 8 s844 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f845 : result 8 s845 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f846 : result 8 s846 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f847 : result 8 s847 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f848 : result 8 s848 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f849 : result 8 s849 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f850 : result 8 s850 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f851 : result 8 s851 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f852 : result 8 s852 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f854 : result 7 s854 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f855 : result 7 s855 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f856 : result 7 s856 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f857 : result 7 s857 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f858 : result 7 s858 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f859 : result 7 s859 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f860 : result 7 s860 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f861 : result 7 s861 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f862 : result 7 s862 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f863 : result 7 s863 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f864 : result 7 s864 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f865 : result 7 s865 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f866 : result 7 s866 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f867 : result 7 s867 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f868 : result 7 s868 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f869 : result 7 s869 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f870 : result 7 s870 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f871 : result 7 s871 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f872 : result 7 s872 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f873 : result 7 s873 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f874 : result 7 s874 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f875 : result 7 s875 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f876 : result 7 s876 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f877 : result 7 s877 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j853 : List SearchState := [s854,s855,s856,s857,s858,s859,s860,s861,s862,s863,s864,s865,s866,s867,s868,s869,s870,s871,s872,s873,s874,s875,s876,s877]
theorem f853 : result 8 s853 = false := by
  apply coverResult (k := 5) (states := j853)
  · change j853.all (fun c => !(result 7 c)) = true
    simp only [j853, List.all_cons, List.all_nil, f854, f855, f856, f857, f858, f859, f860, f861, f862, f863, f864, f865, f866, f867, f868, f869, f870, f871, f872, f873, f874, f875, f876, f877, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f878 : result 8 s878 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f879 : result 8 s879 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f880 : result 8 s880 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f881 : result 8 s881 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f882 : result 8 s882 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f883 : result 8 s883 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f884 : result 8 s884 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f886 : result 7 s886 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f887 : result 7 s887 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f888 : result 7 s888 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f889 : result 7 s889 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f890 : result 7 s890 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f891 : result 7 s891 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f892 : result 7 s892 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f893 : result 7 s893 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f894 : result 7 s894 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f895 : result 7 s895 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f896 : result 7 s896 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f897 : result 7 s897 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f898 : result 7 s898 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f899 : result 7 s899 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f900 : result 7 s900 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f901 : result 7 s901 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f902 : result 7 s902 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f903 : result 7 s903 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f904 : result 7 s904 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f905 : result 7 s905 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f906 : result 7 s906 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f907 : result 7 s907 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f908 : result 7 s908 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f909 : result 7 s909 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f910 : result 7 s910 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f911 : result 7 s911 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f912 : result 7 s912 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f913 : result 7 s913 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f914 : result 7 s914 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f915 : result 7 s915 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f916 : result 7 s916 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j885 : List SearchState := [s886,s887,s888,s889,s890,s891,s892,s893,s894,s895,s896,s897,s898,s899,s900,s901,s902,s903,s904,s905,s906,s907,s908,s909,s910,s911,s912,s913,s914,s915,s916]
theorem f885 : result 8 s885 = false := by
  apply coverResult (k := 5) (states := j885)
  · change j885.all (fun c => !(result 7 c)) = true
    simp only [j885, List.all_cons, List.all_nil, f886, f887, f888, f889, f890, f891, f892, f893, f894, f895, f896, f897, f898, f899, f900, f901, f902, f903, f904, f905, f906, f907, f908, f909, f910, f911, f912, f913, f914, f915, f916, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f917 : result 8 s917 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f918 : result 8 s918 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f919 : result 8 s919 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f920 : result 8 s920 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f921 : result 8 s921 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j745 : List SearchState := [s746,s747,s748,s749,s750,s751,s784,s785,s786,s787,s788,s789,s807,s808,s809,s810,s811,s842,s843,s844,s845,s846,s847,s848,s849,s850,s851,s852,s853,s878,s879,s880,s881,s882,s883,s884,s885,s917,s918,s919,s920,s921]
theorem f745 : result 9 s745 = false := by
  apply coverResult (k := 6) (states := j745)
  · change j745.all (fun c => !(result 8 c)) = true
    simp only [j745, List.all_cons, List.all_nil, f746, f747, f748, f749, f750, f751, f784, f785, f786, f787, f788, f789, f807, f808, f809, f810, f811, f842, f843, f844, f845, f846, f847, f848, f849, f850, f851, f852, f853, f878, f879, f880, f881, f882, f883, f884, f885, f917, f918, f919, f920, f921, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f923 : result 8 s923 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f924 : result 8 s924 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f925 : result 8 s925 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f926 : result 8 s926 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f927 : result 8 s927 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f928 : result 8 s928 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f929 : result 8 s929 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f930 : result 8 s930 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f931 : result 8 s931 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f932 : result 8 s932 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f933 : result 8 s933 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f934 : result 8 s934 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f935 : result 8 s935 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f936 : result 8 s936 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f937 : result 8 s937 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f938 : result 8 s938 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f939 : result 8 s939 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f940 : result 8 s940 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f941 : result 8 s941 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f942 : result 8 s942 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f943 : result 8 s943 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f944 : result 8 s944 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f945 : result 8 s945 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f946 : result 8 s946 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f947 : result 8 s947 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f948 : result 8 s948 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f949 : result 8 s949 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f950 : result 8 s950 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f951 : result 8 s951 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f952 : result 8 s952 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f953 : result 8 s953 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f954 : result 8 s954 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f955 : result 8 s955 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f956 : result 8 s956 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f957 : result 8 s957 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f958 : result 8 s958 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f959 : result 8 s959 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f960 : result 8 s960 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f961 : result 8 s961 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f962 : result 8 s962 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f963 : result 8 s963 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f964 : result 8 s964 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f965 : result 8 s965 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f966 : result 8 s966 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f967 : result 8 s967 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f968 : result 8 s968 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f969 : result 8 s969 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f970 : result 8 s970 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f971 : result 8 s971 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f972 : result 8 s972 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f974 : result 7 s974 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f975 : result 7 s975 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f976 : result 7 s976 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f977 : result 7 s977 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f978 : result 7 s978 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f979 : result 7 s979 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f980 : result 7 s980 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f981 : result 7 s981 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f982 : result 7 s982 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f983 : result 7 s983 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f984 : result 7 s984 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f985 : result 7 s985 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f986 : result 7 s986 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f987 : result 7 s987 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f988 : result 7 s988 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f989 : result 7 s989 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f990 : result 7 s990 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f991 : result 7 s991 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f992 : result 7 s992 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f993 : result 7 s993 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f994 : result 7 s994 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f995 : result 7 s995 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f996 : result 7 s996 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f997 : result 7 s997 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f998 : result 7 s998 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f999 : result 7 s999 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1000 : result 7 s1000 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1001 : result 7 s1001 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1002 : result 7 s1002 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1003 : result 7 s1003 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1004 : result 7 s1004 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1005 : result 7 s1005 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1006 : result 7 s1006 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1007 : result 7 s1007 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j973 : List SearchState := [s974,s975,s976,s977,s978,s979,s980,s981,s982,s983,s984,s985,s986,s987,s988,s989,s990,s991,s992,s993,s994,s995,s996,s997,s998,s999,s1000,s1001,s1002,s1003,s1004,s1005,s1006,s1007]
theorem f973 : result 8 s973 = false := by
  apply coverResult (k := 5) (states := j973)
  · change j973.all (fun c => !(result 7 c)) = true
    simp only [j973, List.all_cons, List.all_nil, f974, f975, f976, f977, f978, f979, f980, f981, f982, f983, f984, f985, f986, f987, f988, f989, f990, f991, f992, f993, f994, f995, f996, f997, f998, f999, f1000, f1001, f1002, f1003, f1004, f1005, f1006, f1007, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1008 : result 8 s1008 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1009 : result 8 s1009 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1010 : result 8 s1010 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1011 : result 8 s1011 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1012 : result 8 s1012 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1013 : result 8 s1013 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1014 : result 8 s1014 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j922 : List SearchState := [s923,s924,s925,s926,s927,s459,s928,s929,s930,s931,s932,s933,s934,s935,s936,s937,s938,s939,s940,s941,s942,s943,s944,s945,s946,s947,s948,s949,s950,s951,s952,s953,s954,s955,s956,s957,s958,s959,s960,s961,s962,s963,s964,s965,s966,s967,s968,s969,s970,s971,s972,s973,s1008,s1009,s1010,s1011,s1012,s1013,s1014]
theorem f922 : result 9 s922 = false := by
  apply coverResult (k := 6) (states := j922)
  · change j922.all (fun c => !(result 8 c)) = true
    simp only [j922, List.all_cons, List.all_nil, f923, f924, f925, f926, f927, f459, f928, f929, f930, f931, f932, f933, f934, f935, f936, f937, f938, f939, f940, f941, f942, f943, f944, f945, f946, f947, f948, f949, f950, f951, f952, f953, f954, f955, f956, f957, f958, f959, f960, f961, f962, f963, f964, f965, f966, f967, f968, f969, f970, f971, f972, f973, f1008, f1009, f1010, f1011, f1012, f1013, f1014, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1016 : result 8 s1016 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1017 : result 8 s1017 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1018 : result 8 s1018 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1019 : result 8 s1019 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1020 : result 8 s1020 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1021 : result 8 s1021 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1022 : result 8 s1022 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1023 : result 8 s1023 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1024 : result 8 s1024 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1025 : result 8 s1025 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1026 : result 8 s1026 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1027 : result 8 s1027 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1028 : result 8 s1028 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1029 : result 8 s1029 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1030 : result 8 s1030 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1031 : result 8 s1031 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1032 : result 8 s1032 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1033 : result 8 s1033 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1034 : result 8 s1034 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1035 : result 8 s1035 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1036 : result 8 s1036 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1037 : result 8 s1037 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1038 : result 8 s1038 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1039 : result 8 s1039 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1040 : result 8 s1040 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1041 : result 8 s1041 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1042 : result 8 s1042 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1043 : result 8 s1043 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1044 : result 8 s1044 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1045 : result 8 s1045 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1046 : result 8 s1046 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1047 : result 8 s1047 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1048 : result 8 s1048 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1049 : result 8 s1049 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1050 : result 8 s1050 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1051 : result 8 s1051 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1052 : result 8 s1052 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1053 : result 8 s1053 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1054 : result 8 s1054 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1055 : result 8 s1055 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1056 : result 8 s1056 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1057 : result 8 s1057 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1058 : result 8 s1058 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1059 : result 8 s1059 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1060 : result 8 s1060 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1061 : result 8 s1061 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1062 : result 8 s1062 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1063 : result 8 s1063 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1064 : result 8 s1064 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1065 : result 8 s1065 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1066 : result 8 s1066 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1067 : result 8 s1067 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j1015 : List SearchState := [s1016,s1017,s1018,s1019,s1020,s1021,s1022,s1023,s1024,s1025,s1026,s1027,s1028,s1029,s1030,s1031,s1032,s1033,s1034,s1035,s1036,s1037,s1038,s1039,s1040,s1041,s1042,s1043,s1044,s1045,s1046,s1047,s1048,s1049,s1050,s1051,s1052,s1053,s1054,s1055,s1056,s1057,s1058,s1059,s1060,s1061,s1062,s1063,s1064,s1065,s1066,s1067]
theorem f1015 : result 9 s1015 = false := by
  apply coverResult (k := 6) (states := j1015)
  · change j1015.all (fun c => !(result 8 c)) = true
    simp only [j1015, List.all_cons, List.all_nil, f1016, f1017, f1018, f1019, f1020, f1021, f1022, f1023, f1024, f1025, f1026, f1027, f1028, f1029, f1030, f1031, f1032, f1033, f1034, f1035, f1036, f1037, f1038, f1039, f1040, f1041, f1042, f1043, f1044, f1045, f1046, f1047, f1048, f1049, f1050, f1051, f1052, f1053, f1054, f1055, f1056, f1057, f1058, f1059, f1060, f1061, f1062, f1063, f1064, f1065, f1066, f1067, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1069 : result 8 s1069 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1070 : result 8 s1070 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1071 : result 8 s1071 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1072 : result 8 s1072 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1073 : result 8 s1073 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1074 : result 8 s1074 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1075 : result 8 s1075 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1076 : result 8 s1076 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1077 : result 8 s1077 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1078 : result 8 s1078 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1079 : result 8 s1079 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1080 : result 8 s1080 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1081 : result 8 s1081 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1082 : result 8 s1082 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1083 : result 8 s1083 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1084 : result 8 s1084 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1085 : result 8 s1085 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1086 : result 8 s1086 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1087 : result 8 s1087 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1088 : result 8 s1088 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1089 : result 8 s1089 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1090 : result 8 s1090 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1091 : result 8 s1091 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1092 : result 8 s1092 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1093 : result 8 s1093 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1094 : result 8 s1094 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1095 : result 8 s1095 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1096 : result 8 s1096 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1097 : result 8 s1097 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1098 : result 8 s1098 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1099 : result 8 s1099 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1100 : result 8 s1100 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1101 : result 8 s1101 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1102 : result 8 s1102 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1103 : result 8 s1103 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1104 : result 8 s1104 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1105 : result 8 s1105 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1106 : result 8 s1106 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1107 : result 8 s1107 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1108 : result 8 s1108 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1109 : result 8 s1109 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j1068 : List SearchState := [s1069,s1070,s1071,s1072,s1073,s1074,s1075,s1076,s1077,s1078,s1079,s1080,s1081,s1082,s1083,s1084,s1085,s1086,s1087,s1088,s1089,s1090,s1091,s1092,s1093,s1094,s1095,s1096,s1097,s1098,s1099,s1100,s1101,s1102,s1103,s1104,s1105,s1106,s1107,s1108,s1109]
theorem f1068 : result 9 s1068 = false := by
  apply coverResult (k := 6) (states := j1068)
  · change j1068.all (fun c => !(result 8 c)) = true
    simp only [j1068, List.all_cons, List.all_nil, f1069, f1070, f1071, f1072, f1073, f1074, f1075, f1076, f1077, f1078, f1079, f1080, f1081, f1082, f1083, f1084, f1085, f1086, f1087, f1088, f1089, f1090, f1091, f1092, f1093, f1094, f1095, f1096, f1097, f1098, f1099, f1100, f1101, f1102, f1103, f1104, f1105, f1106, f1107, f1108, f1109, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1111 : result 8 s1111 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1112 : result 8 s1112 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1113 : result 8 s1113 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1114 : result 8 s1114 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1115 : result 8 s1115 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1116 : result 8 s1116 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1117 : result 8 s1117 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1118 : result 8 s1118 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1119 : result 8 s1119 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1120 : result 8 s1120 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1121 : result 8 s1121 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1122 : result 8 s1122 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1123 : result 8 s1123 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1124 : result 8 s1124 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1125 : result 8 s1125 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1126 : result 8 s1126 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1127 : result 8 s1127 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1128 : result 8 s1128 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1129 : result 8 s1129 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1130 : result 8 s1130 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1131 : result 8 s1131 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1132 : result 8 s1132 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1133 : result 8 s1133 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1134 : result 8 s1134 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1135 : result 8 s1135 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1136 : result 8 s1136 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1137 : result 8 s1137 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1138 : result 8 s1138 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1139 : result 8 s1139 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1140 : result 8 s1140 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1141 : result 8 s1141 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1142 : result 8 s1142 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1143 : result 8 s1143 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1144 : result 8 s1144 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1145 : result 8 s1145 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1146 : result 8 s1146 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1147 : result 8 s1147 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1148 : result 8 s1148 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1149 : result 8 s1149 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1150 : result 8 s1150 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1151 : result 8 s1151 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j1110 : List SearchState := [s1111,s1112,s1113,s1114,s1115,s1116,s1117,s1118,s1119,s1120,s1121,s1122,s1123,s1124,s1125,s1126,s1127,s1128,s1129,s1130,s1131,s1132,s1133,s1134,s1135,s1136,s1137,s1138,s1139,s1140,s1141,s1142,s1143,s1144,s1145,s1146,s1147,s1148,s1149,s1150,s1151]
theorem f1110 : result 9 s1110 = false := by
  apply coverResult (k := 6) (states := j1110)
  · change j1110.all (fun c => !(result 8 c)) = true
    simp only [j1110, List.all_cons, List.all_nil, f1111, f1112, f1113, f1114, f1115, f1116, f1117, f1118, f1119, f1120, f1121, f1122, f1123, f1124, f1125, f1126, f1127, f1128, f1129, f1130, f1131, f1132, f1133, f1134, f1135, f1136, f1137, f1138, f1139, f1140, f1141, f1142, f1143, f1144, f1145, f1146, f1147, f1148, f1149, f1150, f1151, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1153 : result 8 s1153 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1154 : result 8 s1154 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1155 : result 8 s1155 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1156 : result 8 s1156 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1158 : result 7 s1158 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1159 : result 7 s1159 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1160 : result 7 s1160 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1161 : result 7 s1161 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1162 : result 7 s1162 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1163 : result 7 s1163 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1164 : result 7 s1164 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1165 : result 7 s1165 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1166 : result 7 s1166 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1167 : result 7 s1167 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1168 : result 7 s1168 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1169 : result 7 s1169 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1170 : result 7 s1170 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1171 : result 7 s1171 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1172 : result 7 s1172 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1173 : result 7 s1173 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1174 : result 7 s1174 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1175 : result 7 s1175 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1176 : result 7 s1176 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1177 : result 7 s1177 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1178 : result 7 s1178 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1179 : result 7 s1179 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1180 : result 7 s1180 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1181 : result 7 s1181 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1182 : result 7 s1182 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1183 : result 7 s1183 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1184 : result 7 s1184 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1185 : result 7 s1185 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1186 : result 7 s1186 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1187 : result 7 s1187 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1188 : result 7 s1188 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1189 : result 7 s1189 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1190 : result 7 s1190 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j1157 : List SearchState := [s1158,s1159,s1160,s1161,s1162,s1163,s1164,s1165,s1166,s1167,s1168,s1169,s1170,s1171,s1172,s624,s1173,s1174,s700,s1175,s1176,s1177,s1178,s1179,s1180,s1181,s1182,s1183,s1184,s1185,s1186,s1187,s1188,s1189,s1190]
theorem f1157 : result 8 s1157 = false := by
  apply coverResult (k := 5) (states := j1157)
  · change j1157.all (fun c => !(result 7 c)) = true
    simp only [j1157, List.all_cons, List.all_nil, f1158, f1159, f1160, f1161, f1162, f1163, f1164, f1165, f1166, f1167, f1168, f1169, f1170, f1171, f1172, f624, f1173, f1174, f700, f1175, f1176, f1177, f1178, f1179, f1180, f1181, f1182, f1183, f1184, f1185, f1186, f1187, f1188, f1189, f1190, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1191 : result 8 s1191 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1192 : result 8 s1192 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1193 : result 8 s1193 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1194 : result 8 s1194 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1195 : result 8 s1195 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1196 : result 8 s1196 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1198 : result 7 s1198 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1199 : result 7 s1199 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1200 : result 7 s1200 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1201 : result 7 s1201 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1202 : result 7 s1202 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1203 : result 7 s1203 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1204 : result 7 s1204 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1205 : result 7 s1205 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1206 : result 7 s1206 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1207 : result 7 s1207 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1208 : result 7 s1208 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1209 : result 7 s1209 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1210 : result 7 s1210 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1211 : result 7 s1211 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1212 : result 7 s1212 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1213 : result 7 s1213 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1214 : result 7 s1214 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1215 : result 7 s1215 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1216 : result 7 s1216 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1217 : result 7 s1217 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1218 : result 7 s1218 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1219 : result 7 s1219 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1220 : result 7 s1220 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1221 : result 7 s1221 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1222 : result 7 s1222 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1223 : result 7 s1223 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1224 : result 7 s1224 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1225 : result 7 s1225 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1226 : result 7 s1226 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1227 : result 7 s1227 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1228 : result 7 s1228 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1229 : result 7 s1229 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1230 : result 7 s1230 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1231 : result 7 s1231 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1232 : result 7 s1232 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j1197 : List SearchState := [s1198,s1199,s1200,s1201,s1202,s1203,s1204,s1205,s1206,s1207,s1208,s1209,s1210,s1211,s1212,s1213,s1214,s1215,s1216,s1217,s1218,s1219,s1220,s1221,s1222,s1223,s1224,s1225,s1226,s1227,s1228,s1229,s1230,s1231,s1232]
theorem f1197 : result 8 s1197 = false := by
  apply coverResult (k := 5) (states := j1197)
  · change j1197.all (fun c => !(result 7 c)) = true
    simp only [j1197, List.all_cons, List.all_nil, f1198, f1199, f1200, f1201, f1202, f1203, f1204, f1205, f1206, f1207, f1208, f1209, f1210, f1211, f1212, f1213, f1214, f1215, f1216, f1217, f1218, f1219, f1220, f1221, f1222, f1223, f1224, f1225, f1226, f1227, f1228, f1229, f1230, f1231, f1232, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1233 : result 8 s1233 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1234 : result 8 s1234 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1235 : result 8 s1235 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1236 : result 8 s1236 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1238 : result 7 s1238 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1239 : result 7 s1239 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1240 : result 7 s1240 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1241 : result 7 s1241 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1242 : result 7 s1242 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1243 : result 7 s1243 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1244 : result 7 s1244 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1245 : result 7 s1245 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1246 : result 7 s1246 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1247 : result 7 s1247 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1248 : result 7 s1248 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1249 : result 7 s1249 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1250 : result 7 s1250 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1251 : result 7 s1251 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1252 : result 7 s1252 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1253 : result 7 s1253 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1254 : result 7 s1254 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1255 : result 7 s1255 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1256 : result 7 s1256 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1257 : result 7 s1257 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1258 : result 7 s1258 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1259 : result 7 s1259 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1260 : result 7 s1260 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1261 : result 7 s1261 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1262 : result 7 s1262 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1263 : result 7 s1263 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1264 : result 7 s1264 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1265 : result 7 s1265 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1266 : result 7 s1266 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1267 : result 7 s1267 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j1237 : List SearchState := [s1238,s1239,s1240,s1241,s1242,s1243,s1244,s1245,s1246,s1247,s1248,s1249,s1250,s1251,s1252,s1253,s1254,s1255,s1256,s1257,s1258,s1259,s1260,s1261,s1262,s1263,s1264,s1265,s1266,s1267]
theorem f1237 : result 8 s1237 = false := by
  apply coverResult (k := 5) (states := j1237)
  · change j1237.all (fun c => !(result 7 c)) = true
    simp only [j1237, List.all_cons, List.all_nil, f1238, f1239, f1240, f1241, f1242, f1243, f1244, f1245, f1246, f1247, f1248, f1249, f1250, f1251, f1252, f1253, f1254, f1255, f1256, f1257, f1258, f1259, f1260, f1261, f1262, f1263, f1264, f1265, f1266, f1267, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1268 : result 8 s1268 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1269 : result 8 s1269 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1270 : result 8 s1270 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1271 : result 8 s1271 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1272 : result 8 s1272 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1273 : result 8 s1273 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1274 : result 8 s1274 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1275 : result 8 s1275 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1276 : result 8 s1276 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1277 : result 8 s1277 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1278 : result 8 s1278 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1279 : result 8 s1279 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1280 : result 8 s1280 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1281 : result 8 s1281 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j1152 : List SearchState := [s1153,s1154,s1155,s1156,s1157,s1191,s1192,s1193,s1194,s1195,s1196,s1197,s1233,s1234,s1235,s1236,s1237,s1268,s1269,s1270,s1271,s1272,s1273,s1274,s1275,s1276,s1277,s1278,s1279,s1280,s1281]
theorem f1152 : result 9 s1152 = false := by
  apply coverResult (k := 6) (states := j1152)
  · change j1152.all (fun c => !(result 8 c)) = true
    simp only [j1152, List.all_cons, List.all_nil, f1153, f1154, f1155, f1156, f1157, f1191, f1192, f1193, f1194, f1195, f1196, f1197, f1233, f1234, f1235, f1236, f1237, f1268, f1269, f1270, f1271, f1272, f1273, f1274, f1275, f1276, f1277, f1278, f1279, f1280, f1281, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1283 : result 8 s1283 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1284 : result 8 s1284 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1285 : result 8 s1285 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1286 : result 8 s1286 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1287 : result 8 s1287 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1288 : result 8 s1288 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1289 : result 8 s1289 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1290 : result 8 s1290 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1291 : result 8 s1291 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1292 : result 8 s1292 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1293 : result 8 s1293 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1294 : result 8 s1294 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1295 : result 8 s1295 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1296 : result 8 s1296 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1297 : result 8 s1297 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1298 : result 8 s1298 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1299 : result 8 s1299 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1300 : result 8 s1300 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1301 : result 8 s1301 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1302 : result 8 s1302 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1303 : result 8 s1303 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1304 : result 8 s1304 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1305 : result 8 s1305 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1306 : result 8 s1306 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1307 : result 8 s1307 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1308 : result 8 s1308 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1309 : result 8 s1309 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1310 : result 8 s1310 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1311 : result 8 s1311 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1312 : result 8 s1312 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1313 : result 8 s1313 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1314 : result 8 s1314 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1315 : result 8 s1315 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1316 : result 8 s1316 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1317 : result 8 s1317 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1318 : result 8 s1318 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1319 : result 8 s1319 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j1282 : List SearchState := [s1283,s1284,s1285,s1286,s1287,s1288,s1289,s1290,s1291,s1292,s1293,s1294,s1295,s1296,s1297,s1298,s1299,s1300,s1301,s1302,s1303,s1304,s1305,s1306,s1307,s1308,s1309,s1310,s1311,s1312,s1313,s1314,s1315,s1316,s1317,s1318,s1319]
theorem f1282 : result 9 s1282 = false := by
  apply coverResult (k := 6) (states := j1282)
  · change j1282.all (fun c => !(result 8 c)) = true
    simp only [j1282, List.all_cons, List.all_nil, f1283, f1284, f1285, f1286, f1287, f1288, f1289, f1290, f1291, f1292, f1293, f1294, f1295, f1296, f1297, f1298, f1299, f1300, f1301, f1302, f1303, f1304, f1305, f1306, f1307, f1308, f1309, f1310, f1311, f1312, f1313, f1314, f1315, f1316, f1317, f1318, f1319, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1321 : result 8 s1321 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1322 : result 8 s1322 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1323 : result 8 s1323 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1324 : result 8 s1324 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1325 : result 8 s1325 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1326 : result 8 s1326 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1327 : result 8 s1327 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1328 : result 8 s1328 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1329 : result 8 s1329 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1330 : result 8 s1330 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1331 : result 8 s1331 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1332 : result 8 s1332 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1333 : result 8 s1333 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1334 : result 8 s1334 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1335 : result 8 s1335 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1336 : result 8 s1336 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1337 : result 8 s1337 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1338 : result 8 s1338 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1339 : result 8 s1339 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1340 : result 8 s1340 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1341 : result 8 s1341 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1342 : result 8 s1342 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1343 : result 8 s1343 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1344 : result 8 s1344 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1345 : result 8 s1345 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1346 : result 8 s1346 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1347 : result 8 s1347 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1348 : result 8 s1348 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1349 : result 8 s1349 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1350 : result 8 s1350 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1351 : result 8 s1351 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1352 : result 8 s1352 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1353 : result 8 s1353 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1354 : result 8 s1354 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1355 : result 8 s1355 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1356 : result 8 s1356 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1357 : result 8 s1357 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1358 : result 8 s1358 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j1320 : List SearchState := [s1321,s1322,s1323,s1324,s1325,s1326,s1327,s1328,s1329,s1330,s1331,s1332,s1333,s1334,s1335,s1336,s1337,s1338,s1339,s1340,s1341,s1342,s1343,s1344,s1345,s1346,s1347,s1348,s1349,s1350,s1351,s1352,s1353,s1354,s1355,s1356,s1357,s1358]
theorem f1320 : result 9 s1320 = false := by
  apply coverResult (k := 6) (states := j1320)
  · change j1320.all (fun c => !(result 8 c)) = true
    simp only [j1320, List.all_cons, List.all_nil, f1321, f1322, f1323, f1324, f1325, f1326, f1327, f1328, f1329, f1330, f1331, f1332, f1333, f1334, f1335, f1336, f1337, f1338, f1339, f1340, f1341, f1342, f1343, f1344, f1345, f1346, f1347, f1348, f1349, f1350, f1351, f1352, f1353, f1354, f1355, f1356, f1357, f1358, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1360 : result 8 s1360 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1361 : result 8 s1361 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1362 : result 8 s1362 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1363 : result 8 s1363 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1364 : result 8 s1364 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1365 : result 8 s1365 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1366 : result 8 s1366 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1367 : result 8 s1367 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1368 : result 8 s1368 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1369 : result 8 s1369 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1370 : result 8 s1370 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1371 : result 8 s1371 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1372 : result 8 s1372 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1373 : result 8 s1373 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1374 : result 8 s1374 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1376 : result 7 s1376 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1377 : result 7 s1377 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1378 : result 7 s1378 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1379 : result 7 s1379 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1380 : result 7 s1380 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1381 : result 7 s1381 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1382 : result 7 s1382 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1383 : result 7 s1383 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1384 : result 7 s1384 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1385 : result 7 s1385 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1386 : result 7 s1386 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1387 : result 7 s1387 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1388 : result 7 s1388 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1389 : result 7 s1389 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1390 : result 7 s1390 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1391 : result 7 s1391 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1392 : result 7 s1392 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1393 : result 7 s1393 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1394 : result 7 s1394 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1395 : result 7 s1395 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1396 : result 7 s1396 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1397 : result 7 s1397 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1398 : result 7 s1398 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1399 : result 7 s1399 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1400 : result 7 s1400 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1401 : result 7 s1401 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1402 : result 7 s1402 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1403 : result 7 s1403 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1404 : result 7 s1404 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1405 : result 7 s1405 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j1375 : List SearchState := [s1376,s1377,s1378,s1379,s1380,s1381,s1382,s1383,s1384,s1385,s1386,s1387,s1388,s1389,s1390,s1391,s1392,s1393,s1394,s1395,s1396,s1397,s1398,s1399,s1400,s1401,s1402,s1403,s1404,s1405]
theorem f1375 : result 8 s1375 = false := by
  apply coverResult (k := 5) (states := j1375)
  · change j1375.all (fun c => !(result 7 c)) = true
    simp only [j1375, List.all_cons, List.all_nil, f1376, f1377, f1378, f1379, f1380, f1381, f1382, f1383, f1384, f1385, f1386, f1387, f1388, f1389, f1390, f1391, f1392, f1393, f1394, f1395, f1396, f1397, f1398, f1399, f1400, f1401, f1402, f1403, f1404, f1405, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1406 : result 8 s1406 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1407 : result 8 s1407 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1408 : result 8 s1408 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1409 : result 8 s1409 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1410 : result 8 s1410 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1411 : result 8 s1411 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1413 : result 7 s1413 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1414 : result 7 s1414 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1415 : result 7 s1415 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1416 : result 7 s1416 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1417 : result 7 s1417 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1418 : result 7 s1418 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1419 : result 7 s1419 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1420 : result 7 s1420 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1421 : result 7 s1421 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1422 : result 7 s1422 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1423 : result 7 s1423 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1424 : result 7 s1424 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1425 : result 7 s1425 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1426 : result 7 s1426 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j1412 : List SearchState := [s1413,s1414,s1415,s1416,s1417,s1418,s1419,s1420,s1421,s1422,s1423,s1424,s1425,s1426]
theorem f1412 : result 8 s1412 = false := by
  apply coverResult (k := 5) (states := j1412)
  · change j1412.all (fun c => !(result 7 c)) = true
    simp only [j1412, List.all_cons, List.all_nil, f1413, f1414, f1415, f1416, f1417, f1418, f1419, f1420, f1421, f1422, f1423, f1424, f1425, f1426, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1427 : result 8 s1427 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1428 : result 8 s1428 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1429 : result 8 s1429 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1430 : result 8 s1430 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1431 : result 8 s1431 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1432 : result 8 s1432 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1433 : result 8 s1433 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j1359 : List SearchState := [s1360,s1361,s1362,s1363,s1364,s459,s1365,s1366,s1367,s1368,s1369,s1370,s1333,s1371,s1372,s1373,s1374,s1375,s1406,s1407,s1408,s1409,s1410,s1411,s1412,s1427,s1428,s1429,s1430,s1431,s1432,s1433]
theorem f1359 : result 9 s1359 = false := by
  apply coverResult (k := 6) (states := j1359)
  · change j1359.all (fun c => !(result 8 c)) = true
    simp only [j1359, List.all_cons, List.all_nil, f1360, f1361, f1362, f1363, f1364, f459, f1365, f1366, f1367, f1368, f1369, f1370, f1333, f1371, f1372, f1373, f1374, f1375, f1406, f1407, f1408, f1409, f1410, f1411, f1412, f1427, f1428, f1429, f1430, f1431, f1432, f1433, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1435 : result 8 s1435 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1436 : result 8 s1436 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1437 : result 8 s1437 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1438 : result 8 s1438 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1439 : result 8 s1439 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1440 : result 8 s1440 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1441 : result 8 s1441 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1442 : result 8 s1442 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1443 : result 8 s1443 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1444 : result 8 s1444 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1445 : result 8 s1445 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1446 : result 8 s1446 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1447 : result 8 s1447 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1448 : result 8 s1448 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1449 : result 8 s1449 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1450 : result 8 s1450 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1451 : result 8 s1451 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1452 : result 8 s1452 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1453 : result 8 s1453 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1454 : result 8 s1454 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1455 : result 8 s1455 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1456 : result 8 s1456 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1457 : result 8 s1457 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1458 : result 8 s1458 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1459 : result 8 s1459 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1460 : result 8 s1460 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1461 : result 8 s1461 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1462 : result 8 s1462 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1463 : result 8 s1463 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1464 : result 8 s1464 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1465 : result 8 s1465 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1466 : result 8 s1466 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1467 : result 8 s1467 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1468 : result 8 s1468 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1469 : result 8 s1469 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1470 : result 8 s1470 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1471 : result 8 s1471 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1472 : result 8 s1472 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1473 : result 8 s1473 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1474 : result 8 s1474 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1475 : result 8 s1475 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1476 : result 8 s1476 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1477 : result 8 s1477 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1478 : result 8 s1478 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1479 : result 8 s1479 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1480 : result 8 s1480 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j1434 : List SearchState := [s1435,s1436,s1437,s1438,s1439,s1440,s1441,s1442,s1443,s1444,s1445,s1446,s1447,s1448,s1449,s1450,s1451,s1452,s1453,s1454,s1455,s1456,s1457,s1458,s1459,s1460,s1461,s1462,s1463,s1464,s1465,s1466,s1467,s1468,s1469,s1470,s1471,s1472,s1473,s1474,s1475,s1476,s1477,s1478,s1479,s1480]
theorem f1434 : result 9 s1434 = false := by
  apply coverResult (k := 6) (states := j1434)
  · change j1434.all (fun c => !(result 8 c)) = true
    simp only [j1434, List.all_cons, List.all_nil, f1435, f1436, f1437, f1438, f1439, f1440, f1441, f1442, f1443, f1444, f1445, f1446, f1447, f1448, f1449, f1450, f1451, f1452, f1453, f1454, f1455, f1456, f1457, f1458, f1459, f1460, f1461, f1462, f1463, f1464, f1465, f1466, f1467, f1468, f1469, f1470, f1471, f1472, f1473, f1474, f1475, f1476, f1477, f1478, f1479, f1480, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1482 : result 8 s1482 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1483 : result 8 s1483 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1484 : result 8 s1484 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1485 : result 8 s1485 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1486 : result 8 s1486 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1487 : result 8 s1487 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1488 : result 8 s1488 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1489 : result 8 s1489 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1490 : result 8 s1490 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1491 : result 8 s1491 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1492 : result 8 s1492 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1493 : result 8 s1493 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1494 : result 8 s1494 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1495 : result 8 s1495 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1496 : result 8 s1496 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1497 : result 8 s1497 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1498 : result 8 s1498 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1499 : result 8 s1499 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1500 : result 8 s1500 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1501 : result 8 s1501 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1502 : result 8 s1502 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1503 : result 8 s1503 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1504 : result 8 s1504 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1505 : result 8 s1505 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1506 : result 8 s1506 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1507 : result 8 s1507 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1508 : result 8 s1508 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1509 : result 8 s1509 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1510 : result 8 s1510 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1511 : result 8 s1511 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1512 : result 8 s1512 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1513 : result 8 s1513 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1514 : result 8 s1514 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1515 : result 8 s1515 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1516 : result 8 s1516 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1517 : result 8 s1517 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1518 : result 8 s1518 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1519 : result 8 s1519 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1520 : result 8 s1520 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1521 : result 8 s1521 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1522 : result 8 s1522 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1523 : result 8 s1523 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1524 : result 8 s1524 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1525 : result 8 s1525 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1526 : result 8 s1526 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1527 : result 8 s1527 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1528 : result 8 s1528 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1529 : result 8 s1529 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1530 : result 8 s1530 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1531 : result 8 s1531 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1532 : result 8 s1532 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1533 : result 8 s1533 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1534 : result 8 s1534 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1535 : result 8 s1535 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1536 : result 8 s1536 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def j1481 : List SearchState := [s1482,s1483,s1484,s1485,s1486,s1487,s1488,s1489,s1490,s1333,s1491,s1492,s1493,s1494,s1495,s1496,s1497,s1498,s1499,s1500,s1501,s1502,s1503,s1504,s1505,s1506,s1507,s1508,s1509,s1510,s1511,s1512,s1513,s1514,s1515,s1516,s1517,s1518,s1519,s1520,s1521,s1522,s1523,s1524,s1525,s1526,s1527,s1528,s1529,s1530,s1531,s1532,s1533,s1534,s1535,s1536]
theorem f1481 : result 9 s1481 = false := by
  apply coverResult (k := 6) (states := j1481)
  · change j1481.all (fun c => !(result 8 c)) = true
    simp only [j1481, List.all_cons, List.all_nil, f1482, f1483, f1484, f1485, f1486, f1487, f1488, f1489, f1490, f1333, f1491, f1492, f1493, f1494, f1495, f1496, f1497, f1498, f1499, f1500, f1501, f1502, f1503, f1504, f1505, f1506, f1507, f1508, f1509, f1510, f1511, f1512, f1513, f1514, f1515, f1516, f1517, f1518, f1519, f1520, f1521, f1522, f1523, f1524, f1525, f1526, f1527, f1528, f1529, f1530, f1531, f1532, f1533, f1534, f1535, f1536, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf0 : tab0.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf1 : tab1.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf2 : tab2.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf3 : tab3.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf4 : tab4.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s0 && true) = true
  simp [f0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf5 : tab5.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf6 : tab6.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf7 : tab7.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s34 && true) = true
  simp [f34]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf8 : tab8.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf9 : tab9.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf10 : tab10.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf11 : tab11.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s49 && true) = true
  simp [f49]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf12 : tab12.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf13 : tab13.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s93 && true) = true
  simp [f93]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf14 : tab14.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf15 : tab15.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf16 : tab16.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf17 : tab17.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf18 : tab18.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s139 && true) = true
  simp [f139]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf19 : tab19.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf20 : tab20.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s156 && true) = true
  simp [f156]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf21 : tab21.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf22 : tab22.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf23 : tab23.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s188 && true) = true
  simp [f188]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf24 : tab24.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s265 && true) = true
  simp [f265]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf25 : tab25.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s308 && true) = true
  simp [f308]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf26 : tab26.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf27 : tab27.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s355 && true) = true
  simp [f355]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf28 : tab28.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf29 : tab29.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s401 && true) = true
  simp [f401]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf30 : tab30.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf31 : tab31.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s447 && true) = true
  simp [f447]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf32 : tab32.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf33 : tab33.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s485 && true) = true
  simp [f485]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf34 : tab34.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf35 : tab35.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s529 && true) = true
  simp [f529]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf36 : tab36.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf37 : tab37.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s575 && true) = true
  simp [f575]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf38 : tab38.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf39 : tab39.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf40 : tab40.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s745 && true) = true
  simp [f745]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf41 : tab41.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s922 && true) = true
  simp [f922]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf42 : tab42.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s1015 && true) = true
  simp [f1015]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf43 : tab43.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf44 : tab44.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s1068 && true) = true
  simp [f1068]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf45 : tab45.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf46 : tab46.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s1110 && true) = true
  simp [f1110]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf47 : tab47.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf48 : tab48.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf49 : tab49.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s1152 && true) = true
  simp [f1152]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf50 : tab50.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s1282 && true) = true
  simp [f1282]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf51 : tab51.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s1320 && true) = true
  simp [f1320]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf52 : tab52.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf53 : tab53.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf54 : tab54.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s1359 && true) = true
  simp [f1359]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf55 : tab55.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s1434 && true) = true
  simp [f1434]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf56 : tab56.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf57 : tab57.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf58 : tab58.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf59 : tab59.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf60 : tab60.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf61 : tab61.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf62 : tab62.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf63 : tab63.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf64 : tab64.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!result 9 s1481 && true) = true
  simp [f1481]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf65 : tab65.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf_all : table.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  simp only [table, List.all_append, leaf0, leaf1, leaf2, leaf3, leaf4, leaf5, leaf6, leaf7, leaf8, leaf9, leaf10, leaf11, leaf12, leaf13, leaf14, leaf15, leaf16, leaf17, leaf18, leaf19, leaf20, leaf21, leaf22, leaf23, leaf24, leaf25, leaf26, leaf27, leaf28, leaf29, leaf30, leaf31, leaf32, leaf33, leaf34, leaf35, leaf36, leaf37, leaf38, leaf39, leaf40, leaf41, leaf42, leaf43, leaf44, leaf45, leaf46, leaf47, leaf48, leaf49, leaf50, leaf51, leaf52, leaf53, leaf54, leaf55, leaf56, leaf57, leaf58, leaf59, leaf60, leaf61, leaf62, leaf63, leaf64, leaf65, Bool.and_self]

def optT (e last : ℕ) (ws : List W) : Bool := if (e, last, ws) ∈ table then false else optimized 9 e last ws

theorem optT_eq : optT = optimized 9 := by
  funext e last ws
  unfold optT
  split_ifs with h
  · have hc := List.all_eq_true.mp leaf_all _ h
    dsimp only at hc
    revert hc
    cases optimized 9 e last ws <;> simp
  · rfl

def optRoot (e last : ℕ) (ws : List W) : Bool :=
  scoreGuard e ws && (ws == [goal] || (pairs ws).any (fun (a, b, r) => dispatch e last optT a b r))

theorem optRoot_eq : optRoot = optimized 10 := by
  funext e last ws
  simp only [optRoot, optT_eq, optimized]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem all_front : inputs.sublists.all
    (fun l => decide (11 < l.length) || (cuts l != -1) || !(optRoot (11 - l.length) 0 l)) = true := by
  decide +kernel

theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 10)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨gs, hlen, hord, S, hsub, hl⟩ := normalize_build BitVec.toNat (get_build C hm hr)
  have hlenk : gs.length ≤ 10 := Nat.le_trans hlen hs
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := chain_card hl
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hcuts : cuts l = -1 := cuts_full (hlS ▸ hl)
  have hsearch := optimized_complete 10 l (11 - l.length) 0 gs hnd hlenk (by omega) hord (hlS ▸ hl)
  rw [← optRoot_eq] at hsearch
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have h4 : decide (11 < l.length) = false := by simp; omega
  have h5 : (cuts l != -1) = false := by simp [hcuts]
  rw [h4, h5, hsearch] at hrow
  exact Bool.noConfusion hrow

end KnownLower

namespace Minor

namespace Erase
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def readRef (w : List Bool) : Option Nat → Bool
  | none => false
  | some i => w.getD i false

private def reduce : GateOp → List (Option Nat) → Sum (Option Nat) Gate
  | .and, [] => .inr ⟨.and, []⟩
  | .and, [some x] => .inl (some x)
  | .and, [some x, some y] => .inr ⟨.and, [x,y]⟩
  | .or, [some x, some y] => .inr ⟨.or, [x,y]⟩
  | .or, [some x] | .or, [some x, none] | .or, [none, some x] => .inl (some x)
  | _, _ => .inl none

private theorem reduce_spec (op : GateOp) (r : List (Option Nat)) (w : List Bool)
    (kind : op = .and ∨ op = .or) (small : r.length ≤ 2) :
    match reduce op r with
    | .inl a => readRef w a = op.eval (r.map (readRef w)) ∧ ∀ i, a = some i → some i ∈ r
    | .inr g => g.op = op ∧ g.inputs.length ≤ 2 ∧ (∀ i ∈ g.inputs, some i ∈ r) ∧
        none ∉ r ∧ g.op.eval (g.inputs.map (fun i => w.getD i false)) = op.eval (r.map (readRef w)) := by
  rcases kind with rfl|rfl <;>
    rcases r with _|⟨a,_|⟨b,_|⟨c,tail⟩⟩⟩
  all_goals simp only [List.length_cons,List.length_nil] at small
  all_goals try omega
  all_goals try cases a
  all_goals try cases b
  all_goals simp [reduce, readRef, GateOp.eval, or_comm]

private def State := List Gate × List (Option Nat)

private def step (m : Nat) (s : State) (g : Gate) : State :=
  let r := g.inputs.map (fun i => s.2.getD i none)
  match reduce g.op r with
  | .inl a => (s.1, s.2 ++ [a])
  | .inr h => (s.1 ++ [h], s.2 ++ [some (m + s.1.length)])

private def init (n m : Nat) : State :=
  ([], (List.range n).map some ++ [none] ++ (List.range m).map (fun i => some (n+i)))

private def run (s : List Gate) (xs : List Bool) : List Bool := (Circuit.mk s 0).wires xs

private theorem run_snoc (s : List Gate) (g : Gate) (xs : List Bool) :
    run (s ++ [g]) xs = run s xs ++ [g.op.eval (g.inputs.map (fun i => (run s xs).getD i false))] := by
  simp [run, Circuit.wires, List.foldl_append]

private theorem run_length (s : List Gate) (xs : List Bool) : (run s xs).length=xs.length+s.length := by
  induction s using List.reverseRecOn with
  | nil => simp [run, Circuit.wires]
  | append_singleton s g ih => simp [run_snoc, ih, Nat.add_assoc]

private theorem getD_map_ref (r : List (Option Nat)) (w : List Bool) (i : Nat) :
    (r.map (readRef w)).getD i false = readRef w (r.getD i none) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r[i]? <;> rfl

private theorem read_before_append (w : List Bool) (b : Bool) (a : Option Nat)
    (below : ∀ i, a=some i → i<w.length) : readRef (w++[b]) a=readRef w a := by
  cases a with
  | none => rfl
  | some i =>
    simp only [readRef, List.getD_eq_getElem?_getD, List.getElem?_append_left (below i rfl)]

private def WireBound (m : Nat) (s : State) : Prop :=
  ∀ a ∈ s.2, ∀ i, a = some i → i < m+s.1.length

private def GateBound (s : State) : Prop :=
  ∀ g∈s.1, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2

private theorem bound_input (m : Nat) (s : State) (bound : WireBound m s)
    (j i : Nat) (same : s.2.getD j none = some i) : i < m + s.1.length := by
  have below : j < s.2.length := by
    by_contra not
    rw [List.getD_eq_default _ _ (by omega)] at same
    cases same
  exact bound _ (by simpa only [List.getD_eq_getElem _ _ below] using List.getElem_mem (l:=s.2) below) i same

private theorem step_spec (m : Nat) (s : State) (g : Gate) (xs : List Bool) (hx : xs.length=m)
    (bounded : WireBound m s) (normal : GateBound s) (kind : g.op=.and ∨ g.op=.or) (small : g.inputs.length≤2) :
    WireBound m (step m s g) ∧ GateBound (step m s g) ∧
    s.1.length ≤ (step m s g).1.length ∧ (step m s g).1.length ≤ s.1.length + 1 ∧
    (none ∈ g.inputs.map (fun i=>s.2.getD i none) → (step m s g).1.length=s.1.length) ∧
    (step m s g).2.map (readRef (run (step m s g).1 xs)) =
      (s.2.map (readRef (run s.1 xs))) ++
        [g.op.eval (g.inputs.map (fun i => (s.2.map (readRef (run s.1 xs))).getD i false))] := by
  let r := g.inputs.map (fun i=>s.2.getD i none)
  let w := run s.1 xs
  have spec := reduce_spec g.op r w kind (by simpa [r] using small)
  have rhs : g.op.eval (g.inputs.map (fun i => (s.2.map (readRef w)).getD i false)) =
      g.op.eval (r.map (readRef w)) := by
    simp only [r, List.map_map, Function.comp_def, getD_map_ref]
  have rBelow (i : Nat) (mem : some i ∈ r) : i < m + s.1.length := by
    obtain ⟨j,_,same⟩ := List.mem_map.mp mem
    exact bound_input m s bounded j i same
  cases h : reduce g.op r with
  | inl a =>
    change reduce g.op r = .inl a at h
    rw [h] at spec
    change (readRef w a = g.op.eval (r.map (readRef w))) ∧ (∀ i,a=some i → some i∈r) at spec
    have byStep : step m s g=(s.1,s.2++[a]) := by unfold step; change (match reduce g.op r with | .inl a => _ | .inr k => _) = _; rw [h]
    rw [byStep]
    refine ⟨?_,normal,le_rfl,Nat.le_succ _,fun _=>rfl,?_⟩
    · intro b bm i same
      rcases List.mem_append.mp bm with old|new
      · exact bounded b old i same
      · have ba : b=a := by simpa using new
        exact rBelow i (spec.2 i (ba.symm ▸ same))
    · simp only [List.map_append,List.map_cons,List.map_nil]
      rw [rhs, spec.1]
  | inr k =>
    rw [h] at spec
    change k.op=g.op ∧ k.inputs.length≤2 ∧ (∀ i∈k.inputs,some i∈r) ∧ none∉r ∧
      k.op.eval (k.inputs.map (fun i=>w.getD i false))=g.op.eval (r.map (readRef w)) at spec
    have byStep : step m s g=(s.1++[k],s.2++[some (m+s.1.length)]) := by unfold step; change (match reduce g.op r with | .inl a => _ | .inr k => _) = _; rw [h]
    rw [byStep]
    simp only [List.length_append,List.length_singleton]
    refine ⟨?_,?_,by omega,by omega,fun mem=>False.elim (spec.2.2.2.1 mem),?_⟩
    · intro a am i same
      change i < m + (s.1++[k]).length
      simp only [List.length_append,List.length_singleton]
      rcases List.mem_append.mp am with old|new
      · have lt := bounded a old i same
        omega
      · simp at new
        rw [new] at same
        injection same with eq
        omega
    · intro l lm
      rcases List.mem_append.mp lm with old|new
      · exact normal l old
      · have lk : l=k := by simpa using new
        exact lk.symm ▸ ⟨spec.1.symm ▸ kind,spec.2.1⟩
    · let b := k.op.eval (k.inputs.map (fun i=>w.getD i false))
      have len : w.length=m+s.1.length := by simp [w, run_length, hx]
      have newW : run (s.1++[k]) xs = w++[b] := run_snoc s.1 k xs
      rw [newW]
      simp only [List.map_append,List.map_cons,List.map_nil]
      have older : s.2.map (readRef (w++[b])) = s.2.map (readRef w) := by
        apply List.map_congr_left
        intro a am
        exact read_before_append w b a (fun i ai=>by rw [len]; exact bounded a am i ai)
      have last : readRef (w++[b]) (some (m+s.1.length)) = b := by
        rw [readRef, ←len, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        simp
      rw [older,last,rhs]
      exact congrArg (fun t => s.2.map (readRef w) ++ [t]) spec.2.2.2.2

private theorem step_ref_prefix (m : Nat) (s : State) (g : Gate) :
    s.2 <+: (step m s g).2 := by
  cases h : reduce g.op (g.inputs.map (fun i=>s.2.getD i none)) <;>
    simp only [step,h] <;> exact List.prefix_append _ _

private theorem ref_prefix_getD {r t : List (Option Nat)} (hpre : r <+: t) (p : Nat)
    (hp : p < r.length) : t.getD p none = r.getD p none := by
  obtain ⟨suffix,rfl⟩ := hpre
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hp]

private def oldStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i=>w.getD i false))]

private theorem process_spec (m p : Nat) (gs : List Gate) (s : State) (xs : List Bool)
    (hx : xs.length=m) (bounded : WireBound m s) (normal : GateBound s)
    (primary : p < s.2.length) (missing : s.2.getD p none=none)
    (legal : ∀g∈gs, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2) :
    let t := gs.foldl (step m) s
    WireBound m t ∧ GateBound t ∧ t.1.length ≤ s.1.length+gs.length ∧
      ((∃g∈gs,p∈g.inputs) → t.1.length+1 ≤ s.1.length+gs.length) ∧
      t.2.map (readRef (run t.1 xs)) = gs.foldl oldStep (s.2.map (readRef (run s.1 xs))) := by
  induction gs generalizing s with
  | nil => simp [bounded,normal]
  | cons g gs ih =>
    have head := legal g (by simp)
    obtain ⟨bnd,norm,_,size,drop,sem⟩ := step_spec m s g xs hx bounded normal head.1 head.2
    let u := step m s g
    have hpre : s.2 <+: u.2 := step_ref_prefix m s g
    have prime : p < u.2.length := lt_of_lt_of_le primary hpre.length_le
    have miss' : u.2.getD p none=none := (ref_prefix_getD hpre p primary).trans missing
    obtain ⟨finB,finN,cap,saved,finalSem⟩ := ih u bnd norm prime miss'
      (fun g' gm=>legal g' (List.mem_cons_of_mem _ gm))
    let t := gs.foldl (step m) u
    change WireBound m t ∧ GateBound t ∧ t.1.length ≤ s.1.length+(g::gs).length ∧
      ((∃g'∈g::gs,p∈g'.inputs) → t.1.length+1 ≤ s.1.length+(g::gs).length) ∧ _
    change t.1.length ≤ u.1.length+gs.length at cap
    change u.1.length ≤ s.1.length+1 at size
    refine ⟨finB,finN,by simp only [List.length_cons];omega,?_,?_⟩
    · rintro ⟨v,vm,use⟩
      simp only [List.length_cons]
      rcases List.mem_cons.mp vm with rfl|tail
      · have erased : u.1.length=s.1.length := drop (List.mem_map.mpr ⟨p,use,missing⟩)
        omega
      · have cut : t.1.length+1 ≤ u.1.length+gs.length := saved ⟨v,tail,use⟩
        omega
    · change t.2.map (readRef (run t.1 xs)) = gs.foldl oldStep (oldStep _ g)
      rw [finalSem,show u.2.map (readRef (run u.1 xs))=oldStep (s.2.map (readRef (run s.1 xs))) g from sem]

private theorem init_bounds (n m : Nat) : WireBound (n+m) (init n m) := by
  intro a am i eq
  change a ∈ ((List.range n).map some ++ [none]) ++ (List.range m).map (fun i=>some (n+i)) at am
  rcases List.mem_append.mp am with prev|right
  · rcases List.mem_append.mp prev with left|middle
    · obtain ⟨j,jm,js⟩ := List.mem_map.mp left
      have hj := List.mem_range.mp jm
      have e : j=i := Option.some.inj (js.trans eq)
      change i < n+m+0
      omega
    · have emp : a=none := List.mem_singleton.mp middle
      rw [emp] at eq
      cases eq
  · obtain ⟨j,jm,js⟩ := List.mem_map.mp right
    have hj := List.mem_range.mp jm
    have e : n+j=i := Option.some.inj (js.trans eq)
    change i < n+m+0
    omega

private theorem init_getD_none (n m : Nat) : (init n m).2.getD n none=none := by
  unfold init
  change (((List.range n).map some ++ [none]) ++ (List.range m).map (fun i=>some (n+i))).getD n none=none
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp),List.getElem?_append_right (by simp)]
  simp

private theorem init_sem (n m : Nat) (xs : List Bool) (hx : xs.length=n+m) :
    (init n m).2.map (readRef (run (init n m).1 xs)) = xs.take n ++ [false] ++ xs.drop n := by
  have left : (List.range n).map (fun i=>xs.getD i false)=xs.take n := by
    apply List.ext_getElem
    · simp [List.length_take, hx]
    · intro i il ir
      rw [List.getElem_map,List.getElem_range,List.getElem_take]
      exact List.getD_eq_getElem _ _ (by simp at il; omega)
  have right : (List.range m).map (fun i=>xs.getD (n+i) false)=xs.drop n := by
    apply List.ext_getElem
    · simp [hx]
    · intro i il ir
      rw [List.getElem_map,List.getElem_range,List.getElem_drop]
      have hi : i < m := by simpa using il
      rw [List.getD_eq_getElem _ _ (by omega)]
  change (((List.range n).map some ++ [none]) ++ (List.range m).map (fun i=>some (n+i))).map
    (readRef xs) = _
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,readRef,left,right]

private theorem inserted_agree (n m : Nat) (xs : List Bool) (hx : xs.length=n+m) :
    ∀ i, i≠n → (xs.take n++[true]++xs.drop n).getD i false =
      (xs.take n++[false]++xs.drop n).getD i false := by
  intro i different
  have takeLen : (xs.take n).length=n := by simp [List.length_take,hx]
  simp only [List.getD_eq_getElem?_getD]
  by_cases lt : i<n
  · have pre : i<(xs.take n).length := by omega
    rw [List.getElem?_append_left (by simp [takeLen]; omega),List.getElem?_append_left pre,
      List.getElem?_append_left (by simp [takeLen]; omega),List.getElem?_append_left pre]
  · have ge : n + 1 ≤ i := by omega
    rw [List.getElem?_append_right (by simpa [takeLen]),List.getElem?_append_right (by simpa [takeLen])]
    simp [takeLen]

private theorem append_agree (p : Nat) (w v : List Bool) (size : w.length=v.length)
    (agree : ∀ i,i≠p → w.getD i false=v.getD i false) (bit : Bool) :
    ∀ i,i≠p → (w++[bit]).getD i false=(v++[bit]).getD i false := by
  intro i different
  by_cases left : i<w.length
  · have right : i<v.length := by omega
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left left,List.getElem?_append_left right] using
      agree i different
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),size]

private theorem unread_fold (p : Nat) (gs : List Gate) (w v : List Bool)
    (size : w.length=v.length) (agree : ∀ i,i≠p → w.getD i false=v.getD i false)
    (unread : ∀ g∈gs, p∉g.inputs) :
    ∀ i,i≠p → (gs.foldl oldStep w).getD i false=(gs.foldl oldStep v).getD i false := by
  induction gs generalizing w v with
  | nil => exact agree
  | cons g tail ih =>
    have same : g.inputs.map (fun i=>w.getD i false)=g.inputs.map (fun i=>v.getD i false) := by
      apply List.map_congr_left
      intro i im
      exact agree i (fun ip=>unread g (by simp) (ip ▸ im))
    have oldSize : (oldStep w g).length=(oldStep v g).length := by simp [oldStep,size]
    have oldAgree : ∀ i,i≠p → (oldStep w g).getD i false=(oldStep v g).getD i false := by
      unfold oldStep
      rw [same]
      exact append_agree p w v size agree _
    exact ih (oldStep w g) (oldStep v g) oldSize oldAgree
      (fun g' gm=>unread g' (List.mem_cons_of_mem _ gm))

theorem remove_last_row (n m : Nat) (C : Circuit) (mono : Monotone2 C) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ C.size ∧
      (∀ xs : List Bool, xs.length=n+m → D.eval xs=C.eval (xs.take n++[false]++xs.drop n)) ∧
      (D.size+1≤C.size ∨
        (∀ xs : List Bool, xs.length=n+m →
          C.eval (xs.take n++[true]++xs.drop n)=C.eval (xs.take n++[false]++xs.drop n)) ∨ C.output=n) := by
  classical
  let t := C.gates.foldl (step (n+m)) (init n m)
  let r := t.2.getD C.output none
  let D : Circuit := ⟨t.1,r.getD (n+m+t.1.length)⟩
  have pInit : n < (init n m).2.length := by simp [init]
  have gInit : GateBound (init n m) := by simp [GateBound,init]
  have good (xs : List Bool) (hx : xs.length=n+m) :=
    process_spec (n+m) n C.gates (init n m) xs hx (init_bounds n m) gInit pInit (init_getD_none n m) mono
  obtain ⟨_,normal,cap,saving,_⟩ := good (List.replicate (n+m) false) (by simp)
  change t.1.length ≤ (init n m).1.length + C.gates.length at cap
  change (∃g∈C.gates,n∈g.inputs) → t.1.length + 1 ≤ (init n m).1.length + C.gates.length at saving
  refine ⟨D,normal,by simpa only [D,Circuit.size,init,Prod.fst,List.length_nil,Nat.zero_add] using cap,?_,?_⟩
  · intro xs hx
    have mapped : t.2.map (readRef (run t.1 xs))=C.wires (xs.take n++[false]++xs.drop n) := by
      have sem := (good xs hx).2.2.2.2
      rw [init_sem n m xs hx] at sem
      exact sem
    have eq : readRef (run t.1 xs) r = C.eval (xs.take n++[false]++xs.drop n) := by
      unfold Circuit.eval
      rw [←mapped,getD_map_ref]
    rw [←eq]
    change (run t.1 xs).getD (r.getD (n+m+t.1.length)) false=readRef (run t.1 xs) r
    cases h : r with
    | none =>
      exact List.getD_eq_default _ _ (by simp [run_length,hx])
    | some i => rfl
  · by_cases read : ∃g∈C.gates,n∈g.inputs
    · exact .inl (by simpa only [D,Circuit.size,init,Prod.fst,List.length_nil,Nat.zero_add] using saving read)
    right
    by_cases out : C.output=n
    · exact .inr out
    left
    intro xs hx
    exact unread_fold n C.gates (xs.take n++[true]++xs.drop n) (xs.take n++[false]++xs.drop n)
      (by simp) (inserted_agree n m xs hx) (fun g gm readInput=>read ⟨g,gm,readInput⟩) C.output out

end Erase
namespace Pos
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem fold_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, gs.foldl step w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (step w g)
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    rw [List.foldl_cons, ht]; simp [step]

theorem fold_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := fold_prefix gs w
  rw [ht]; simp [hl]

theorem fold_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := fold_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem wires_input (C : Circuit) (x : List Bool) (i : ℕ) (h : i < x.length) :
    (C.wires x).getD i false = x.getD i false := fold_getD_lt _ _ _ h
def LeL (a b : List Bool) : Prop := ∀ i, a.getD i false = true → b.getD i false = true

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ)
    (f f' : ℕ → Bool) (h : ∀ i, f i = true → f' i = true) :
    op.eval (l.map f) = true → op.eval (l.map f') = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    intro H x hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact h i (H (f i) ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨f' i, ⟨i, hi, rfl⟩, h i hx⟩

theorem fold_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ a b : List Bool, a.length = b.length → LeL a b →
      LeL (gs.foldl step a) (gs.foldl step b) := by
  induction gs with
  | nil => intro a b _ h; exact h
  | cons g gs ih =>
    intro a b hl h
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    · simp [step, hl]
    · intro i hi
      unfold step at hi ⊢
      by_cases hia : i < a.length
      · rw [List.getD_append _ _ _ _ hia] at hi
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h i hi
      · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
        rw [List.getD_append_right _ _ _ _ (by omega)]
        rw [← hl]
        by_cases he : i - a.length = 0
        · rw [he] at hi ⊢
          simp only [List.getD_cons_zero] at hi ⊢
          exact eval_mono g.op (hgs g List.mem_cons_self) _ _ _ (fun k => h k) hi
        · obtain ⟨m, hm⟩ : ∃ m, i - a.length = m + 1 := ⟨i - a.length - 1, by omega⟩
          rw [hm] at hi; simp at hi

theorem wires_mono (C : Circuit) (hC : IsMonotoneCircuit C) (a b : List Bool)
    (hl : a.length = b.length) (h : LeL a b) : LeL (C.wires a) (C.wires b) :=
  fold_mono C.gates hC a b hl h
end Pos
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def insertBit (p : Nat) (b : Bool) (x : List Bool) := x.take p ++ [b] ++ x.drop p
def eraseBit (p : Nat) (x : List Bool) := x.take p ++ x.drop (p+1)

def Distinguishes {r c : Nat} (A : Fin r → Fin c → Bool) (p q : Nat) : Prop :=
  (∃ i : Fin r, ∃ j : Fin c, ∃ i' : Fin r, ∃ j' : Fin c,
    let x := eraseBit p (oneEach i j)
    A i j = true ∧ A i' j' = false ∧ x.length = p+q ∧
    insertBit p true x = oneEach i j ∧
    ∀ z : Fin (r+c), (insertBit p false x).getD z.val false = true →
      (oneEach i' j').getD z.val false = true) ∧
  ∃ i : Fin r, ∃ j : Fin c, A i j ≠ (oneEach i j).getD p false

theorem delete {r c r' c' : Nat} (A : Fin r → Fin c → Bool) (B : Fin r' → Fin c' → Bool)
    (p q : Nat) (dims : r+c = p+q+1) (minorDims : r'+c' = p+q)
    (R : Fin r' → Fin r) (K : Fin c' → Fin c)
    (layout : ∀ i j, insertBit p false (oneEach i j) = oneEach (R i) (K j))
    (table : ∀ i j, B i j = A (R i) (K j)) (essential : Distinguishes A p q)
    (C : Circuit) (hm : Monotone2 C) (hr : Represents A C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents B D ∧ D.size + 1 ≤ C.size := by
  obtain ⟨D, hmD, _, sem, alt⟩ := Erase.remove_last_row p q C hm
  refine ⟨D, hmD, ?_, ?_⟩
  · intro i j
    rw [sem _ (by simpa [oneEach] using minorDims)]
    change C.eval (insertBit p false (oneEach i j)) = B i j
    rw [layout, hr, table]
  · rcases alt with saves | independent | out
    · exact saves
    · obtain ⟨i, j, i', j', positive, negative, xlen, pos, order⟩ := essential.1
      let x := eraseBit p (oneEach i j)
      let off := insertBit p false x
      have flip := independent x xlen
      change C.eval (insertBit p true x) = C.eval off at flip
      rw [pos, hr, positive] at flip
      have offLen : off.length = r+c := by
        have hx : x.length = p+q := xlen
        simp [off, insertBit, List.length_take, hx]
        omega
      have horder : Pos.LeL off (oneEach i' j') := by
        intro z hz
        by_cases h : z < r+c
        · exact order ⟨z,h⟩ hz
        · rw [List.getD_eq_default _ _ (by omega : off.length ≤ z)] at hz
          contradiction
      have hcm : IsMonotoneCircuit C := by
        intro g hg
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (hm g hg).1
      have htrue : C.eval (oneEach i' j') = true :=
        Pos.wires_mono C hcm off (oneEach i' j') (by simp [offLen,oneEach]) horder C.output flip.symm
      rw [hr, negative] at htrue
      contradiction
    · obtain ⟨i,j,hbad⟩ := essential.2
      have hlen : p < (oneEach i j).length := by simp [oneEach]; omega
      have e := Pos.wires_input C (oneEach i j) p hlen
      have e' : C.eval (oneEach i j) = (oneEach i j).getD p false := by
        simpa only [Circuit.eval,out] using e
      exact False.elim (hbad ((hr i j).symm.trans e'))

end Minor

namespace Perm
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
private theorem getD_snoc_eq {α : Type} (l : List α) (s d : α) : (l ++ [s]).getD l.length d = s := by simp
def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]
end Perm

namespace Transfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def A (i : Fin 4) (j : Fin 4) := Nat.testBit 38622 (4*i.val+j.val)
def B (i : Fin 4) (j : Fin 4) := Nat.testBit 14285 (4*i.val+j.val)
private def oldRow (i : Fin 4) : Fin 4 := (#[0,2,1,3] : Array (Fin 4))[i.val]!
private def oldCol (j : Fin 4) : Fin 4 := (#[3,0,2,1] : Array (Fin 4))[j.val]!
private def pi (v : Fin 8) : Fin 8 := (#[0,2,1,3,5,7,6,4] : Array (Fin 8))[v.val]!
private def line (i : Fin 4) (j : Fin 4) (v : Fin 8) := (oneEach i j).getD v.val false
private theorem cells : ∀ i j, A (oldRow i) (oldCol j) = B i j := by decide +kernel
private theorem freshInputs : ∀ i j, List.ofFn (line i j) = oneEach i j := by decide +kernel
private theorem oldInputs : ∀ i j, List.ofFn ((line i j) ∘ pi) = oneEach (oldRow i) (oldCol j) := by decide +kernel
theorem lower (C : Circuit) (hm : Monotone2 C) (hr : Represents A C) : 11 ≤ C.size := by
  let D := Perm.relabel 8 8 pi C
  have hmD : Monotone2 D := by
    intro g hg
    obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
    exact ⟨(hm g0 hg0).1, by simpa [Perm.relGate] using (hm g0 hg0).2⟩
  have hrD : Represents B D := by
    intro i j
    have sim := (Perm.rel_fold 8 8 pi C.gates _ _ (Perm.rel_init 8 8 pi (line i j))).2.2 C.output
    change D.eval (List.ofFn (line i j)) = C.eval (List.ofFn ((line i j) ∘ pi)) at sim
    rw [freshInputs,oldInputs,hr,cells] at sim
    exact sim
  have sz : D.size = C.size := by simp [D,Perm.relabel,Circuit.size]
  by_contra! h
  exact KnownLower.no_small D hmD (by omega) hrD
end Transfer

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def M0 (i : Fin 6) (j : Fin 6) := Nat.testBit 9415208574 (6*i.val+j.val)
def M1 (i : Fin 6) (j : Fin 5) := Nat.testBit 286665534 (5*i.val+j.val)
def M2 (i : Fin 6) (j : Fin 4) := Nat.testBit 4802270 (4*i.val+j.val)
def M3 (i : Fin 5) (j : Fin 4) := Nat.testBit 607966 (4*i.val+j.val)
abbrev M4 := Transfer.A

private theorem step0 (C : Circuit) (hm : Monotone2 C) (hr : Represents M0 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M1 D ∧ D.size + 1 ≤ C.size := by
  apply Minor.delete M0 M1 11 0 rfl rfl id ((5 : Fin 6).succAbove)
    (by decide +kernel) (by decide +kernel) ?_ C hm hr
  exact ⟨⟨0, 5, 0, 0, by decide +kernel⟩, ⟨0, 1, by decide +kernel⟩⟩

private theorem step1 (C : Circuit) (hm : Monotone2 C) (hr : Represents M1 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M2 D ∧ D.size + 1 ≤ C.size := by
  apply Minor.delete M1 M2 8 2 rfl rfl id ((2 : Fin 5).succAbove)
    (by decide +kernel) (by decide +kernel) ?_ C hm hr
  exact ⟨⟨0, 2, 0, 0, by decide +kernel⟩, ⟨0, 1, by decide +kernel⟩⟩

private theorem step2 (C : Circuit) (hm : Monotone2 C) (hr : Represents M2 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M3 D ∧ D.size + 1 ≤ C.size := by
  apply Minor.delete M2 M3 5 4 rfl rfl ((5 : Fin 6).succAbove) id
    (by decide +kernel) (by decide +kernel) ?_ C hm hr
  exact ⟨⟨5, 2, 4, 2, by decide +kernel⟩, ⟨0, 1, by decide +kernel⟩⟩

private theorem step3 (C : Circuit) (hm : Monotone2 C) (hr : Represents M3 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M4 D ∧ D.size + 1 ≤ C.size := by
  apply Minor.delete M3 M4 3 5 rfl rfl ((3 : Fin 5).succAbove) id
    (by decide +kernel) (by decide +kernel) ?_ C hm hr
  exact ⟨⟨3, 2, 4, 2, by decide +kernel⟩, ⟨0, 1, by decide +kernel⟩⟩

theorem lower (C : Circuit) (hm : Monotone2 C) (hr : Represents M0 C) : 15 ≤ C.size := by
  obtain ⟨D1,m1,r1,h1⟩ := step0 C hm hr
  obtain ⟨D2,m2,r2,h2⟩ := step1 D1 m1 r1
  obtain ⟨D3,m3,r3,h3⟩ := step2 D2 m2 r2
  obtain ⟨D4,m4,r4,h4⟩ := step3 D3 m3 r3
  have h := Transfer.lower D4 m4 r4
  omega

private def matrixCircuit : Circuit :=
  ⟨[⟨.or, [1, 7]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [14, 20]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.and, [19, 21]⟩,
    ⟨.or, [22, 23]⟩,
    ⟨.or, [25, 24]⟩], 26⟩
theorem upper : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 15 ∧ Represents M0 C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 15 at hj
    interval_cases j <;> decide

end PEqualNP.Outside.V_meta_124330__k15_aux

theorem PEqualNP.Outside.V_meta_124330__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9415208574 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9415208574 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_124330__k15_aux.upper, fun C hm _ hr => PEqualNP.Outside.V_meta_124330__k15_aux.lower C hm hr⟩
