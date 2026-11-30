import Mathlib.Data.List.GetD
import Mathlib.Tactic.Convert
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_100278

namespace Minor

def packedWord0 : Nat := ((0xffffff : Nat) <<< 64) + 0x101010101010101
def packedWord1 : Nat := ((0xffffff000000 : Nat) <<< 64) + 0x202020202020202
def packedWord2 : Nat := ((0xff000000000000 : Nat) <<< 64) + 0x1c1c1c1c1c1c1c1c
def packedWord3 : Nat := ((0xff00000000000000 : Nat) <<< 64) + 0xe0e0e0e0e0e0e0e0
def packedWord4 : Nat := ((0xff000000ff0000ff : Nat) <<< 64) + 0x404040404040404
def packedWord5 : Nat := ((0xff00ff00000000 : Nat) <<< 64) + 0x2121212121212121
def packedWord6 : Nat := ((0xff000000ff00 : Nat) <<< 64) + 0x4848484848484848
def packedWord7 : Nat := ((0xff0000 : Nat) <<< 64) + 0x9292929292929292
def packedWord8 : Nat := ((0xffffffffffff : Nat) <<< 64) + 0x303030303030303
def packedWord9 : Nat := ((0xff000000ffffff : Nat) <<< 64) + 0x1d1d1d1d1d1d1d1d
def packedWord10 : Nat := ((0xff00000000ffffff : Nat) <<< 64) + 0xe1e1e1e1e1e1e1e1
def packedWord11 : Nat := ((0xff000000ffffffff : Nat) <<< 64) + 0x505050505050505
def packedWord12 : Nat := ((0xff00ff00ffffff : Nat) <<< 64) + 0x2121212121212121
def packedWord13 : Nat := ((0xff00 : Nat) <<< 64) + 0x0
def packedWord14 : Nat := ((0xff0000ffffff : Nat) <<< 64) + 0x4949494949494949
def packedWord15 : Nat := ((0xff0000 : Nat) <<< 64) + 0x0
def packedWord16 : Nat := ((0xffffff : Nat) <<< 64) + 0x9393939393939393
def packedWord17 : Nat := ((0xffffffff000000 : Nat) <<< 64) + 0x1e1e1e1e1e1e1e1e
def packedWord18 : Nat := ((0xff00ffffff000000 : Nat) <<< 64) + 0xe2e2e2e2e2e2e2e2
def packedWord19 : Nat := ((0xff000000 : Nat) <<< 64) + 0x0
def packedWord20 : Nat := ((0xff00ffffff0000ff : Nat) <<< 64) + 0x606060606060606
def packedWord21 : Nat := ((0xff00000000 : Nat) <<< 64) + 0x0
def packedWord22 : Nat := ((0xffffffff000000 : Nat) <<< 64) + 0x2323232323232323
def packedWord23 : Nat := ((0xff0000000000 : Nat) <<< 64) + 0x0
def packedWord24 : Nat := ((0xffffff00ff00 : Nat) <<< 64) + 0x4a4a4a4a4a4a4a4a
def packedWord25 : Nat := ((0xffffffff0000 : Nat) <<< 64) + 0x9292929292929292
def packedWord26 : Nat := ((0xffff000000000000 : Nat) <<< 64) + 0xfcfcfcfcfcfcfcfc
def packedWord27 : Nat := ((0xffff0000ff0000ff : Nat) <<< 64) + 0x1c1c1c1c1c1c1c1c
def packedWord28 : Nat := ((0xff000000000000 : Nat) <<< 64) + 0x0
def packedWord29 : Nat := ((0xff00ff00000000 : Nat) <<< 64) + 0x3d3d3d3d3d3d3d3d
def packedWord30 : Nat := ((0xffff000000ff00 : Nat) <<< 64) + 0x5c5c5c5c5c5c5c5c
def packedWord31 : Nat := ((0xff000000ff0000 : Nat) <<< 64) + 0x9e9e9e9e9e9e9e9e
def packedWord32 : Nat := ((0xff00000000000000 : Nat) <<< 64) + 0x0
def packedWord33 : Nat := ((0xff000000ff0000ff : Nat) <<< 64) + 0xe4e4e4e4e4e4e4e4
def packedWord34 : Nat := ((0xffff00ff00000000 : Nat) <<< 64) + 0xe1e1e1e1e1e1e1e1
def packedWord35 : Nat := ((0xff00ff000000ff00 : Nat) <<< 64) + 0xe8e8e8e8e8e8e8e8
def packedWord36 : Nat := ((0xff00000000ff0000 : Nat) <<< 64) + 0xf2f2f2f2f2f2f2f2
def packedWord37 : Nat := ((0xffff00ffff0000ff : Nat) <<< 64) + 0x2525252525252525
def packedWord38 : Nat := ((0xff00ff00ff00ffff : Nat) <<< 64) + 0x4c4c4c4c4c4c4c4c
def packedWord39 : Nat := ((0xff000000ffff00ff : Nat) <<< 64) + 0x9696969696969696
def packedWord40 : Nat := ((0xffffff0000ff00 : Nat) <<< 64) + 0x6969696969696969
def packedWord41 : Nat := ((0xff00ff00ff0000 : Nat) <<< 64) + 0xb3b3b3b3b3b3b3b3
def packedWord42 : Nat := ((0xff0000ffff00 : Nat) <<< 64) + 0xdadadadadadadada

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
  [(OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]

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

def A : Fin 4 → Fin 4 → Bool := fun u v : Fin 4 => (4733 : ℕ).testBit (4 * u.val + v.val)

def posL : List (Fin 4 × Fin 4) := [(0, 0), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 1), (3, 0)]

def negL : List (Fin 4 × Fin 4) := [(0, 1), (1, 3), (2, 0), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]

def samp (k : Fin 128) : Fin 4 × Fin 4 :=
  if k.val < 64 then negL.getD (k.val % 8) (0, 0) else posL.getD ((k.val - 64) / 8) (0, 0)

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

def tab0 : List (ℕ × ℕ × List W) :=
  [(0, (OfNat.ofNat packedWord8), [(OfNat.ofNat packedWord8), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord9), [(OfNat.ofNat packedWord9), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (1, (OfNat.ofNat packedWord10), [(OfNat.ofNat packedWord10), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord10), [(OfNat.ofNat packedWord10), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, 0xff0000000000000000, [0xff0000000000000000, (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord11), [(OfNat.ofNat packedWord11), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, 0x101010101010101, [0x101010101010101, (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)])]

def tab1 : List (ℕ × ℕ × List W) :=
  [(2, (OfNat.ofNat packedWord12), [(OfNat.ofNat packedWord12), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)])]

def tab2 : List (ℕ × ℕ × List W) :=
  [(1, (OfNat.ofNat packedWord12), [(OfNat.ofNat packedWord12), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (1, (OfNat.ofNat packedWord12), [(OfNat.ofNat packedWord12), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord12), [(OfNat.ofNat packedWord12), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)])]

def tab3 : List (ℕ × ℕ × List W) :=
  [(0, (OfNat.ofNat packedWord13), [(OfNat.ofNat packedWord13), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord14), [(OfNat.ofNat packedWord14), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)])]

def tab4 : List (ℕ × ℕ × List W) :=
  [(1, (OfNat.ofNat packedWord15), [(OfNat.ofNat packedWord15), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)])]

def tab5 : List (ℕ × ℕ × List W) :=
  [(0, (OfNat.ofNat packedWord15), [(OfNat.ofNat packedWord15), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord7), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)]), (0, (OfNat.ofNat packedWord16), [(OfNat.ofNat packedWord16), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord7), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)]), (1, (OfNat.ofNat packedWord17), [(OfNat.ofNat packedWord17), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord17), [(OfNat.ofNat packedWord17), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (1, (OfNat.ofNat packedWord18), [(OfNat.ofNat packedWord18), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord18), [(OfNat.ofNat packedWord18), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord19), [(OfNat.ofNat packedWord19), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord20), [(OfNat.ofNat packedWord20), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord21), [(OfNat.ofNat packedWord21), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord22), [(OfNat.ofNat packedWord22), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)])]

def tab6 : List (ℕ × ℕ × List W) :=
  [(0, (OfNat.ofNat packedWord23), [(OfNat.ofNat packedWord23), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord24), [(OfNat.ofNat packedWord24), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)]), (0, 0x202020202020202, [0x202020202020202, (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord7), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)])]

def tab7 : List (ℕ × ℕ × List W) :=
  [(2, (OfNat.ofNat packedWord25), [(OfNat.ofNat packedWord25), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)])]

def tab8 : List (ℕ × ℕ × List W) :=
  [(1, (OfNat.ofNat packedWord25), [(OfNat.ofNat packedWord25), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)])]

def tab9 : List (ℕ × ℕ × List W) :=
  [(1, (OfNat.ofNat packedWord25), [(OfNat.ofNat packedWord25), (OfNat.ofNat packedWord7), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)]), (0, (OfNat.ofNat packedWord25), [(OfNat.ofNat packedWord25), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord7), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)]), (0, (OfNat.ofNat packedWord26), [(OfNat.ofNat packedWord26), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, 0x404040404040404, [0x404040404040404, (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (2, (OfNat.ofNat packedWord27), [(OfNat.ofNat packedWord27), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (1, (OfNat.ofNat packedWord27), [(OfNat.ofNat packedWord27), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (1, (OfNat.ofNat packedWord27), [(OfNat.ofNat packedWord27), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord27), [(OfNat.ofNat packedWord27), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)])]

def tab10 : List (ℕ × ℕ × List W) :=
  [(1, (OfNat.ofNat packedWord28), [(OfNat.ofNat packedWord28), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord28), [(OfNat.ofNat packedWord28), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord29), [(OfNat.ofNat packedWord29), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, 0x808080808080808, [0x808080808080808, (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)])]

def tab11 : List (ℕ × ℕ × List W) :=
  [(2, (OfNat.ofNat packedWord30), [(OfNat.ofNat packedWord30), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)]), (1, (OfNat.ofNat packedWord30), [(OfNat.ofNat packedWord30), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)]), (1, (OfNat.ofNat packedWord30), [(OfNat.ofNat packedWord30), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord30), [(OfNat.ofNat packedWord30), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)]), (0, 0x1010101010101010, [0x1010101010101010, (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord7), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)])]

def tab12 : List (ℕ × ℕ × List W) :=
  [(2, (OfNat.ofNat packedWord31), [(OfNat.ofNat packedWord31), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)])]

def tab13 : List (ℕ × ℕ × List W) :=
  [(1, (OfNat.ofNat packedWord31), [(OfNat.ofNat packedWord31), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)]), (1, (OfNat.ofNat packedWord31), [(OfNat.ofNat packedWord31), (OfNat.ofNat packedWord7), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)]), (0, (OfNat.ofNat packedWord31), [(OfNat.ofNat packedWord31), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord7), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)])]

def tab14 : List (ℕ × ℕ × List W) :=
  [(1, (OfNat.ofNat packedWord32), [(OfNat.ofNat packedWord32), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord32), [(OfNat.ofNat packedWord32), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord33), [(OfNat.ofNat packedWord33), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, 0x2020202020202020, [0x2020202020202020, (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)])]

def tab15 : List (ℕ × ℕ × List W) :=
  [(2, (OfNat.ofNat packedWord34), [(OfNat.ofNat packedWord34), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (1, (OfNat.ofNat packedWord34), [(OfNat.ofNat packedWord34), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (1, (OfNat.ofNat packedWord34), [(OfNat.ofNat packedWord34), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord34), [(OfNat.ofNat packedWord34), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)]), (0, 0x4040404040404040, [0x4040404040404040, (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)]), (2, (OfNat.ofNat packedWord35), [(OfNat.ofNat packedWord35), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)]), (1, (OfNat.ofNat packedWord35), [(OfNat.ofNat packedWord35), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)]), (1, (OfNat.ofNat packedWord35), [(OfNat.ofNat packedWord35), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord35), [(OfNat.ofNat packedWord35), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)]), (0, 0x8080808080808080, [0x8080808080808080, (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord7), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)]), (2, (OfNat.ofNat packedWord36), [(OfNat.ofNat packedWord36), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)]), (1, (OfNat.ofNat packedWord36), [(OfNat.ofNat packedWord36), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)]), (1, (OfNat.ofNat packedWord36), [(OfNat.ofNat packedWord36), (OfNat.ofNat packedWord7), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)]), (0, (OfNat.ofNat packedWord36), [(OfNat.ofNat packedWord36), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord7), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)]), (0, (OfNat.ofNat packedWord37), [(OfNat.ofNat packedWord37), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7)])]

def tab16 : List (ℕ × ℕ × List W) :=
  [(1, (OfNat.ofNat packedWord38), [(OfNat.ofNat packedWord38), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord38), [(OfNat.ofNat packedWord38), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7)]), (1, (OfNat.ofNat packedWord39), [(OfNat.ofNat packedWord39), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)]), (0, (OfNat.ofNat packedWord39), [(OfNat.ofNat packedWord39), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord7), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6)]), (0, (OfNat.ofNat packedWord40), [(OfNat.ofNat packedWord40), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord7)]), (0, (OfNat.ofNat packedWord41), [(OfNat.ofNat packedWord41), (OfNat.ofNat packedWord5), (OfNat.ofNat packedWord7), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord6)])]

def tab17 : List (ℕ × ℕ × List W) :=
  [(1, (OfNat.ofNat packedWord42), [(OfNat.ofNat packedWord42), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5)]), (0, (OfNat.ofNat packedWord42), [(OfNat.ofNat packedWord42), (OfNat.ofNat packedWord6), (OfNat.ofNat packedWord7), (OfNat.ofNat packedWord0), (OfNat.ofNat packedWord1), (OfNat.ofNat packedWord2), (OfNat.ofNat packedWord3), (OfNat.ofNat packedWord4), (OfNat.ofNat packedWord5)])]

def table : List (ℕ × ℕ × List W) := tab0 ++ tab1 ++ tab2 ++ tab3 ++ tab4 ++ tab5 ++ tab6 ++ tab7 ++ tab8 ++ tab9 ++ tab10 ++ tab11 ++ tab12 ++ tab13 ++ tab14 ++ tab15 ++ tab16 ++ tab17

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf0 : tab0.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf1 : tab1.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf2 : tab2.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf3 : tab3.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf4 : tab4.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf5 : tab5.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf6 : tab6.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf7 : tab7.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf8 : tab8.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf9 : tab9.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf10 : tab10.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf11 : tab11.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf12 : tab12.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf13 : tab13.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf14 : tab14.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf15 : tab15.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf16 : tab16.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf17 : tab17.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

theorem leaf_all : table.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  simp only [table, List.all_append, leaf0, leaf1, leaf2, leaf3, leaf4, leaf5, leaf6, leaf7, leaf8, leaf9, leaf10, leaf11, leaf12, leaf13, leaf14, leaf15, leaf16, leaf17, Bool.and_self]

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

def optRoot (e last : ℕ) (ws : List W) : Bool :=
  ws == [goal] || (pairs ws).any (fun (a, b, r) => dispatch e last optT a b r)

theorem optRoot_eq : optRoot = optimized 9 := by
  funext e last ws
  simp only [optRoot, optT_eq, optimized]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem all_front : inputs.sublists.all
    (fun l => decide (10 < l.length) || (cuts l != -1) || !(optRoot (10 - l.length) 0 l)) = true := by
  decide +kernel

theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 9)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨gs, hlen, hord, S, hsub, hl⟩ := normalize_build BitVec.toNat (get_build C hm hr)
  have hlenk : gs.length ≤ 9 := Nat.le_trans hlen hs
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
  have hsearch := optimized_complete 9 l (10 - l.length) 0 gs hnd hlenk (by omega) hord (hlS ▸ hl)
  rw [← optRoot_eq] at hsearch
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have h4 : decide (10 < l.length) = false := by simp; omega
  have h5 : (cuts l != -1) = false := by simp [hcuts]
  rw [h4, h5, hsearch] at hrow
  exact Bool.noConfusion hrow

end Minor

namespace PromisePin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Ref := Option Nat

def rd (x : List Bool) : Ref → Bool
  | none => false
  | some i => x.getD i false

def args (a : List Ref) (g : Gate) : List Ref := g.inputs.map (fun i => a.getD i none)

def legal (g : Gate) := g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def drop : GateOp → List Ref → Option Ref
  | .and, [none] => some none
  | .and, [none, _] => some none
  | .and, [_, none] => some none
  | .or, [none] => some none
  | .or, [none, x] => some x
  | .or, [x, none] => some x
  | _, _ => none

def wired (g : Gate) (as : List Ref) (lim : Nat) : Gate :=
  ⟨g.op, as.map (fun x => x.getD lim)⟩

def plan (lim : Nat) (a : List Ref) : List Gate → List Gate × List Ref
  | [] => ([], a)
  | g :: gs =>
    let as := args a g
    match drop g.op as with
    | some z => plan lim (a ++ [z]) gs
    | none =>
      let res := plan (lim + 1) (a ++ [some lim]) gs
      (wired g as lim :: res.1, res.2)

def step (x : List Bool) (g : Gate) : List Bool :=
  x ++ [g.op.eval (g.inputs.map (fun i => x.getD i false))]

def valid (a : List Ref) (lim : Nat) := ∀ i, some i ∈ a → i < lim

private theorem arg_sem (x : List Bool) (a : List Ref) (g : Gate) :
    g.inputs.map (fun i => (a.map (rd x)).getD i false) = (args a g).map (rd x) := by
  simp only [args,List.map_map]
  apply List.map_congr_left
  intro i _
  by_cases h : i<a.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h]
  · have hh : a.length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none,hh,rd]

private theorem drop_sem (x : List Bool) (op : GateOp) (as : List Ref) (z : Ref)
    (h : drop op as = some z) : op.eval (as.map (rd x)) = rd x z := by
  revert h
  fun_cases drop op as <;> simp_all [GateOp.eval,rd] <;> rintro rfl <;> simp

private theorem drop_mem (op : GateOp) (as : List Ref) (i : Nat)
    (h : drop op as = some (some i)) : some i ∈ as := by
  revert h
  fun_cases drop op as <;> simp_all

private theorem getRef_mem {a : List Ref} {j i : Nat} (h : a.getD j none=some i) : some i ∈ a := by
  by_cases hj : j<a.length
  · have hz : a[j]=some i := by simpa [List.getD_eq_getElem?_getD,hj] using h
    exact hz ▸ List.getElem_mem hj
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : a.length ≤ j)] at h

private theorem args_valid (a : List Ref) (g : Gate) (lim : Nat)
    (h : valid a lim) : valid (args a g) lim := by
  intro i hi
  obtain ⟨j,_,he⟩ := List.mem_map.mp hi
  exact h i (getRef_mem he)

private theorem wired_sem (x : List Bool) (op : GateOp) (as : List Ref) :
    op.eval ((as.map (fun a => a.getD x.length)).map (fun i => x.getD i false)) =
    op.eval (as.map (rd x)) := by
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  cases a <;> simp [rd,List.getD_eq_getElem?_getD]

private theorem prefix_rd (x : List Bool) (a : List Ref) (v : Bool) (h : valid a x.length) :
    a.map (rd (x++[v])) = a.map (rd x) := by
  apply List.map_congr_left
  intro k hk
  cases k with
  | none => rfl
  | some i => exact List.getD_append _ _ _ _ (h i hk)

theorem plan_sound (gs : List Gate) (a : List Ref) (x : List Bool) (validity : valid a x.length) :
    gs.foldl step (a.map (rd x)) =
      (plan x.length a gs).2.map (rd ((plan x.length a gs).1.foldl step x)) := by
  induction gs generalizing a x with
  | nil => rfl
  | cons g gs ih =>
    let v := g.op.eval ((args a g).map (rd x))
    have eq : step (a.map (rd x)) g = a.map (rd x) ++ [v] := by simp only [step,v,arg_sem]
    cases hd : drop g.op (args a g) with
    | some z =>
      have vz := drop_sem x _ _ _ hd
      have va : valid (a++[z]) x.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | hz
        · exact validity _ ha
        · have he : some i = z := by simpa using hz
          subst z
          exact args_valid a g _ validity _ (drop_mem _ _ _ hd)
      simpa only [List.foldl_cons,eq,plan,hd,List.map_append,List.map_cons,List.map_nil,← vz] using ih (a++[z]) x va
    | none =>
      let y := x ++ [v]
      have hy : y.length = x.length+1 := by simp [y]
      have gate : step x (wired g (args a g) x.length) = y := by
        unfold step wired
        simp only [wired_sem]
        rfl
      have mapped : (a++[some x.length]).map (rd y) = a.map (rd x)++[v] := by
        simp [y,prefix_rd x a v validity,rd,List.getD_eq_getElem?_getD]
      have va : valid (a++[some x.length]) y.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | haz
        · have hi := validity _ ha
          omega
        · have hi : i=x.length := by simpa using haz
          omega
      have next := ih (a++[some x.length]) y va
      rw [mapped,hy] at next
      simpa only [List.foldl_cons,eq,plan,hd,gate] using next

theorem plan_size (gs : List Gate) (a : List Ref) (lim : Nat) :
    (plan lim a gs).1.length ≤ gs.length := by
  induction gs generalizing a lim with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    cases hd : drop g.op (args a g) with
    | some z => simpa only [plan,hd,List.length_cons] using (ih (a++[z]) lim).trans (Nat.le_succ _)
    | none => simpa only [plan,hd,List.length_cons] using Nat.succ_le_succ (ih (a++[some lim]) (lim+1))

theorem plan_legal (gs : List Gate) (a : List Ref) (lim : Nat)
    (ok : ∀ g ∈ gs, legal g) : ∀ g ∈ (plan lim a gs).1, legal g := by
  induction gs generalizing a lim with
  | nil => simp [plan]
  | cons g gs ih =>
    have tail : ∀ k∈gs, legal k := fun k hk => ok k (List.mem_cons_of_mem _ hk)
    cases hd : drop g.op (args a g) with
    | some z => simpa only [plan,hd] using ih (a++[z]) lim tail
    | none =>
      simp only [plan,hd,List.mem_cons]
      intro k hk
      rcases hk with rfl | h
      · simpa [legal,wired,args] using ok g (by simp)
      · exact ih _ _ tail k h

private theorem must_drop {op : GateOp} {as : List Ref} (hop : op=.and ∨ op=.or)
    (sz : as.length≤2) (hz : none ∈ as) : ∃ z, drop op as=some z := by
  cases as with
  | nil => simp at hz
  | cons a t =>
    cases t with
    | nil => cases a <;> rcases hop with rfl|rfl <;> simp_all [drop]
    | cons b t =>
      cases t with
      | nil => cases a <;> cases b <;> rcases hop with rfl|rfl <;> simp_all [drop]
      | cons c t => simp at sz

theorem plan_strict (gs : List Gate) (a : List Ref) (lim p : Nat)
    (validp : p < a.length) (pinned : a.getD p none=none)
    (ok : ∀ g∈gs, legal g) (used : ∃ g∈gs, p∈g.inputs) :
    (plan lim a gs).1.length < gs.length := by
  induction gs generalizing lim a with
  | nil => simp at used
  | cons g gs ih =>
    have tail : ∀ k∈gs, legal k := fun k hk => ok k (List.mem_cons_of_mem _ hk)
    by_cases hp : p∈g.inputs
    · have hz : none ∈ args a g := List.mem_map.mpr ⟨p,hp,pinned⟩
      obtain ⟨hop,sz⟩ := ok g (by simp)
      obtain ⟨z, hd⟩ := must_drop (by simpa using hop) (by simpa [args] using sz) hz
      simpa only [plan,hd,List.length_cons] using Nat.lt_succ_of_le (plan_size gs (a++[z]) lim)
    · obtain ⟨k,hk,hit⟩ := used
      have htt : ∃ u∈gs, p∈u.inputs := ⟨k,(List.mem_cons.mp hk).resolve_left (by rintro rfl; exact hp hit),hit⟩
      have go (z : Ref) (l : Nat) : (plan l (a++[z]) gs).1.length < gs.length := by
        apply ih _ _ (by simp; omega) _ tail htt
        exact (List.getD_append _ _ _ _ validp).trans pinned
      cases hd : drop g.op (args a g) with
      | none => simpa only [plan,hd,List.length_cons] using Nat.succ_lt_succ (go _ (lim+1))
      | some z => simpa only [plan,hd,List.length_cons] using (go z lim).trans_le (Nat.le_succ _)

private theorem lookup_map (x : List Bool) (a : List Ref) (i : Nat) :
    (a.map (rd x)).getD i false = rd x (a.getD i none) := by
  simpa [args] using arg_sem x a ⟨.or,[i]⟩

private theorem wire_count (gs : List Gate) (x : List Bool) :
    (gs.foldl step x).length = x.length+gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp [ih,step]; omega

def specialize (lim : Nat) (a : List Ref) (C : Circuit) : Circuit :=
  let w := plan lim a C.gates
  ⟨w.1,(w.2.getD C.output none).getD (lim+w.1.length)⟩

theorem specialize_eval (C : Circuit) (a : List Ref) (x : List Bool) (v : valid a x.length) :
    (specialize x.length a C).eval x = C.eval (a.map (rd x)) := by
  let z := plan x.length a C.gates
  let y := z.1.foldl step x
  change y.getD ((z.2.getD C.output none).getD (x.length+z.1.length)) false =
    (C.gates.foldl step (a.map (rd x))).getD C.output false
  rw [plan_sound C.gates a x v]
  change _ = (z.2.map (rd y)).getD C.output false
  rw [lookup_map]
  cases he : z.2.getD C.output none with
  | none =>
    have hy : y.length = x.length+z.1.length := wire_count _ _
    simp [rd,←hy,List.getD_eq_getElem?_getD]
  | some i => rfl

theorem specialize_mono (C : Circuit) (a : List Ref) (n : Nat) (h : Monotone2 C) :
    Monotone2 (specialize n a C) := plan_legal C.gates a n h

theorem specialize_smaller (C : Circuit) (a : List Ref) (n p : Nat) (h : Monotone2 C)
    (hp : p<a.length) (pin : a.getD p none = none) (used : ∃ g∈C.gates,p∈g.inputs) :
    (specialize n a C).size < C.size := plan_strict _ _ _ p hp pin h used

def leOff (p : Nat) (x y : List Bool) : Prop :=
  x.length=y.length ∧ ∀ i, i≠p → x.getD i false=true → y.getD i false=true

private theorem gate_order (op : GateOp) (w : List Nat) (f h : Nat → Bool)
    (ok : op=.and ∨ op=.or) (asc : ∀ i∈w, f i=true → h i=true) :
    op.eval (w.map f) = true → op.eval (w.map h) = true := by
  rcases ok with rfl|rfl
  · simp [GateOp.eval,List.all_eq_true]
    exact fun hf i hi => asc i hi (hf i hi)
  · simp [GateOp.eval,List.any_eq_true]
    intro i hi hf
    exact ⟨i,hi,asc i hi hf⟩

private theorem step_order {p} {x y : List Bool} (ord : leOff p x y) (g : Gate)
    (ok : legal g) (unread : p∉g.inputs) : leOff p (step x g) (step y g) := by
  obtain ⟨hl,ho⟩ := ord
  constructor
  · simp [step,hl]
  · intro i hi
    by_cases lt : i<x.length
    · simpa only [step,List.getD_append _ _ _ _ lt,List.getD_append _ _ _ _ (hl ▸ lt)] using ho i hi
    · have hx : x.length ≤ i := by omega
      have hy : y.length ≤ i := by omega
      simp only [step,List.getD_append_right _ _ _ _ hx,List.getD_append_right _ _ _ _ hy,hl]
      cases h : i-y.length with
      | zero =>
        apply gate_order _ _ _ _ (by simpa using ok.1)
        intro j hj
        exact ho j (by rintro rfl; exact unread hj)
      | succ k => simp [List.getD_eq_getElem?_getD]

theorem unread_order (C : Circuit) (p : Nat) (x y : List Bool) (h : Monotone2 C)
    (ord : leOff p x y) (unread : ∀g∈C.gates,p∉g.inputs) (out : C.output ≠ p) :
    C.eval x=true → C.eval y=true := by
  have go (gs : List Gate) (hx : ∀g∈gs, legal g) (hu : ∀g∈gs,p∉g.inputs) :
      ∀ a b, leOff p a b → leOff p (gs.foldl step a) (gs.foldl step b) := by
    induction gs with
    | nil => exact fun _ _ hh => hh
    | cons g gs ih =>
      intro a b hh
      exact ih (fun k hk => hx k (by simp [hk])) (fun k hk => hu k (by simp [hk])) _ _
        (step_order hh g (hx g (by simp)) (hu g (by simp)))
  exact (go _ h unread x y ord).2 C.output out

private theorem original_wire (gs : List Gate) (x : List Bool) (p : Nat) (hp : p<x.length) :
    (gs.foldl step x).getD p false = x.getD p false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,ih _ (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hp

theorem needed (C : Circuit) (p : Nat) (x y z : List Bool) (h : Monotone2 C)
    (ord : leOff p x y) (yes : C.eval x=true) (no : C.eval y=false)
    (hz : p<z.length) (diff : C.eval z ≠ z.getD p false) : ∃ g∈C.gates, p∈g.inputs := by
  by_contra! none
  have hout : C.output ≠ p := by
    intro eq
    apply diff
    change (C.gates.foldl step z).getD C.output false = z.getD p false
    rw [eq,original_wire _ _ _ hz]
  have hh := unread_order C p x y h ord none hout yes
  simp [no] at hh

def ordB (p : Nat) (x y : List Bool) : Bool :=
  x.length==y.length && (List.range x.length).all (fun i => (i==p) || !(x.getD i false) || y.getD i false)

theorem ord_of {p x y} (h : ordB p x y = true) : leOff p x y := by
  simp only [ordB,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨hlen,hall⟩ := h
  refine ⟨hlen,?_⟩
  intro i hne yes
  by_cases hi : i<x.length
  · have hu := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
    have on : x[i]?.getD false = true := by simpa [List.getD_eq_getElem?_getD] using yes
    simpa [hne,on,List.getD_eq_getElem?_getD] using hu
  · have hn : x.length ≤ i := Nat.le_of_not_gt hi
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hn] at yes

def validB (a : List Ref) (n : Nat) : Bool :=
  a.all (fun o => match o with | none => true | some i => decide (i<n))

theorem valid_of {a n} (h : validB a n=true) : valid a n := by
  intro i hi
  simpa using List.all_eq_true.mp h (some i) hi

open PEqualNP.Represents

theorem pin_transfer {n m r c : Nat} (A : Fin n → Fin m → Bool) (B : Fin r → Fin c → Bool)
    (a : List Ref) (p k : Nat) (hp : p<a.length) (pin : a.getD p none=none)
    (validity : validB a (r+c)=true)
    (keep : ∀ i j, ∃ u v, a.map (rd (oneEach i j)) = oneEach u v ∧ A u v = B i j)
    (w : ∃ u v i j, ordB p (oneEach u v) (oneEach i j)=true ∧ A u v=true ∧ A i j=false)
    (diff : ∃ u v, p < (oneEach u v).length ∧ A u v ≠ (oneEach u v).getD p false) :
    RepSizeAtMost A (k+1) → RepSizeAtMost B k := by
  rintro ⟨C, hm, hs, hr⟩
  obtain ⟨u,v,i,j,asc,yes,no⟩ := w
  obtain ⟨z,t,hl,hd⟩ := diff
  have use := needed C p _ _ _ hm (ord_of asc) ((hr u v).trans yes) ((hr i j).trans no) hl (by simpa only [hr z t] using hd)
  have small := specialize_smaller C a (r+c) p hm hp pin use
  refine ⟨specialize (r+c) a C, specialize_mono C a _ hm, by omega,?_⟩
  intro i j
  obtain ⟨u,v,embedding,agree⟩ := keep i j
  have len : (oneEach i j).length=r+c := by simp [oneEach]
  have sv : valid a (oneEach i j).length := len ▸ valid_of validity
  have hev := specialize_eval C a (oneEach i j) sv
  simpa only [len,embedding,hr u v,agree] using hev

end PromisePin

open PEqualNP.Represents PromisePin

def graph105879 (u : Fin 4) (v : Fin 5) := (105879 : Nat).testBit (5 * u.val + v.val)

def graph4971 (u : Fin 4) (v : Fin 4) := (4971 : Nat).testBit (4 * u.val + v.val)

theorem pin105879 : RepSizeAtMost graph105879 10 → RepSizeAtMost graph4971 9 :=
  pin_transfer graph105879 graph4971 [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6, some 7] 4 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

namespace Relabel

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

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

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end Relabel

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Relabel

def flipWire (i : Fin 8) : Fin 8 := [4,5,6,7,0,1,2,3].getD i.val 0
def feed (u v : Fin 4) (i : Fin 8) := (oneEach u v).getD i.val false

theorem transposedBound : ¬RepSizeAtMost graph4971 9 := by
  rintro ⟨C,hc,hs,hr⟩
  let D := relabel 8 8 flipWire C
  apply Minor.no_small D
  · intro g hg
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
    exact ⟨by simpa [relGate] using (hc b hb).1,by simpa [relGate] using (hc b hb).2⟩
  · simpa [D,relabel,Circuit.size] using hs
  · intro i j
    have a : ∀ i j : Fin 4, List.ofFn (feed i j ∘ flipWire) = oneEach j i := by decide +kernel
    have b : ∀ i j : Fin 4, List.ofFn (feed i j) = oneEach i j := by decide +kernel
    have c : ∀ i j : Fin 4, graph4971 j i = Minor.A i j := by decide +kernel
    have out : D.eval (List.ofFn (feed i j)) = C.eval (List.ofFn (feed i j ∘ flipWire)) :=
      (rel_fold 8 8 flipWire C.gates _ _ (rel_init 8 8 flipWire (feed i j))).2.2 C.output
    rw [b i j, a i j] at out
    exact out.trans ((hr j i).trans (c i j))

end PEqualNP.Outside.L_meta_100278

theorem PEqualNP.Outside.L_meta_100278 : (¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (105879 : ℕ).testBit (5 * u.val + v.val)) 10)) := by
  intro h
  exact PEqualNP.Outside.L_meta_100278.transposedBound (PEqualNP.Outside.L_meta_100278.pin105879 h)
