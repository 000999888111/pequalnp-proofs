import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_95209__k12_aux

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

theorem build_mono_k {ops : α → α → Finset α} {goal : α} {k₁ k₂ : ℕ} {av : Finset α}
    (hle : k₁ ≤ k₂) (h : build ops goal k₁ av) : build ops goal k₂ av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_mono_av {ops : α → α → Finset α} {goal : α} {k : ℕ} {av₁ av₂ : Finset α}
    (hsub : av₁ ⊆ av₂) (h : build ops goal k av₁) : build ops goal k av₂ := by
  induction k generalizing av₁ av₂ with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact Or.inl (ih hsub skip)
    · exact Or.inr ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih (Finset.insert_subset_insert z hsub) tail⟩

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

set_option maxRecDepth 100000 in
theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := fun u hu =>
          (Finset.mem_insert.mp (ht (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

theorem live_map {α β : Type} [DecidableEq α] [DecidableEq β]
    {ops1 : α → α → Finset α} {ops2 : β → β → Finset β}
    {g1 : α} {g2 : β} (f : α → β)
    (hinj : Function.Injective f) (hgoal : f g1 = g2)
    (hops : ∀ a b z, z ∈ ops1 a b → f z ∈ ops2 (f a) (f b))
    {k : ℕ} {s : Finset α} (h : live ops1 g1 k s) :
    live ops2 g2 k (s.image f) := by
  induction k generalizing s with
  | zero => change s = {g1} at h; subst h; simp [live, hgoal]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact Or.inl (ih skip)
    · refine Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun he => hab (hinj he), f z, hops a b z hz, ?_, rest.image f, ?_, ?_⟩
      · intro hm
        obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm
        exact hout (hinj he ▸ hu)
      · simp [Finset.image_insert]
      · simpa [Finset.image_insert] using ih tail

end Live

def ops (n : ℕ) (x y : BitVec n) : List (BitVec n) :=
  [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
abbrev basicOps (n : ℕ) (a b : BitVec n) : Finset (BitVec n) :=
  ((ops n a b).filter (fun z => z != 0 && z != BitVec.allOnes n)).toFinset
def nrm (n : ℕ) (u : BitVec n) : BitVec n := if u.getLsbD 0 then ~~~u else u

theorem ops_swap (n : ℕ) (a b : BitVec n) : basicOps n a b = basicOps n b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

theorem ops_diff_ij {n : ℕ} (i j : ℕ) (hi : i < n) (hj : j < n) (a b z : BitVec n)
    (hz : z ∈ basicOps n a b) (hd : z.getLsbD i ≠ z.getLsbD j) :
    a.getLsbD i ≠ a.getLsbD j ∨ b.getLsbD i ≠ b.getLsbD j := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail; obtain ⟨ha, hb⟩ := fail; apply hd
  rcases hz.1 with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
      decide_eq_true hi, decide_eq_true hj, Bool.true_and, ha, hb]

def dif (n : ℕ) (w : BitVec n) (d : ℕ) : BitVec n := (w ^^^ (w >>> d)) &&& (BitVec.allOnes n >>> d)
def unionDif (n : ℕ) (ws : List (BitVec n)) (d : ℕ) : BitVec n := ws.foldr (fun w s => dif n w d ||| s) 0
def cover (n : ℕ) (jumps : List ℕ) (t : BitVec n) (ws : List (BitVec n)) : Bool :=
  jumps.all fun d => (dif n t d &&& unionDif n ws d) == dif n t d

theorem bit_dif {n : ℕ} {w : BitVec n} {d i : ℕ} (_hi : i < n) :
    (dif n w d).getLsbD i = true ↔ i + d < n ∧ w.getLsbD i ≠ w.getLsbD (i + d) := by
  simp only [dif, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes, Bool.and_eq_true, decide_eq_true_eq, Nat.add_comm d i]
  cases w.getLsbD i <;> cases w.getLsbD (i + d) <;> simp

theorem bit_union (n : ℕ) (ws : List (BitVec n)) (d i : ℕ) :
    (unionDif n ws d).getLsbD i = true ↔ ∃ w ∈ ws, (dif n w d).getLsbD i = true := by
  induction ws with
  | nil => simp [unionDif]
  | cons w ws ih =>
    change (dif n w d ||| unionDif n ws d).getLsbD i = true ↔ _
    simp [ih]

theorem live_cover {n k : ℕ} {jumps : List ℕ} {goal : BitVec n} {ws : List (BitVec n)}
    (h : live (basicOps n) goal k ws.toFinset) : cover n jumps goal ws = true := by
  apply List.all_eq_true.mpr; intro d _
  apply beq_iff_eq.mpr; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and]
  cases hd : (dif n goal d).getLsbD i with
  | false => rfl
  | true =>
    obtain ⟨hj, hne⟩ := (bit_dif hi).mp hd
    obtain ⟨w, hw, hdw⟩ := live_separates (fun u : BitVec n => u.getLsbD i ≠ u.getLsbD (i + d))
      hne (ops_diff_ij i (i + d) hi hj) h
    rw [(bit_union n ws d i).mpr ⟨w, List.mem_toFinset.mp hw, (bit_dif hi).mpr ⟨hj, hdw⟩⟩]; rfl

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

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
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧ ws.Perm (a :: b :: rest) := by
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

def keepChoices {α : Type} (a b : α) (r : List α) : List (List α) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {α : Type} [DecidableEq α] {ws r : List α} {a b : α} {needed : Finset α}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext v; simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩; ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩; ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

def sameSet {α : Type} [BEq α] (xs ys : List α) : Bool :=
  xs.all (fun x => ys.contains x) && ys.all (fun y => xs.contains y)

theorem sameSet_sound {α : Type} [DecidableEq α] {xs ys : List α} (h : sameSet xs ys = true) :
    xs.toFinset = ys.toFinset := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  ext a; simp only [List.mem_toFinset]; exact ⟨h.1 a, h.2 a⟩

def actN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p2 :: ps, n => Nat.bit (Nat.beq (Nat.mod (Nat.div n p2) 2) 1) (actN ps n)

def actB (n : ℕ) (ps : List ℕ) (x : BitVec n) : BitVec n := BitVec.ofNat n (actN ps x.toNat)

theorem mod_div_two_pow_eq_testBit (n p : ℕ) :
    Nat.beq (Nat.mod (Nat.div n (2 ^ p)) 2) 1 = n.testBit p := by
  change Nat.beq (n / 2 ^ p % 2) 1 = n.testBit p
  rw [Nat.testBit_eq_decide_div_mod_eq]
  cases h : n / 2 ^ p % 2 with
  | zero => rfl
  | succ k =>
    have hlt : n / 2 ^ p % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk; rfl

theorem actN_testBit : ∀ (pi ps : List ℕ) (n k : ℕ),
    ps = pi.map (fun p => 2 ^ p) →
    (actN ps n).testBit k = (pi[k]?.map n.testBit).getD false
  | [], _, _, _, rfl => by simp [actN]
  | p :: pi, _, n, 0, rfl => by simp [actN, mod_div_two_pow_eq_testBit]
  | p :: pi, _, n, k + 1, rfl => by
    simp [actN, Nat.testBit_bit_succ, actN_testBit pi (pi.map (fun q => 2 ^ q)) n k rfl]

theorem actB_getLsbD (n : ℕ) (pi : List ℕ) (x : BitVec n) (k : ℕ) (hk : k < n) :
    (actB n (pi.map (fun p => 2 ^ p)) x).getLsbD k = (pi[k]?.map x.getLsbD).getD false := by
  unfold actB
  rw [BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and, actN_testBit pi _ x.toNat k rfl]
  cases pi[k]? <;> rfl

def symValid (n gsize : ℕ) (G_idx G_pow : Array (List ℕ)) (G_inv : Array ℕ) (goal : BitVec n) (g : ℕ) : Bool :=
  let pi := G_idx[g]?.getD []
  let inv := G_idx[G_inv[g]?.getD 0]?.getD []
  let ps := G_pow[g]?.getD []
  Nat.blt (G_inv[g]?.getD 0) gsize &&
  Nat.beq (G_inv[G_inv[g]?.getD 0]?.getD 0) g &&
  Nat.beq pi.length n &&
  Nat.beq inv.length n &&
  (ps == pi.map (fun p => 2 ^ p)) &&
  (actB n ps goal == goal) &&
  (List.range n).all (fun k => match pi[k]? with
    | some p => Nat.blt p n && (inv[p]? == some k)
    | none => false)

theorem actB_spec {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hvalid : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) :
    G_inv[g]?.getD 0 < gsize ∧
    G_inv[G_inv[g]?.getD 0]?.getD 0 = g ∧
    G_pow[g]?.getD [] = (G_idx[g]?.getD []).map (fun p => 2 ^ p) ∧
    actB n (G_pow[g]?.getD []) goal = goal ∧
    (∀ k < n, ∃ p < n, (G_idx[g]?.getD [])[k]? = some p ∧ (G_idx[G_inv[g]?.getD 0]?.getD [])[p]? = some k) := by
  have hv := List.all_eq_true.mp hvalid g (List.mem_range.mpr hg)
  unfold symValid at hv
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, List.all_eq_true, List.mem_range] at hv
  refine ⟨hv.1.1.1.1.1.1, Nat.eq_of_beq_eq_true hv.1.1.1.1.1.2, hv.1.1.2, hv.1.2, fun k hk => ?_⟩
  have h1 := hv.2 k hk
  cases hp : (G_idx[g]?.getD [])[k]? with
  | none => simp [hp] at h1
  | some p =>
    simp only [hp, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h1
    exact ⟨p, h1.1, rfl, h1.2⟩

theorem actB_inv_left {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) (x : BitVec n) :
    actB n (G_pow[G_inv[g]?.getD 0]?.getD []) (actB n (G_pow[g]?.getD []) x) = x := by
  obtain ⟨hinv_lt, hinv2, hpow, _, _⟩ := actB_spec hv g hg
  obtain ⟨_, _, hpow', _, hpi'⟩ := actB_spec hv (G_inv[g]?.getD 0) hinv_lt
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [hpow', actB_getLsbD n _ _ k hk]
  obtain ⟨p, hp, hkp, hpk⟩ := hpi' k hk
  rw [hinv2] at hpk
  rw [hkp]; simp only [Option.map_some, Option.getD_some]
  rw [hpow, actB_getLsbD n _ _ p hp, hpk]; simp

theorem actB_inj {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) : Function.Injective (actB n (G_pow[g]?.getD [])) :=
  Function.LeftInverse.injective (actB_inv_left hv g hg)

theorem actB_and {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) (a b : BitVec n) :
    actB n (G_pow[g]?.getD []) (a &&& b) = actB n (G_pow[g]?.getD []) a &&& actB n (G_pow[g]?.getD []) b := by
  obtain ⟨_, _, hpow, _, hpi⟩ := actB_spec hv g hg
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, hpow, actB_getLsbD n _ _ k hk, actB_getLsbD n _ _ k hk, actB_getLsbD n _ _ k hk]
  obtain ⟨p, _, hkp, _⟩ := hpi k hk
  simp [hkp, BitVec.getLsbD_and]

theorem actB_or {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) (a b : BitVec n) :
    actB n (G_pow[g]?.getD []) (a ||| b) = actB n (G_pow[g]?.getD []) a ||| actB n (G_pow[g]?.getD []) b := by
  obtain ⟨_, _, hpow, _, hpi⟩ := actB_spec hv g hg
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_or, hpow, actB_getLsbD n _ _ k hk, actB_getLsbD n _ _ k hk, actB_getLsbD n _ _ k hk]
  obtain ⟨p, _, hkp, _⟩ := hpi k hk
  simp [hkp, BitVec.getLsbD_or]

theorem actB_not {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) (a : BitVec n) :
    actB n (G_pow[g]?.getD []) (~~~a) = ~~~actB n (G_pow[g]?.getD []) a := by
  obtain ⟨_, _, hpow, _, hpi⟩ := actB_spec hv g hg
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_not, hpow, actB_getLsbD n _ _ k hk, actB_getLsbD n _ _ k hk]
  obtain ⟨p, hp, hkp, _⟩ := hpi k hk
  simp [hkp, hk, hp]

theorem actB_zero {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) : actB n (G_pow[g]?.getD []) 0 = 0 := by
  obtain ⟨_, _, hpow, _, hpi⟩ := actB_spec hv g hg
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [hpow, actB_getLsbD n _ _ k hk]
  obtain ⟨p, _, hkp, _⟩ := hpi k hk
  simp [hkp]

theorem actB_allOnes {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) : actB n (G_pow[g]?.getD []) (BitVec.allOnes n) = BitVec.allOnes n := by
  obtain ⟨_, _, hpow, _, hpi⟩ := actB_spec hv g hg
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [hpow, actB_getLsbD n _ _ k hk]
  obtain ⟨p, hp, hkp, _⟩ := hpi k hk
  rw [hkp]
  simp only [Option.map_some, Option.getD_some, BitVec.getLsbD_allOnes, hk, hp, decide_true]

theorem actB_ops {n gsize : ℕ} {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {goal : BitVec n}
    (hv : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (g : ℕ) (hg : g < gsize) (a b z : BitVec n) (hz : z ∈ basicOps n a b) :
    actB n (G_pow[g]?.getD []) z ∈ basicOps n (actB n (G_pow[g]?.getD []) a) (actB n (G_pow[g]?.getD []) b) := by
  simp only [basicOps, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hz ⊢
  refine ⟨?_, fun e => hz.2.1 (actB_inj hv g hg (e.trans (actB_zero hv g hg).symm)),
               fun e => hz.2.2 (actB_inj hv g hg (e.trans (actB_allOnes hv g hg).symm))⟩
  have hz' := hz.1
  simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hz' ⊢
  rcases hz' with rfl | rfl | rfl | rfl
  · left; exact actB_and hv g hg a b
  · right; left; exact actB_or hv g hg a b
  · right; right; left; rw [actB_and hv g hg, actB_not hv g hg]
  · right; right; right; rw [actB_and hv g hg, actB_not hv g hg]

def checkChildP (n k : ℕ) (targets : List (List (BitVec n))) (nxt : List (BitVec n)) : Bool :=
  decide (nxt.length > k) || targets.any (fun t => sameSet nxt t)

def checkStepP (n : ℕ) (jumps : List ℕ) (goal : BitVec n) (k extra : ℕ)
    (targets : List (List (BitVec n))) (a b : BitVec n) (r : List (BitVec n)) : Bool :=
  (ops n a b).all fun w =>
    (w == 0 || w == BitVec.allOnes n || w == a || w == b || r.contains w) ||
    (!cover n jumps goal (w :: r) || checkChildP n k targets (w :: r)) &&
    ((extra == 0) ||
      ((!cover n jumps goal (w :: a :: r) || checkChildP n k targets (w :: a :: r)) &&
       (!cover n jumps goal (w :: b :: r) || checkChildP n k targets (w :: b :: r)))) &&
    ((extra < 2) || !cover n jumps goal (w :: a :: b :: r) || checkChildP n k targets (w :: a :: b :: r))

def checkNodeP (n : ℕ) (jumps : List ℕ) (goal : BitVec n) (gsize : ℕ) (G_pow : Array (List ℕ))
    (k : ℕ) (cur prev : Array (List (BitVec n) × List (ℕ × ℕ))) (i : ℕ) : Bool :=
  match cur[i]? with
  | none => false
  | some (ws, hs) =>
    decide ws.Nodup && !(ws.contains goal) && decide (ws.length ≤ k + 1) &&
    hs.all (fun p => Nat.blt p.1 gsize && Nat.blt p.2 prev.size) &&
    let targets := hs.map (fun p => (prev[p.2]?.getD ([], [])).1.map (actB n (G_pow[p.1]?.getD [])))
    let extra := k + 1 - ws.length
    (pairs ws).all (fun (a, b, r) => checkStepP n jumps goal k extra targets a b r)

def checkBlockP (n : ℕ) (jumps : List ℕ) (goal : BitVec n) (gsize : ℕ) (G_pow : Array (List ℕ))
    (k : ℕ) (cur prev : Array (List (BitVec n) × List (ℕ × ℕ))) (start : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => checkNodeP n jumps goal gsize G_pow k cur prev (start + m) &&
      checkBlockP n jumps goal gsize G_pow k cur prev start m

theorem checkBlockP_at {n gsize k start m : ℕ} {jumps : List ℕ} {goal : BitVec n} {G_pow : Array (List ℕ)}
    {cur prev : Array (List (BitVec n) × List (ℕ × ℕ))}
    (h : checkBlockP n jumps goal gsize G_pow k cur prev start m = true) (j : ℕ) (lo : start ≤ j) (hi : j < start + m) :
    checkNodeP n jumps goal gsize G_pow k cur prev j = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [checkBlockP, Bool.and_eq_true] at h
    by_cases eq : j = start + m
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)

theorem node_sound_P {n gsize k i : ℕ} {jumps : List ℕ} {goal : BitVec n}
    {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ}
    {cur prev : Array (List (BitVec n) × List (ℕ × ℕ))}
    (hk : 0 < k) (hi : i < cur.size)
    (hvalid : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (hprev : ∀ j < prev.size, ¬ live (basicOps n) goal (k - 1) (prev[j]?.getD ([], [])).1.toFinset)
    (hchk : checkNodeP n jumps goal gsize G_pow k cur prev i = true) :
    ¬ live (basicOps n) goal k (cur[i]?.getD ([], [])).1.toFinset := by
  rcases hci : cur[i] with ⟨ws, hs⟩
  have hget : cur[i]? = some (ws, hs) := by rw [Array.getElem?_eq_getElem hi, hci]
  unfold checkNodeP at hchk
  rw [hget] at hchk ⊢
  dsimp only at hchk ⊢
  simp only [Option.getD_some]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, List.all_eq_true, Nat.blt_eq] at hchk
  obtain ⟨⟨⟨⟨hnd, hng⟩, hlen⟩, hhs⟩, hall⟩ := hchk
  let targets := hs.map (fun p => (prev[p.2]?.getD ([], [])).1.map (actB n (G_pow[p.1]?.getD [])))
  have htargets : ∀ t ∈ targets, ¬ live (basicOps n) goal (k - 1) t.toFinset := by
    intro t ht
    obtain ⟨⟨g, c⟩, hmem, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hg, hc⟩ := hhs (g, c) hmem
    intro hlive
    have hinv_lt := (actB_spec hvalid g hg).1
    have hinv_g := (actB_spec hvalid (G_inv[g]?.getD 0) hinv_lt).2.2.2.1
    have himg := live_map (actB n (G_pow[G_inv[g]?.getD 0]?.getD [])) (actB_inj hvalid _ hinv_lt)
      hinv_g (actB_ops hvalid _ hinv_lt) hlive
    have hset : (((prev[c]?.getD ([], [])).1.map (actB n (G_pow[g]?.getD []))).toFinset.image
        (actB n (G_pow[G_inv[g]?.getD 0]?.getD []))) = (prev[c]?.getD ([], [])).1.toFinset := by
      ext u; simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; rwa [actB_inv_left hvalid g hg v]
      · intro hu; exact ⟨actB n (G_pow[g]?.getD []) u, ⟨u, hu, rfl⟩, actB_inv_left hvalid g hg u⟩
    rw [hset] at himg
    exact hprev c hc himg
  intro hlive
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq] at hlive
  rcases first_live hlive with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs_eq, tail⟩
  · have hmem : goal ∈ ws.toFinset := done.symm ▸ Finset.mem_singleton_self _
    exact hng (List.mem_toFinset.mp hmem)
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have check_pair {a b : BitVec n} (hpair : (a, b, r) ∈ pairs ws)
        (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed))
        (hop : z ∈ basicOps n a b) : False := by
      obtain ⟨kept, hkept, hnk, hfin⟩ := recover_kept perm hnd hset
      have hznot : z ≠ a ∧ z ≠ b ∧ z ∉ r := by
        refine ⟨fun e => hout (by rw [hset, e]; simp), fun e => hout (by rw [hset, e]; simp), ?_⟩
        intro hr
        exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
      have hznew : z ∉ kept := by
        intro hu; apply hout; rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hndc : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have htail : live (basicOps n) goal (k - 1) (z :: kept).toFinset := by simpa [hfin] using tail
      have hcard := live_card htail
      rw [List.toFinset_card_of_nodup hndc] at hcard
      have hcov : cover n jumps goal (z :: kept) = true := live_cover htail
      have hstep := hall (a, b, r) hpair
      unfold checkStepP at hstep
      dsimp only at hstep
      simp only [basicOps, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hop
      have hw := List.all_eq_true.mp hstep z hop.1
      have hskip : (z == 0 || z == BitVec.allOnes n || z == a || z == b || r.contains z) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.contains_eq_mem, decide_eq_false_iff_not]
        exact ⟨⟨⟨⟨hop.2.1, hop.2.2⟩, hznot.1⟩, hznot.2.1⟩, hznot.2.2⟩
      rw [hskip, Bool.false_or] at hw
      simp only [Bool.and_eq_true] at hw
      have plen := perm.length_eq
      simp only [List.length_cons] at plen
      have close (hc : checkChildP n k targets (z :: kept) = true) : False := by
        unfold checkChildP at hc
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
        rcases hc with hgt | ⟨t, ht, hss⟩
        · omega
        · rw [sameSet_sound hss] at htail
          exact htargets t ht htail
      simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hkept
      rcases hkept with hkr | rfl | rfl | rfl
      · subst kept
        have h1 := hw.1.1
        rw [hcov] at h1; simp only [Bool.not_true, Bool.false_or] at h1
        exact close h1
      · have h1 := hw.1.2
        have hex : k + 1 - ws.length ≠ 0 := by simp only [List.length_cons] at hcard; omega
        simp only [beq_eq_false_iff_ne.mpr hex, Bool.false_or, Bool.and_eq_true] at h1
        have h2 := h1.1
        rw [hcov] at h2; simp only [Bool.not_true, Bool.false_or] at h2
        exact close h2
      · have h1 := hw.1.2
        have hex : k + 1 - ws.length ≠ 0 := by simp only [List.length_cons] at hcard; omega
        simp only [beq_eq_false_iff_ne.mpr hex, Bool.false_or, Bool.and_eq_true] at h1
        have h2 := h1.2
        rw [hcov] at h2; simp only [Bool.not_true, Bool.false_or] at h2
        exact close h2
      · have h1 := hw.2
        have hex : ¬ (k + 1 - ws.length < 2) := by simp only [List.length_cons] at hcard; omega
        simp only [decide_eq_false hex, Bool.false_or] at h1
        rw [hcov] at h1; simp only [Bool.not_true, Bool.false_or] at h1
        exact close h1
    rcases hm with direct | swap
    · exact check_pair direct hp hs_eq hz
    · exact check_pair swap (hp.trans (.swap _ _ _)) (by rw [hs_eq, Finset.insert_comm]) (ops_swap n a b ▸ hz)

theorem level_sound_P {n gsize k : ℕ} {jumps : List ℕ} {goal : BitVec n}
    {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ}
    {cur prev : Array (List (BitVec n) × List (ℕ × ℕ))}
    (hk : 0 < k)
    (hvalid : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (hprev : ∀ j < prev.size, ¬ live (basicOps n) goal (k - 1) (prev[j]?.getD ([], [])).1.toFinset)
    (hblk : ∀ i < cur.size, checkNodeP n jumps goal gsize G_pow k cur prev i = true) :
    ∀ i < cur.size, ¬ live (basicOps n) goal k (cur[i]?.getD ([], [])).1.toFinset :=
  fun i hi => node_sound_P hk hi hvalid hprev (hblk i hi)

theorem no_build_of_top {n gsize k rg : ℕ} {jumps : List ℕ} {goal : BitVec n}
    {G_idx G_pow : Array (List ℕ)} {G_inv : Array ℕ} {rows top_ws : List (BitVec n)}
    (hvalid : (List.range gsize).all (symValid n gsize G_idx G_pow G_inv goal) = true)
    (hrg : rg < gsize)
    (hsub : rows.sublists.filter (fun ws => cover n jumps goal ws) = [rows])
    (hmatch : sameSet (rows.map (actB n (G_pow[rg]?.getD []))) top_ws = true)
    (hdead : ¬ live (basicOps n) goal k top_ws.toFinset) :
    ¬ build (basicOps n) goal k rows.toFinset := by
  intro hb
  obtain ⟨s, hs, hl⟩ := compress hb
  let ws := rows.filter (· ∈ s)
  have hsubl : ws.Sublist rows := List.filter_sublist
  have heq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hcov : cover n jumps goal ws = true := live_cover (heq.symm ▸ hl)
  have hmem : ws ∈ rows.sublists.filter (fun zs => cover n jumps goal zs) :=
    List.mem_filter.mpr ⟨List.mem_sublists.mpr hsubl, hcov⟩
  rw [hsub, List.mem_singleton] at hmem
  have hs_eq : s = rows.toFinset := by rw [← heq, hmem]
  have hl_rows : live (basicOps n) goal k rows.toFinset := hs_eq ▸ hl
  have hrg_g := (actB_spec hvalid rg hrg).2.2.2.1
  have hrot := live_map (actB n (G_pow[rg]?.getD [])) (actB_inj hvalid rg hrg) hrg_g (actB_ops hvalid rg hrg) hl_rows
  have himg : rows.toFinset.image (actB n (G_pow[rg]?.getD [])) =
      (rows.map (actB n (G_pow[rg]?.getD []))).toFinset := by
    ext u; simp [List.mem_map]
  rw [himg, sameSet_sound hmatch] at hrot
  exact hdead hrot
def jumps6 : List ℕ := [1,2,4,8,16,32]

def jumps7 : List ℕ := [1,2,4,8,16,32,64]

def rows6 : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def projN {m : ℕ} : List ℕ → BitVec m → ℕ
  | [], _ => 0
  | idx :: idxs, w => Nat.bit (w.getLsbD idx) (projN idxs w)

theorem projN_testBit {m : ℕ} : ∀ (idxs : List ℕ) (w : BitVec m) (k : ℕ),
    (projN idxs w).testBit k = (idxs[k]?.map w.getLsbD).getD false
  | [], _, _ => by simp [projN]
  | idx :: idxs, w, 0 => by simp [projN]
  | idx :: idxs, w, k + 1 => by simp [projN, Nat.testBit_bit_succ, projN_testBit idxs w k]

def projB (n : ℕ) {m : ℕ} (idxs : List ℕ) (w : BitVec m) : BitVec n := BitVec.ofNat n (projN idxs w)
def projS (n : ℕ) {m : ℕ} (idxs : List ℕ) (w : BitVec m) : BitVec n := nrm n (projB n idxs w)

theorem projB_getLsbD (n : ℕ) {m : ℕ} (idxs : List ℕ) (w : BitVec m) (k : ℕ) (hk : k < n) :
    (projB n idxs w).getLsbD k = (idxs[k]?.map w.getLsbD).getD false := by
  unfold projB; rw [BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and, projN_testBit]

theorem projB_and (n : ℕ) {m : ℕ} (idxs : List ℕ) (a b : BitVec m) :
    projB n idxs (a &&& b) = projB n idxs a &&& projB n idxs b := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, projB_getLsbD n _ _ k hk, projB_getLsbD n _ _ k hk, projB_getLsbD n _ _ k hk]
  cases idxs[k]? <;> simp [BitVec.getLsbD_and]

theorem projB_or (n : ℕ) {m : ℕ} (idxs : List ℕ) (a b : BitVec m) :
    projB n idxs (a ||| b) = projB n idxs a ||| projB n idxs b := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_or, projB_getLsbD n _ _ k hk, projB_getLsbD n _ _ k hk, projB_getLsbD n _ _ k hk]
  cases idxs[k]? <;> simp [BitVec.getLsbD_or]

theorem projB_not (n : ℕ) {m : ℕ} (idxs : List ℕ) (hlen : idxs.length = n) (hlt : ∀ idx ∈ idxs, idx < m) (a : BitVec m) :
    projB n idxs (~~~a) = ~~~projB n idxs a := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_not, projB_getLsbD n _ _ k hk, projB_getLsbD n _ _ k hk]
  have hk' : k < idxs.length := by omega
  rw [List.getElem?_eq_getElem hk']
  have hmem := hlt idxs[k] (List.getElem_mem hk')
  simp [hk, hmem]

theorem projB_zero (n : ℕ) {m : ℕ} (idxs : List ℕ) : projB n idxs (0 : BitVec m) = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [projB_getLsbD n _ _ k hk]; cases idxs[k]? <;> simp

theorem projB_mask (n : ℕ) {m : ℕ} (idxs : List ℕ) (mask : BitVec m)
    (hm : ∀ idx ∈ idxs, mask.getLsbD idx = true) (w : BitVec m) :
    projB n idxs (w &&& mask) = projB n idxs w := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [projB_getLsbD n _ _ k hk, projB_getLsbD n _ _ k hk]
  cases h : idxs[k]? with
  | none => rfl
  | some idx =>
    have hmem : idx ∈ idxs := List.mem_of_getElem? h
    simp [BitVec.getLsbD_and, hm idx hmem]

theorem nrm_bit0 (n : ℕ) (hn : 0 < n) (u : BitVec n) : (nrm n u).getLsbD 0 = false := by
  unfold nrm
  cases h : u.getLsbD 0
  · simp only [Bool.false_eq_true, ite_false, h]
  · simp only [ite_true, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, h, Bool.not_true]

theorem projS_ne_allOnes (n : ℕ) (hn : 0 < n) {m : ℕ} (idxs : List ℕ) (w : BitVec m) :
    projS n idxs w ≠ BitVec.allOnes n := by
  intro h
  have := nrm_bit0 n hn (projB n idxs w)
  change (projS n idxs w).getLsbD 0 = false at this
  rw [h, BitVec.getLsbD_allOnes, decide_eq_true hn] at this
  exact Bool.noConfusion this

theorem nrm_zero (n : ℕ) : nrm n 0 = 0 := by unfold nrm; simp
theorem projS_zero (n : ℕ) {m : ℕ} (idxs : List ℕ) : projS n idxs (0 : BitVec m) = 0 := by
  unfold projS; rw [projB_zero, nrm_zero]
theorem projS_mask (n : ℕ) {m : ℕ} (idxs : List ℕ) (mask : BitVec m)
    (hm : ∀ idx ∈ idxs, mask.getLsbD idx = true) (w : BitVec m) :
    projS n idxs (w &&& mask) = projS n idxs w := by
  unfold projS; rw [projB_mask n idxs mask hm w]

theorem nrm_neg (n : ℕ) (hn : 0 < n) (u : BitVec n) : nrm n (~~~u) = nrm n u := by
  unfold nrm
  cases h : u.getLsbD 0
  · have h1 : (~~~u).getLsbD 0 = true := by
      simp only [BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, h, Bool.not_false]
    rw [h1]; simp only [ite_true, ite_false, Bool.false_eq_true, BitVec.not_not]
  · have h1 : (~~~u).getLsbD 0 = false := by
      simp only [BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, h, Bool.not_true]
    rw [h1]; simp only [ite_true, ite_false, Bool.false_eq_true]

theorem projS_not (n : ℕ) (hn : 0 < n) {m : ℕ} (idxs : List ℕ) (hlen : idxs.length = n)
    (hlt : ∀ idx ∈ idxs, idx < m) (w : BitVec m) :
    projS n idxs (~~~w) = projS n idxs w := by
  unfold projS; rw [projB_not n idxs hlen hlt w, nrm_neg n hn]

theorem nrm_ops (n : ℕ) (hn : 0 < n) (x y z : BitVec n) (hx : x.getLsbD 0 = false) (hy : y.getLsbD 0 = false)
    (hz : z ∈ ops n x y ∨ z ∈ ops n (~~~x) y ∨ z ∈ ops n x (~~~y) ∨ z ∈ ops n (~~~x) (~~~y)) :
    nrm n z ∈ ops n x y := by
  have nrm_f (u : BitVec n) (hu : u.getLsbD 0 = false) : nrm n u = u := by
    unfold nrm; simp only [hu, Bool.false_eq_true, ite_false]
  have nrm_t (u : BitVec n) (hu : u.getLsbD 0 = true) : nrm n u = ~~~u := by
    unfold nrm; simp only [hu, ite_true]
  have b_eq (u v : BitVec n) (h : ∀ i < n, u.getLsbD i = v.getLsbD i) : u = v := BitVec.eq_of_getLsbD_eq h
  simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
  rcases hz with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · left; exact nrm_f _ (by simp only [BitVec.getLsbD_and, hx, hy, Bool.and_false])
  · right; left; exact nrm_f _ (by simp only [BitVec.getLsbD_or, hx, hy, Bool.or_false])
  · right; right; left; exact nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.false_and])
  · right; right; right; exact nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.false_and])
  · right; right; right
    rw [nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.and_false])]
    exact BitVec.and_comm ..
  · right; right; left
    rw [nrm_t _ (by simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.not_false, Bool.true_or])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · right; left
    rw [nrm_t _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, hx, hy, Bool.not_false, Bool.and_true])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · left
    rw [nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.false_and])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · right; right; left
    exact nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.false_and])
  · right; right; right
    rw [nrm_t _ (by simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.not_false, Bool.or_true])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · left
    rw [nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.false_and])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · right; left
    rw [nrm_t _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, hx, hy, Bool.not_false, Bool.and_true])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · right; left
    rw [nrm_t _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, hx, hy, Bool.not_false, Bool.and_true])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · left
    rw [nrm_t _ (by simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.not_false, Bool.true_or])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · right; right; right
    rw [nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.not_false, Bool.not_true, Bool.and_false])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · right; right; left
    rw [nrm_f _ (by simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hn, Bool.true_and, hx, hy, Bool.not_false, Bool.not_true, Bool.and_false])]
    exact b_eq _ _ fun i hi => by simp only [BitVec.getLsbD_not, BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]; cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem projS_ops (n : ℕ) (hn : 0 < n) {m : ℕ} (idxs : List ℕ) (hlen : idxs.length = n)
    (hlt : ∀ idx ∈ idxs, idx < m) (a b z : BitVec m) (hz : z ∈ ops m a b) :
    projS n idxs z ∈ ops n (projS n idxs a) (projS n idxs b) := by
  have hrest : projB n idxs z ∈ ops n (projB n idxs a) (projB n idxs b) := by
    simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl
    · left; exact projB_and n idxs a b
    · right; left; exact projB_or n idxs a b
    · right; right; left; rw [projB_and, projB_not n idxs hlen hlt]
    · right; right; right; rw [projB_and, projB_not n idxs hlen hlt]
  apply nrm_ops n hn (projS n idxs a) (projS n idxs b) (projB n idxs z) (nrm_bit0 n hn _) (nrm_bit0 n hn _)
  unfold projS nrm
  cases ha : (projB n idxs a).getLsbD 0 <;> cases hb : (projB n idxs b).getLsbD 0 <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, BitVec.not_not]
  · exact Or.inl hrest
  · exact Or.inr (Or.inr (Or.inl hrest))
  · exact Or.inr (Or.inl hrest)
  · exact Or.inr (Or.inr (Or.inr hrest))

theorem ops_zero_left (n : ℕ) (y : BitVec n) : ∀ w ∈ ops n 0 y, w = 0 ∨ w = y := by
  intro w hw; simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · left; exact BitVec.zero_and
  · right; exact BitVec.zero_or
  · left; exact BitVec.zero_and
  · right; rw [show ~~~(0 : BitVec n) = BitVec.allOnes n from BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi], BitVec.and_allOnes]

theorem ops_zero_right (n : ℕ) (x : BitVec n) : ∀ w ∈ ops n x 0, w = 0 ∨ w = x := by
  intro w hw; simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · left; exact BitVec.and_zero
  · right; exact BitVec.or_zero
  · right; rw [show ~~~(0 : BitVec n) = BitVec.allOnes n from BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi], BitVec.and_allOnes]
  · left; exact BitVec.zero_and

theorem ops_self (n : ℕ) (x : BitVec n) : ∀ w ∈ ops n x x, w = 0 ∨ w = x := by
  intro w hw; simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · right; exact BitVec.and_self
  · right; exact BitVec.or_self
  · left; exact BitVec.and_not_self x
  · left; exact BitVec.and_not_self x

def zCount {m n : ℕ} (f : BitVec m → BitVec n) (s : Finset (BitVec m)) : ℕ :=
  (s.filter (fun w => f w = 0)).card
def nonZeroImg {m n : ℕ} (f : BitVec m → BitVec n) (s : Finset (BitVec m)) : Finset (BitVec n) :=
  (s.image f).erase 0

set_option maxRecDepth 100000 in
theorem live_restrict {m n : ℕ} (hn : 0 < n) (idxs : List ℕ) (hlen : idxs.length = n)
    (hlt : ∀ idx ∈ idxs, idx < m) {opsM : BitVec m → BitVec m → Finset (BitVec m)}
    (hopsM : ∀ a b z, z ∈ opsM a b → z ∈ ops m a b)
    {g : BitVec m} {goalN : BitVec n} (hg : projS n idxs g = goalN) (hgnz : goalN ≠ 0)
    {k : ℕ} {s : Finset (BitVec m)} (h : live opsM g k s) :
    build (basicOps n) goalN (k - zCount (projS n idxs) s) (nonZeroImg (projS n idxs) s) := by
  let f : BitVec m → BitVec n := projS n idxs
  change build (basicOps n) goalN (k - zCount f s) (nonZeroImg f s)
  induction k generalizing s with
  | zero =>
    change s = {g} at h; subst h
    have hzc : zCount f {g} = 0 := by
      unfold zCount; rw [Finset.filter_singleton, if_neg (by change projS n idxs g ≠ 0; rw [hg]; exact hgnz)]; rfl
    rw [hzc]; change goalN ∈ nonZeroImg f {g}
    exact Finset.mem_erase.mpr ⟨hgnz, Finset.mem_image.mpr ⟨g, Finset.mem_singleton_self g, hg⟩⟩
  | succ k ih =>
    have hsc := live_card h
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs_eq, tail⟩
    · exact build_mono_k (by omega) (ih skip)
    · have htail := ih tail
      have hz_ops : f z ∈ ops n (f a) (f b) := projS_ops n hn idxs hlen hlt a b z (hopsM a b z hz)
      have hsub_rest : nonZeroImg f rest ⊆ nonZeroImg f s := by
        intro u hu; simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image] at hu ⊢
        obtain ⟨hne, v, hv, rfl⟩ := hu; exact ⟨hne, v, by rw [hs_eq]; simp [hv], rfl⟩
      have hcard_rest : zCount f rest ≤ zCount f (insert z rest) := by
        unfold zCount; exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert z rest))
      by_cases hza : f a = 0
      · have hzb_or := ops_zero_left n (f b) (f z) (hza ▸ hz_ops)
        have hsub : nonZeroImg f (insert z rest) ⊆ nonZeroImg f s := by
          intro u hu; simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hu ⊢
          obtain ⟨hne, v, rfl | hv, rfl⟩ := hu
          · rcases hzb_or with h0 | h1; exact (hne h0).elim; exact ⟨hne, b, hb, h1.symm⟩
          · exact ⟨hne, v, by rw [hs_eq]; simp [hv], rfl⟩
        have hm : zCount f s ≤ zCount f (insert z rest) + 1 := by
          by_cases hzb : f b = 0
          · have hzz : f z = 0 := by rcases hzb_or with h0 | h1; exact h0; exact h1.trans hzb
            have hz_nr : z ∉ rest := fun hm => hout (by rw [hs_eq]; simp [hm])
            have h1 : zCount f (insert z rest) = zCount f rest + 1 := by
              unfold zCount; rw [Finset.filter_insert, if_pos hzz, Finset.card_insert_of_notMem (by simp [hz_nr])]
            have h2 : zCount f s ≤ zCount f rest + 2 := by
              unfold zCount; rw [hs_eq, Finset.filter_insert, Finset.filter_insert, if_pos hzb, if_pos hza]
              have hc1 := Finset.card_insert_le a (insert b (rest.filter (fun w => f w = 0)))
              have hc2 := Finset.card_insert_le b (rest.filter (fun w => f w = 0))
              omega
            omega
          · have h2 : zCount f s ≤ zCount f rest + 1 := by
              unfold zCount; rw [hs_eq, Finset.filter_insert, Finset.filter_insert, if_neg hzb, if_pos hza]
              exact Finset.card_insert_le a (rest.filter (fun w => f w = 0))
            omega
        exact build_mono_k (by omega) (build_mono_av hsub htail)
      · by_cases hzb : f b = 0
        · have hza_or := ops_zero_right n (f a) (f z) (hzb ▸ hz_ops)
          have hsub : nonZeroImg f (insert z rest) ⊆ nonZeroImg f s := by
            intro u hu; simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hu ⊢
            obtain ⟨hne, v, rfl | hv, rfl⟩ := hu
            · rcases hza_or with h0 | h1; exact (hne h0).elim; exact ⟨hne, a, ha, h1.symm⟩
            · exact ⟨hne, v, by rw [hs_eq]; simp [hv], rfl⟩
          have hm : zCount f s ≤ zCount f (insert z rest) + 1 := by
            have h2 : zCount f s ≤ zCount f rest + 1 := by
              unfold zCount; rw [hs_eq, Finset.filter_insert, Finset.filter_insert, if_pos hzb, if_neg hza]
              exact Finset.card_insert_le b (rest.filter (fun w => f w = 0))
            omega
          exact build_mono_k (by omega) (build_mono_av hsub htail)
        · have hzc_eq : zCount f s = zCount f rest := by
            unfold zCount; rw [hs_eq, Finset.filter_insert, Finset.filter_insert, if_neg hzb, if_neg hza]
          have hzc_le : zCount f s ≤ k := by
            have hsubf : insert a (insert b (s.filter (fun w => f w = 0))) ⊆ s := by
              intro u hu
              rcases Finset.mem_insert.mp hu with rfl | hu
              · exact ha
              · rcases Finset.mem_insert.mp hu with rfl | hu
                · exact hb
                · exact (Finset.mem_filter.mp hu).1
            have han : a ∉ insert b (s.filter (fun w => f w = 0)) := by
              simp only [Finset.mem_insert, Finset.mem_filter, not_or]; exact ⟨hab, fun h => hza h.2⟩
            have hbn : b ∉ s.filter (fun w => f w = 0) := by
              simp only [Finset.mem_filter]; exact fun h => hzb h.2
            have hle := Finset.card_le_card hsubf
            rw [Finset.card_insert_of_notMem han, Finset.card_insert_of_notMem hbn] at hle
            unfold zCount; omega
          by_cases hzz : f z = 0
          · have hsub : nonZeroImg f (insert z rest) ⊆ nonZeroImg f s := by
              intro u hu; simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hu ⊢
              obtain ⟨hne, v, rfl | hv, rfl⟩ := hu
              · exact (hne hzz).elim
              · exact ⟨hne, v, by rw [hs_eq]; simp [hv], rfl⟩
            exact build_mono_k (by omega) (build_mono_av hsub htail)
          · by_cases heqab : f a = f b
            · have hsame := ops_self n (f a) (f z) (heqab ▸ hz_ops)
              have hsub : nonZeroImg f (insert z rest) ⊆ nonZeroImg f s := by
                intro u hu; simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hu ⊢
                obtain ⟨hne, v, rfl | hv, rfl⟩ := hu
                · rcases hsame with h0 | h1; exact (hne h0).elim; exact ⟨hne, a, ha, h1.symm⟩
                · exact ⟨hne, v, by rw [hs_eq]; simp [hv], rfl⟩
              exact build_mono_k (by omega) (build_mono_av hsub htail)
            · have hstep : build (basicOps n) goalN ((k - zCount f (insert z rest)) + 1) (nonZeroImg f s) := by
                refine Or.inr ⟨f a, ?_, f b, ?_, heqab, f z, ?_, ?_⟩
                · exact Finset.mem_erase.mpr ⟨hza, Finset.mem_image_of_mem f ha⟩
                · exact Finset.mem_erase.mpr ⟨hzb, Finset.mem_image_of_mem f hb⟩
                · simp only [basicOps, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
                  exact ⟨hz_ops, hzz, projS_ne_allOnes n hn idxs z⟩
                · apply build_mono_av _ htail
                  intro u hu; simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hu
                  obtain ⟨hne, v, rfl | hv, rfl⟩ := hu
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (hsub_rest (Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem f hv⟩))
              exact build_mono_k (by omega) hstep
def jumps5 : List ℕ := [1,2,4,8,16]

def rows5 : List (BitVec 32) := [0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000]

def nrmM64 (m : BitVec 64) (b0 : ℕ) (u : BitVec 64) : BitVec 64 :=
  if u.getLsbD b0 then (~~~u) &&& m else u &&& m

theorem projS_nrmM64 (idxs : List ℕ) (hlen : idxs.length = 32) (hlt : ∀ idx ∈ idxs, idx < 64)
    (m : BitVec 64) (hm : ∀ idx ∈ idxs, m.getLsbD idx = true) (b0 : ℕ) (u : BitVec 64) :
    projS 32 idxs (nrmM64 m b0 u) = projS 32 idxs u := by
  unfold nrmM64
  cases u.getLsbD b0
  · simp only [Bool.false_eq_true, ite_false]
    exact projS_mask 32 idxs m hm u
  · simp only [ite_true]
    rw [projS_mask 32 idxs m hm (~~~u), projS_not 32 (by decide) idxs hlen hlt u]

abbrev W6Node := List (BitVec 64) × List (BitVec 64 × BitVec 64 × BitVec 64) × List ℕ × List (ℕ × ℕ)

def checkReplay64 (m : BitVec 64) (b0 : ℕ) (bank : List (BitVec 64)) :
    List (BitVec 64 × BitVec 64 × BitVec 64) → List (BitVec 64) → Bool
  | [], targets => targets.all (fun t => nrmM64 m b0 t == 0 || bank.contains (nrmM64 m b0 t))
  | (v, a, b) :: rest, targets =>
    bank.contains a && bank.contains b && (ops 64 a b).contains v &&
    checkReplay64 m b0 (v :: bank) rest targets

theorem checkReplay64_sound (idxs : List ℕ) (hlen : idxs.length = 32) (hlt : ∀ idx ∈ idxs, idx < 64)
    (m : BitVec 64) (hm : ∀ idx ∈ idxs, m.getLsbD idx = true) (b0 : ℕ) (g : BitVec 32)
    (steps : List (BitVec 64 × BitVec 64 × BitVec 64)) (targets : List (BitVec 64)) :
    ∀ (bank : List (BitVec 64)) (k : ℕ),
      checkReplay64 m b0 bank steps targets = true →
      build (basicOps 32) g k (nonZeroImg (projS 32 idxs) targets.toFinset) →
      build (basicOps 32) g (k + steps.length) (nonZeroImg (projS 32 idxs) bank.toFinset) := by
  let f : BitVec 64 → BitVec 32 := projS 32 idxs
  have hn : 0 < 32 := by decide
  induction steps with
  | nil =>
    intro bank k hchk hb
    simp only [checkReplay64, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hchk
    simp only [List.length_nil, Nat.add_zero]
    apply build_mono_av _ hb
    intro u hu
    simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, List.mem_toFinset] at hu ⊢
    obtain ⟨hne, t, ht, rfl⟩ := hu
    rcases hchk t ht with h0 | hmem
    · exfalso; apply hne
      rw [← projS_nrmM64 idxs hlen hlt m hm b0 t, h0, projS_zero]
    · exact ⟨hne, nrmM64 m b0 t, hmem, projS_nrmM64 idxs hlen hlt m hm b0 t⟩
  | cons s rest ih =>
    obtain ⟨v, a, b⟩ := s
    intro bank k hchk hb
    simp only [checkReplay64, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨ha, hb_mem⟩, hv⟩, hrest⟩ := hchk
    have hb' := ih (v :: bank) k hrest hb
    simp only [List.length_cons, show k + (rest.length + 1) = (k + rest.length) + 1 by omega]
    have hfv : f v ∈ ops 32 (f a) (f b) := projS_ops 32 hn idxs hlen hlt a b v hv
    have hsub_ins (hmem_v : f v = 0 ∨ f v ∈ nonZeroImg f bank.toFinset) :
        nonZeroImg f (v :: bank).toFinset ⊆ nonZeroImg f bank.toFinset := by
      intro u hu
      simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, List.mem_toFinset, List.mem_cons] at hu ⊢
      obtain ⟨hne, w, rfl | hw, rfl⟩ := hu
      · rcases hmem_v with h0 | hm'
        · exact (hne h0).elim
        · exact Finset.mem_erase.mp hm' |>.imp_right (fun hi => by simpa [List.mem_toFinset] using hi)
      · exact ⟨hne, w, hw, rfl⟩
    by_cases hv0 : f v = 0
    · exact Or.inl (build_mono_av (hsub_ins (Or.inl hv0)) hb')
    · by_cases ha0 : f a = 0
      · rcases ops_zero_left 32 (f b) (f v) (ha0 ▸ hfv) with h0 | h1
        · exact (hv0 h0).elim
        · exact Or.inl (build_mono_av (hsub_ins (Or.inr (Finset.mem_erase.mpr ⟨hv0, Finset.mem_image.mpr ⟨b, List.mem_toFinset.mpr hb_mem, h1.symm⟩⟩))) hb')
      · by_cases hb0 : f b = 0
        · rcases ops_zero_right 32 (f a) (f v) (hb0 ▸ hfv) with h0 | h1
          · exact (hv0 h0).elim
          · exact Or.inl (build_mono_av (hsub_ins (Or.inr (Finset.mem_erase.mpr ⟨hv0, Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, h1.symm⟩⟩))) hb')
        · by_cases hab : f a = f b
          · rcases ops_self 32 (f a) (f v) (hab ▸ hfv) with h0 | h1
            · exact (hv0 h0).elim
            · exact Or.inl (build_mono_av (hsub_ins (Or.inr (Finset.mem_erase.mpr ⟨hv0, Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, h1.symm⟩⟩))) hb')
          · refine Or.inr ⟨f a, Finset.mem_erase.mpr ⟨ha0, Finset.mem_image_of_mem f (List.mem_toFinset.mpr ha)⟩,
              f b, Finset.mem_erase.mpr ⟨hb0, Finset.mem_image_of_mem f (List.mem_toFinset.mpr hb_mem)⟩,
              hab, f v, ?_, ?_⟩
            · simp only [basicOps, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
              exact ⟨hfv, hv0, projS_ne_allOnes 32 hn idxs v⟩
            · apply build_mono_av _ hb'
              intro u hu
              simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, List.mem_toFinset, List.mem_cons] at hu
              obtain ⟨hne, w, rfl | hw, rfl⟩ := hu
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem f (List.mem_toFinset.mpr hw)⟩)

def addNeed64 (stock needed : List (BitVec 64)) (u : BitVec 64) : List (BitVec 64) :=
  if u == 0 || stock.contains u || needed.contains u then needed else u :: needed

def buildNeeded64 (m : BitVec 64) (b0 : ℕ) (stock : List (BitVec 64)) :
    List (BitVec 64 × BitVec 64 × BitVec 64) → List (BitVec 64) → List (BitVec 64)
  | [], needed => needed
  | (w, a, b) :: rest, needed =>
    let pw := nrmM64 m b0 w
    let needed' := if needed.contains pw then addNeed64 stock (addNeed64 stock needed (nrmM64 m b0 a)) (nrmM64 m b0 b) else needed
    buildNeeded64 m b0 stock rest needed'

def buildSteps64 (m : BitVec 64) (b0 : ℕ) (needed : List (BitVec 64)) :
    List (BitVec 64 × BitVec 64 × BitVec 64) → List (BitVec 64) → List (BitVec 64 × BitVec 64 × BitVec 64)
  | [], _ => []
  | (w, a, b) :: rest, bank =>
    let pw := nrmM64 m b0 w
    let pa := nrmM64 m b0 a
    let pb := nrmM64 m b0 b
    if needed.contains pw && pw != 0 && !bank.contains pw &&
       bank.contains pa && bank.contains pb && (ops 64 pa pb).contains pw then
      (pw, pa, pb) :: buildSteps64 m b0 needed rest (pw :: bank)
    else
      buildSteps64 m b0 needed rest bank

def checkCofClose64 (lb fuel : ℕ) (m : BitVec 64) (b0 : ℕ) (stock : List (BitVec 64))
    (hist : List (BitVec 64 × BitVec 64 × BitVec 64)) (nxt : List (BitVec 64)) : Bool :=
  let flat := (nxt.filter (fun u => nrmM64 m b0 u == 0)).length
  let rem := fuel - flat
  if Nat.blt rem lb then
    let start := nxt.foldl (fun acc u => addNeed64 stock acc (nrmM64 m b0 u)) []
    if Nat.blt (start.length + rem) lb then
      let needed := buildNeeded64 m b0 stock hist.reverse start
      if Nat.blt (needed.length + rem) lb then
        let steps := buildSteps64 m b0 needed hist stock
        Nat.blt (steps.length + rem) lb && checkReplay64 m b0 stock steps nxt
      else false
    else false
  else false

theorem checkCofClose64_sound_aux (goal6 : BitVec 64) (lb : ℕ) (idxs : List ℕ) (hlen : idxs.length = 32) (hlt : ∀ idx ∈ idxs, idx < 64)
    (m : BitVec 64) (hm : ∀ idx ∈ idxs, m.getLsbD idx = true) (b0 : ℕ)
    (stock : List (BitVec 64)) (g : BitVec 32) (hgnz : g ≠ 0)
    (hg : projS 32 idxs goal6 = g)
    (hstock : stock.all (fun w => rows5.contains (projS 32 idxs w)) = true)
    (hnobuild : ¬ build (basicOps 32) g (lb - 1) rows5.toFinset)
    (fuel : ℕ) (hist : List (BitVec 64 × BitVec 64 × BitVec 64)) (nxt : List (BitVec 64))
    (hnd : nxt.Nodup) (hchk : checkCofClose64 lb fuel m b0 stock hist nxt = true) :
    ¬ live (basicOps 64) goal6 fuel nxt.toFinset := by
  intro hlive
  unfold checkCofClose64 at hchk
  dsimp only at hchk
  split at hchk
  · split at hchk
    · split at hchk
      · simp only [Bool.and_eq_true, Nat.blt_eq] at hchk
        have hops64 : ∀ a b z : BitVec 64, z ∈ basicOps 64 a b → z ∈ ops 64 a b := fun a b z hz =>
          (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
        have hres := live_restrict (by decide : 0 < 32) idxs hlen hlt hops64 hg hgnz hlive
        have hflat_le : (nxt.filter (fun u => nrmM64 m b0 u == 0)).length ≤ zCount (projS 32 idxs) nxt.toFinset := by
          have hndf : (nxt.filter (fun u => nrmM64 m b0 u == 0)).Nodup := hnd.filter _
          rw [← List.toFinset_card_of_nodup hndf]
          apply Finset.card_le_card
          intro u hu
          simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at hu
          refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu.1, ?_⟩
          rw [← projS_nrmM64 idxs hlen hlt m hm b0 u, hu.2, projS_zero]
        have hrep := checkReplay64_sound idxs hlen hlt m hm b0 g _ nxt stock _ hchk.2 hres
        have hsub : nonZeroImg (projS 32 idxs) stock.toFinset ⊆ rows5.toFinset := by
          intro u hu
          simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, List.mem_toFinset] at hu
          obtain ⟨_, v, hv, rfl⟩ := hu
          have h1 := List.all_eq_true.mp hstock v hv
          simp only [List.contains_eq_mem, decide_eq_true_eq] at h1
          exact List.mem_toFinset.mpr h1
        exact hnobuild (build_mono_k (by omega) (build_mono_av hsub hrep))
      · cases hchk
    · cases hchk
  · cases hchk

def checkChildW6 (cfLBs : Array ℕ) (cfMasks : Array (BitVec 64)) (cfB0s : Array ℕ) (cfStocks : Array (List (BitVec 64)))
    (k : ℕ) (cfs : List ℕ) (targets : List (List (BitVec 64)))
    (hist : List (BitVec 64 × BitVec 64 × BitVec 64)) (nxt : List (BitVec 64)) : Bool :=
  decide (nxt.length > k) ||
  cfs.any (fun c => checkCofClose64 (cfLBs[c]?.getD 0) (k - 1) (cfMasks[c]?.getD 0) (cfB0s[c]?.getD 0) (cfStocks[c]?.getD []) hist nxt) ||
  targets.any (fun t => sameSet nxt t)

def checkStepW6 (goal6 : BitVec 64) (cfLBs : Array ℕ) (cfMasks : Array (BitVec 64)) (cfB0s : Array ℕ) (cfStocks : Array (List (BitVec 64)))
    (k extra : ℕ) (cfs : List ℕ) (targets : List (List (BitVec 64)))
    (hist : List (BitVec 64 × BitVec 64 × BitVec 64)) (a b : BitVec 64) (r : List (BitVec 64)) : Bool :=
  (ops 64 a b).all fun w =>
    (w == 0 || w == BitVec.allOnes 64 || w == a || w == b || r.contains w) ||
    let h' := hist ++ [(w, a, b)]
    (!cover 64 jumps6 goal6 (w :: r) || checkChildW6 cfLBs cfMasks cfB0s cfStocks k cfs targets h' (w :: r)) &&
    ((extra == 0) ||
      ((!cover 64 jumps6 goal6 (w :: a :: r) || checkChildW6 cfLBs cfMasks cfB0s cfStocks k cfs targets h' (w :: a :: r)) &&
       (!cover 64 jumps6 goal6 (w :: b :: r) || checkChildW6 cfLBs cfMasks cfB0s cfStocks k cfs targets h' (w :: b :: r)))) &&
    ((extra < 2) || !cover 64 jumps6 goal6 (w :: a :: b :: r) || checkChildW6 cfLBs cfMasks cfB0s cfStocks k cfs targets h' (w :: a :: b :: r))

def checkNodeW6 (goal6 : BitVec 64) (gsize : ℕ) (g6_pow : Array (List ℕ)) (ncf : ℕ)
    (cfLBs : Array ℕ) (cfMasks : Array (BitVec 64)) (cfB0s : Array ℕ) (cfStocks : Array (List (BitVec 64)))
    (k : ℕ) (cur prev : Array W6Node) (i : ℕ) : Bool :=
  match cur[i]? with
  | none => false
  | some (ws, hist, cfs, hs) =>
    decide ws.Nodup && !(ws.contains goal6) && decide (ws.length ≤ k + 1) &&
    cfs.all (fun c => Nat.blt c ncf) &&
    hs.all (fun p => Nat.blt p.1 gsize && Nat.blt p.2 prev.size) &&
    let targets := hs.map (fun p => (prev[p.2]?.getD ([], [], [], [])).1.map (actB 64 (g6_pow[p.1]?.getD [])))
    let extra := k + 1 - ws.length
    (pairs ws).all (fun (a, b, r) => checkStepW6 goal6 cfLBs cfMasks cfB0s cfStocks k extra cfs targets hist a b r)

def checkBlockW6 (goal6 : BitVec 64) (gsize : ℕ) (g6_pow : Array (List ℕ)) (ncf : ℕ)
    (cfLBs : Array ℕ) (cfMasks : Array (BitVec 64)) (cfB0s : Array ℕ) (cfStocks : Array (List (BitVec 64)))
    (k : ℕ) (cur prev : Array W6Node) (start : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => checkNodeW6 goal6 gsize g6_pow ncf cfLBs cfMasks cfB0s cfStocks k cur prev (start + m) &&
      checkBlockW6 goal6 gsize g6_pow ncf cfLBs cfMasks cfB0s cfStocks k cur prev start m

theorem checkBlockW6_at {goal6 : BitVec 64} {gsize ncf k start m : ℕ} {g6_pow : Array (List ℕ)}
    {cfLBs cfB0s : Array ℕ} {cfMasks : Array (BitVec 64)} {cfStocks : Array (List (BitVec 64))}
    {cur prev : Array W6Node}
    (h : checkBlockW6 goal6 gsize g6_pow ncf cfLBs cfMasks cfB0s cfStocks k cur prev start m = true)
    (j : ℕ) (lo : start ≤ j) (hi : j < start + m) :
    checkNodeW6 goal6 gsize g6_pow ncf cfLBs cfMasks cfB0s cfStocks k cur prev j = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [checkBlockW6, Bool.and_eq_true] at h
    by_cases eq : j = start + m
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)

theorem node_sound_W6 {goal6 : BitVec 64} {gsize ncf k i : ℕ}
    {g6_idx g6_pow : Array (List ℕ)} {g6_inv cfLBs cfB0s : Array ℕ}
    {cfMasks : Array (BitVec 64)} {cfStocks : Array (List (BitVec 64))}
    {cur prev : Array W6Node}
    (hk : 0 < k) (hi : i < cur.size)
    (hvalid : (List.range gsize).all (symValid 64 gsize g6_idx g6_pow g6_inv goal6) = true)
    (hcof : ∀ c fuel, c < ncf → ∀ hist nxt, nxt.Nodup →
      checkCofClose64 (cfLBs[c]?.getD 0) fuel (cfMasks[c]?.getD 0) (cfB0s[c]?.getD 0) (cfStocks[c]?.getD []) hist nxt = true →
      ¬ live (basicOps 64) goal6 fuel nxt.toFinset)
    (hprev : ∀ j < prev.size, ¬ live (basicOps 64) goal6 (k - 1) (prev[j]?.getD ([], [], [], [])).1.toFinset)
    (hchk : checkNodeW6 goal6 gsize g6_pow ncf cfLBs cfMasks cfB0s cfStocks k cur prev i = true) :
    ¬ live (basicOps 64) goal6 k (cur[i]?.getD ([], [], [], [])).1.toFinset := by
  rcases hci : cur[i] with ⟨ws, hist, cfs, hs⟩
  have hget : cur[i]? = some (ws, hist, cfs, hs) := by rw [Array.getElem?_eq_getElem hi, hci]
  unfold checkNodeW6 at hchk
  rw [hget] at hchk ⊢
  dsimp only at hchk ⊢
  simp only [Option.getD_some]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, List.all_eq_true, Nat.blt_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hnd, hng⟩, hlen⟩, hcfs⟩, hhs⟩, hall⟩ := hchk
  let targets := hs.map (fun p => (prev[p.2]?.getD ([], [], [], [])).1.map (actB 64 (g6_pow[p.1]?.getD [])))
  have htargets : ∀ t ∈ targets, ¬ live (basicOps 64) goal6 (k - 1) t.toFinset := by
    intro t ht
    obtain ⟨⟨g, c⟩, hmem, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hg, hc⟩ := hhs (g, c) hmem
    intro hlive
    have hinv_lt := (actB_spec hvalid g hg).1
    have hinv_g := (actB_spec hvalid (g6_inv[g]?.getD 0) hinv_lt).2.2.2.1
    have himg := live_map (actB 64 (g6_pow[g6_inv[g]?.getD 0]?.getD [])) (actB_inj hvalid _ hinv_lt)
      hinv_g (actB_ops hvalid _ hinv_lt) hlive
    have hset : (((prev[c]?.getD ([], [], [], [])).1.map (actB 64 (g6_pow[g]?.getD []))).toFinset.image
        (actB 64 (g6_pow[g6_inv[g]?.getD 0]?.getD []))) = (prev[c]?.getD ([], [], [], [])).1.toFinset := by
      ext u; simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; rwa [actB_inv_left hvalid g hg v]
      · intro hu; exact ⟨actB 64 (g6_pow[g]?.getD []) u, ⟨u, hu, rfl⟩, actB_inv_left hvalid g hg u⟩
    rw [hset] at himg
    exact hprev c hc himg
  intro hlive
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq] at hlive
  rcases first_live hlive with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs_eq, tail⟩
  · have hmem : goal6 ∈ ws.toFinset := done.symm ▸ Finset.mem_singleton_self _
    exact hng (List.mem_toFinset.mp hmem)
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have check_pair {a b : BitVec 64} (hpair : (a, b, r) ∈ pairs ws)
        (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed))
        (hop : z ∈ basicOps 64 a b) : False := by
      obtain ⟨kept, hkept, hnk, hfin⟩ := recover_kept perm hnd hset
      have hznot : z ≠ a ∧ z ≠ b ∧ z ∉ r := by
        refine ⟨fun e => hout (by rw [hset, e]; simp), fun e => hout (by rw [hset, e]; simp), ?_⟩
        intro hr
        exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
      have hznew : z ∉ kept := by
        intro hu; apply hout; rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hndc : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have htail : live (basicOps 64) goal6 (k - 1) (z :: kept).toFinset := by simpa [hfin] using tail
      have hcard := live_card htail
      rw [List.toFinset_card_of_nodup hndc] at hcard
      have hcov : cover 64 jumps6 goal6 (z :: kept) = true := live_cover htail
      have hstep := hall (a, b, r) hpair
      unfold checkStepW6 at hstep
      dsimp only at hstep
      simp only [basicOps, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hop
      have hw := List.all_eq_true.mp hstep z hop.1
      have hskip : (z == 0 || z == BitVec.allOnes 64 || z == a || z == b || r.contains z) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.contains_eq_mem, decide_eq_false_iff_not]
        exact ⟨⟨⟨⟨hop.2.1, hop.2.2⟩, hznot.1⟩, hznot.2.1⟩, hznot.2.2⟩
      rw [hskip, Bool.false_or] at hw
      simp only [Bool.and_eq_true] at hw
      have plen := perm.length_eq
      simp only [List.length_cons] at plen
      have close (hc : checkChildW6 cfLBs cfMasks cfB0s cfStocks k cfs targets (hist ++ [(z, a, b)]) (z :: kept) = true) : False := by
        unfold checkChildW6 at hc
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
        rcases hc with (hgt | ⟨c, hcm, hcf⟩) | ⟨t, ht, hss⟩
        · omega
        · exact hcof c (k - 1) (hcfs c hcm) (hist ++ [(z, a, b)]) (z :: kept) hndc hcf htail
        · rw [sameSet_sound hss] at htail
          exact htargets t ht htail
      simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hkept
      rcases hkept with hkr | rfl | rfl | rfl
      · subst kept
        have h1 := hw.1.1
        rw [hcov] at h1; simp only [Bool.not_true, Bool.false_or] at h1
        exact close h1
      · have h1 := hw.1.2
        have hex : k + 1 - ws.length ≠ 0 := by simp only [List.length_cons] at hcard; omega
        simp only [beq_eq_false_iff_ne.mpr hex, Bool.false_or, Bool.and_eq_true] at h1
        have h2 := h1.1
        rw [hcov] at h2; simp only [Bool.not_true, Bool.false_or] at h2
        exact close h2
      · have h1 := hw.1.2
        have hex : k + 1 - ws.length ≠ 0 := by simp only [List.length_cons] at hcard; omega
        simp only [beq_eq_false_iff_ne.mpr hex, Bool.false_or, Bool.and_eq_true] at h1
        have h2 := h1.2
        rw [hcov] at h2; simp only [Bool.not_true, Bool.false_or] at h2
        exact close h2
      · have h1 := hw.2
        have hex : ¬ (k + 1 - ws.length < 2) := by simp only [List.length_cons] at hcard; omega
        simp only [decide_eq_false hex, Bool.false_or] at h1
        rw [hcov] at h1; simp only [Bool.not_true, Bool.false_or] at h1
        exact close h1
    rcases hm with direct | swap
    · exact check_pair direct hp hs_eq hz
    · exact check_pair swap (hp.trans (.swap _ _ _)) (by rw [hs_eq, Finset.insert_comm]) (ops_swap 64 a b ▸ hz)

theorem level_sound_W6 {goal6 : BitVec 64} {gsize ncf k : ℕ}
    {g6_idx g6_pow : Array (List ℕ)} {g6_inv cfLBs cfB0s : Array ℕ}
    {cfMasks : Array (BitVec 64)} {cfStocks : Array (List (BitVec 64))}
    {cur prev : Array W6Node}
    (hk : 0 < k)
    (hvalid : (List.range gsize).all (symValid 64 gsize g6_idx g6_pow g6_inv goal6) = true)
    (hcof : ∀ c fuel, c < ncf → ∀ hist nxt, nxt.Nodup →
      checkCofClose64 (cfLBs[c]?.getD 0) fuel (cfMasks[c]?.getD 0) (cfB0s[c]?.getD 0) (cfStocks[c]?.getD []) hist nxt = true →
      ¬ live (basicOps 64) goal6 fuel nxt.toFinset)
    (hprev : ∀ j < prev.size, ¬ live (basicOps 64) goal6 (k - 1) (prev[j]?.getD ([], [], [], [])).1.toFinset)
    (hblk : ∀ i < cur.size, checkNodeW6 goal6 gsize g6_pow ncf cfLBs cfMasks cfB0s cfStocks k cur prev i = true) :
    ∀ i < cur.size, ¬ live (basicOps 64) goal6 k (cur[i]?.getD ([], [], [], [])).1.toFinset :=
  fun i hi => node_sound_W6 hk hi hvalid hcof hprev (hblk i hi)

def w128 (hi lo : ℕ) : BitVec 128 := BitVec.ofNat 128 (hi * 2 ^ 64 + lo)

def x0w : BitVec 128 := w128 0xaaaaaaaaaaaaaaaa 0xaaaaaaaaaaaaaaaa
def x1w : BitVec 128 := w128 0xcccccccccccccccc 0xcccccccccccccccc
def x2w : BitVec 128 := w128 0xf0f0f0f0f0f0f0f0 0xf0f0f0f0f0f0f0f0
def x3w : BitVec 128 := w128 0xff00ff00ff00ff00 0xff00ff00ff00ff00
def x4w : BitVec 128 := w128 0xffff0000ffff0000 0xffff0000ffff0000
def x5w : BitVec 128 := w128 0xffffffff00000000 0xffffffff00000000
def x6w : BitVec 128 := w128 0xffffffffffffffff 0x0
def xcw : BitVec 128 := x6w

def rows7 : List (BitVec 128) := [x0w, x1w, x2w, x3w, x4w, x5w, x6w]

def goal7 : BitVec 128 := w128 0xfefceeecfaf8eaa8 0xfefceeccfaf8ea00

def idxOf (c : Bool) : List ℕ := (List.range 128).filter (fun i => Nat.testBit i 6 == c)

set_option maxHeartbeats 0 in
theorem idxOf_len (c : Bool) : (idxOf c).length = 64 := by
  cases c <;> decide +kernel

set_option maxHeartbeats 0 in
theorem idxOf_lt (c : Bool) : ∀ i ∈ idxOf c, i < 128 := by
  cases c <;> decide +kernel

def Indep (w : BitVec 128) : Prop := projB 64 (idxOf false) w = projB 64 (idxOf true) w

theorem indep_ops {a b z : BitVec 128} (ha : Indep a) (hb : Indep b) (hz : z ∈ ops 128 a b) :
    Indep z := by
  unfold Indep at *
  have nf := projB_not 64 (idxOf false) (idxOf_len false) (idxOf_lt false)
  have nt := projB_not 64 (idxOf true) (idxOf_len true) (idxOf_lt true)
  simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [projB_and, projB_and, ha, hb]
  · rw [projB_or, projB_or, ha, hb]
  · rw [projB_and, projB_and, nf, nt, ha, hb]
  · rw [projB_and, projB_and, nf, nt, ha, hb]

set_option maxHeartbeats 0 in
theorem x6_lo : projB 64 (idxOf false) xcw = 0 := by decide +kernel
set_option maxHeartbeats 0 in
theorem x6_hi : projB 64 (idxOf true) xcw = BitVec.allOnes 64 := by decide +kernel

set_option maxHeartbeats 0 in
theorem nrm_allOnes64 : nrm 64 (BitVec.allOnes 64) = 0 := by decide +kernel

theorem zero_choice (y z : BitVec 128) (hz : z ∈ ops 128 xcw y ∨ z ∈ ops 128 y xcw) :
    projS 64 (idxOf false) z = 0 ∨ projS 64 (idxOf true) z = 0 := by
  have nf := projB_not 64 (idxOf false) (idxOf_len false) (idxOf_lt false)
  have nt := projB_not 64 (idxOf true) (idxOf_len true) (idxOf_lt true)
  have z1 : ∀ u : BitVec 64, BitVec.allOnes 64 ||| u = BitVec.allOnes 64 := fun _ => BitVec.allOnes_or
  have z2 : ∀ u : BitVec 64, u ||| BitVec.allOnes 64 = BitVec.allOnes 64 := fun _ => BitVec.or_allOnes
  have z3 : ∀ u : BitVec 64, u &&& ~~~BitVec.allOnes 64 = 0 := fun u => by
    rw [BitVec.not_allOnes]; exact BitVec.and_zero
  have za : ∀ u : BitVec 64, (0 : BitVec 64) &&& u = 0 := fun _ => BitVec.zero_and
  have az : ∀ u : BitVec 64, u &&& (0 : BitVec 64) = 0 := fun _ => BitVec.and_zero
  unfold projS
  simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · left; rw [projB_and, x6_lo, za, nrm_zero]
  · right; rw [projB_or, x6_hi, z1, nrm_allOnes64]
  · left; rw [projB_and, x6_lo, za, nrm_zero]
  · right; rw [projB_and, nt, x6_hi, z3, nrm_zero]
  · left; rw [projB_and, x6_lo, az, nrm_zero]
  · right; rw [projB_or, x6_hi, z2, nrm_allOnes64]
  · right; rw [projB_and, nt, x6_hi, z3, nrm_zero]
  · left; rw [projB_and, x6_lo, za, nrm_zero]

theorem proj_step {m n : ℕ} (hn : 0 < n) (idxs : List ℕ) (hlen : idxs.length = n)
    (hlt : ∀ idx ∈ idxs, idx < m) {g : BitVec n} {j : ℕ} {S rest : Finset (BitVec m)}
    {a b z : BitVec m} (ha : a ∈ S) (hb : b ∈ S) (hz : z ∈ ops m a b) (hsub : rest ⊆ S)
    (h : build (basicOps n) g j (nonZeroImg (projS n idxs) (insert z rest))) :
    build (basicOps n) g (j + 1) (nonZeroImg (projS n idxs) S) := by
  let f : BitVec m → BitVec n := projS n idxs
  change build (basicOps n) g j (nonZeroImg f (insert z rest)) at h
  change build (basicOps n) g (j + 1) (nonZeroImg f S)
  have hfz : f z ∈ ops n (f a) (f b) := projS_ops n hn idxs hlen hlt a b z hz
  have mem {v : BitVec m} (hv : v ∈ S) (h0 : f v ≠ 0) : f v ∈ nonZeroImg f S :=
    Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem f hv⟩
  have hrest : ∀ u ∈ nonZeroImg f (insert z rest), u = f z ∨ u ∈ nonZeroImg f S := by
    intro u hu
    simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hu
    obtain ⟨hne, v, rfl | hv, rfl⟩ := hu
    · exact Or.inl rfl
    · exact Or.inr (mem (hsub hv) hne)
  by_cases hold : f z = 0 ∨ f z ∈ nonZeroImg f S
  · apply build_mono_k (Nat.le_succ j)
    apply build_mono_av _ h
    intro u hu
    rcases hrest u hu with rfl | hu'
    · rcases hold with h0 | hin
      · exact absurd h0 (Finset.mem_erase.mp hu).1
      · exact hin
    · exact hu'
  · push_neg at hold
    obtain ⟨hz0, hzS⟩ := hold
    have ha0 : f a ≠ 0 := by
      intro h0
      rcases ops_zero_left n (f b) (f z) (h0 ▸ hfz) with e | e
      · exact hz0 e
      · exact hzS (e ▸ mem hb (e ▸ hz0))
    have hb0 : f b ≠ 0 := by
      intro h0
      rcases ops_zero_right n (f a) (f z) (h0 ▸ hfz) with e | e
      · exact hz0 e
      · exact hzS (e ▸ mem ha (e ▸ hz0))
    have hab : f a ≠ f b := by
      intro e
      rcases ops_self n (f a) (f z) (by rw [e] at hfz ⊢; exact hfz) with e' | e'
      · exact hz0 e'
      · exact hzS (e' ▸ mem ha ha0)
    refine Or.inr ⟨f a, mem ha ha0, f b, mem hb hb0, hab, f z, ?_, ?_⟩
    · simp only [basicOps, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
      exact ⟨hfz, hz0, projS_ne_allOnes n hn idxs z⟩
    · apply build_mono_av _ h
      intro u hu
      rcases hrest u hu with rfl | hu'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hu'

set_option maxHeartbeats 0 in
theorem goal7_ne_x6 : goal7 ≠ xcw := by decide +kernel
set_option maxHeartbeats 0 in
theorem goal7_cut_ne (c : Bool) : projS 64 (idxOf c) goal7 ≠ 0 := by cases c <;> decide +kernel

theorem ge_main : ∀ (k : ℕ) (S : Finset (BitVec 128)), xcw ∈ S → (∀ w ∈ S, w ≠ xcw → Indep w) →
    live (basicOps 128) goal7 k S →
    ∃ c : Bool, ∃ j, j + 2 ≤ k ∧
      build (basicOps 64) (projS 64 (idxOf c) goal7) j (nonZeroImg (projS 64 (idxOf c)) S) := by
  intro k
  induction k with
  | zero =>
    intro S hx _ hl
    change S = {goal7} at hl
    subst hl
    exact absurd (Finset.mem_singleton.mp hx).symm goal7_ne_x6
  | succ k ih =>
    intro S hx hind hl
    rcases hl with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs_eq, tail⟩
    · obtain ⟨c, j, hj, hbd⟩ := ih S hx hind skip
      exact ⟨c, j, by omega, hbd⟩
    · have hzops : z ∈ ops 128 a b := (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
      have hrestS : rest ⊆ S := by
        intro u hu; rw [hs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
      by_cases hxab : a = xcw ∨ b = xcw
      · have hz2 : z ∈ ops 128 xcw b ∨ z ∈ ops 128 a xcw := by
          rcases hxab with rfl | rfl
          · exact Or.inl hzops
          · exact Or.inr hzops
        obtain ⟨c, hc⟩ : ∃ c : Bool, projS 64 (idxOf c) z = 0 := by
          rcases hxab with rfl | rfl
          · rcases zero_choice b z (Or.inl hzops) with h0 | h0
            · exact ⟨false, h0⟩
            · exact ⟨true, h0⟩
          · rcases zero_choice a z (Or.inr hzops) with h0 | h0
            · exact ⟨false, h0⟩
            · exact ⟨true, h0⟩
        have hops128 : ∀ a b z : BitVec 128, z ∈ basicOps 128 a b → z ∈ ops 128 a b :=
          fun a b z hz => (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
        have hres := live_restrict (by decide : 0 < 64) (idxOf c) (idxOf_len c) (idxOf_lt c)
          hops128 rfl (goal7_cut_ne c) tail
        have hzc : 1 ≤ zCount (projS 64 (idxOf c)) (insert z rest) :=
          Finset.one_le_card.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hc⟩⟩
        have hk : k ≠ 0 := by
          rintro rfl
          change insert z rest = {goal7} at tail
          have hzg : z = goal7 := Finset.mem_singleton.mp (tail ▸ Finset.mem_insert_self z rest)
          exact goal7_cut_ne c (hzg ▸ hc)
        refine ⟨c, k - zCount (projS 64 (idxOf c)) (insert z rest), by omega, ?_⟩
        apply build_mono_av _ hres
        intro u hu
        simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hu ⊢
        obtain ⟨hne, v, rfl | hv, rfl⟩ := hu
        · exact absurd hc hne
        · exact ⟨hne, v, hrestS hv, rfl⟩
      · push_neg at hxab
        have hxr : xcw ∈ rest := by
          have hxS := hx
          rw [hs_eq] at hxS
          rcases Finset.mem_insert.mp hxS with e | hxS
          · exact absurd e.symm hxab.1
          rcases Finset.mem_insert.mp hxS with e | hxS
          · exact absurd e.symm hxab.2
          exact hxS
        have hiz : Indep z := indep_ops (hind a ha hxab.1) (hind b hb hxab.2) hzops
        have hind' : ∀ w ∈ insert z rest, w ≠ xcw → Indep w := by
          intro w hw hne
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hiz
          · exact hind w (hrestS hw) hne
        obtain ⟨c, j, hj, hbd⟩ := ih (insert z rest) (Finset.mem_insert_of_mem hxr) hind' tail
        exact ⟨c, j + 1, by omega, proj_step (by decide) (idxOf c) (idxOf_len c) (idxOf_lt c)
          ha hb hzops hrestS hbd⟩

def g0goal : BitVec 64 := 0xfefceeccfaf8ea00
def g0_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],
[0,4,2,6,1,5,3,7,16,20,18,22,17,21,19,23,8,12,10,14,9,13,11,15,24,28,26,30,25,29,27,31,32,36,34,38,33,37,35,39,48,52,50,54,49,53,51,55,40,44,42,46,41,45,43,47,56,60,58,62,57,61,59,63],
[0,8,2,10,16,24,18,26,1,9,3,11,17,25,19,27,4,12,6,14,20,28,22,30,5,13,7,15,21,29,23,31,32,40,34,42,48,56,50,58,33,41,35,43,49,57,51,59,36,44,38,46,52,60,54,62,37,45,39,47,53,61,55,63],
[0,16,2,18,8,24,10,26,4,20,6,22,12,28,14,30,1,17,3,19,9,25,11,27,5,21,7,23,13,29,15,31,32,48,34,50,40,56,42,58,36,52,38,54,44,60,46,62,33,49,35,51,41,57,43,59,37,53,39,55,45,61,47,63]]
def g0_pow : Array (List ℕ) := g0_idx.map (fun l => l.map (fun p => 2 ^ p))
def g0_inv : Array ℕ := Array.mk [0,1,2,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_G_valid : (List.range 4).all (symValid 64 4 g0_idx g0_pow g0_inv g0goal) = true := by decide +kernel
def g0_c0goal : BitVec 32 := 0xeeaacc80
def g0_c0_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,2,1,3,4,6,5,7,16,18,17,19,20,22,21,23,8,10,9,11,12,14,13,15,24,26,25,27,28,30,29,31]]
def g0_c0_pow : Array (List ℕ) := g0_c0_idx.map (fun l => l.map (fun p => 2 ^ p))
def g0_c0_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c0_G_valid : (List.range 2).all (symValid 32 2 g0_c0_idx g0_c0_pow g0_c0_inv g0_c0goal) = true := by decide +kernel
def g0_c0_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c0_chk_4_0 : checkBlockP 32 jumps5 g0_c0goal 2 g0_c0_pow 4 g0_c0_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c0_chk_4 : ∀ i < g0_c0_L4.size, checkNodeP 32 jumps5 g0_c0goal 2 g0_c0_pow 4 g0_c0_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g0_c0_L4.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g0_c0_chk_4_0 i (by omega) (by omega)
theorem g0_c0_L4_sound : ∀ i < g0_c0_L4.size, ¬ live (basicOps 32) g0_c0goal 4 (g0_c0_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_c0_G_valid (fun j hj => by simp at hj) g0_c0_chk_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c0_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g0_c0goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g0_c0_top_match : sameSet (rows5.map (actB 32 (g0_c0_pow[0]?.getD []))) (g0_c0_L4[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g0_c0_no_build : ¬ build (basicOps 32) g0_c0goal 4 rows5.toFinset :=
  no_build_of_top g0_c0_G_valid (by decide) g0_c0_sublists g0_c0_top_match (g0_c0_L4_sound 0 (by decide))
def g0_m0 : BitVec 64 := 0x5555555555555555
def g0_st0 : List (BitVec 64) := [0x4444444444444444,0x5050505050505050,0x5500550055005500,0x5555000055550000,0x5555555500000000]
def g0_ix0 : List ℕ := [0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_cspec_0 : g0_ix0.length = 32 ∧ (∀ idx ∈ g0_ix0, idx < 64) ∧ (∀ idx ∈ g0_ix0, g0_m0.getLsbD idx = true) ∧ projS 32 g0_ix0 g0goal = g0_c0goal ∧ g0_st0.all (fun w => rows5.contains (projS 32 g0_ix0 w)) = true := by decide +kernel
def g0_c1goal : BitVec 32 := 0xfefafef0
def g0_c1_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,8,16,24,4,12,20,28,1,9,17,25,5,13,21,29,2,10,18,26,6,14,22,30,3,11,19,27,7,15,23,31]]
def g0_c1_pow : Array (List ℕ) := g0_c1_idx.map (fun l => l.map (fun p => 2 ^ p))
def g0_c1_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c1_G_valid : (List.range 2).all (symValid 32 2 g0_c1_idx g0_c1_pow g0_c1_inv g0_c1goal) = true := by decide +kernel
def g0_c1_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c1_chk_4_0 : checkBlockP 32 jumps5 g0_c1goal 2 g0_c1_pow 4 g0_c1_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c1_chk_4 : ∀ i < g0_c1_L4.size, checkNodeP 32 jumps5 g0_c1goal 2 g0_c1_pow 4 g0_c1_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g0_c1_L4.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g0_c1_chk_4_0 i (by omega) (by omega)
theorem g0_c1_L4_sound : ∀ i < g0_c1_L4.size, ¬ live (basicOps 32) g0_c1goal 4 (g0_c1_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_c1_G_valid (fun j hj => by simp at hj) g0_c1_chk_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c1_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g0_c1goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g0_c1_top_match : sameSet (rows5.map (actB 32 (g0_c1_pow[0]?.getD []))) (g0_c1_L4[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g0_c1_no_build : ¬ build (basicOps 32) g0_c1goal 4 rows5.toFinset :=
  no_build_of_top g0_c1_G_valid (by decide) g0_c1_sublists g0_c1_top_match (g0_c1_L4_sound 0 (by decide))
def g0_m1 : BitVec 64 := 0xaaaaaaaaaaaaaaaa
def g0_st1 : List (BitVec 64) := [0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaaaa00000000]
def g0_ix1 : List ℕ := [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_cspec_1 : g0_ix1.length = 32 ∧ (∀ idx ∈ g0_ix1, idx < 64) ∧ (∀ idx ∈ g0_ix1, g0_m1.getLsbD idx = true) ∧ projS 32 g0_ix1 g0goal = g0_c1goal ∧ g0_st1.all (fun w => rows5.contains (projS 32 g0_ix1 w)) = true := by decide +kernel
def g0_c2goal : BitVec 32 := 0xececa8a0
def g0_c2_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,2,1,3,16,18,17,19,8,10,9,11,24,26,25,27,4,6,5,7,20,22,21,23,12,14,13,15,28,30,29,31]]
def g0_c2_pow : Array (List ℕ) := g0_c2_idx.map (fun l => l.map (fun p => 2 ^ p))
def g0_c2_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c2_G_valid : (List.range 2).all (symValid 32 2 g0_c2_idx g0_c2_pow g0_c2_inv g0_c2goal) = true := by decide +kernel
def g0_c2_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c2_chk_4_0 : checkBlockP 32 jumps5 g0_c2goal 2 g0_c2_pow 4 g0_c2_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c2_chk_4 : ∀ i < g0_c2_L4.size, checkNodeP 32 jumps5 g0_c2goal 2 g0_c2_pow 4 g0_c2_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g0_c2_L4.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g0_c2_chk_4_0 i (by omega) (by omega)
theorem g0_c2_L4_sound : ∀ i < g0_c2_L4.size, ¬ live (basicOps 32) g0_c2goal 4 (g0_c2_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_c2_G_valid (fun j hj => by simp at hj) g0_c2_chk_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c2_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g0_c2goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g0_c2_top_match : sameSet (rows5.map (actB 32 (g0_c2_pow[0]?.getD []))) (g0_c2_L4[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g0_c2_no_build : ¬ build (basicOps 32) g0_c2goal 4 rows5.toFinset :=
  no_build_of_top g0_c2_G_valid (by decide) g0_c2_sublists g0_c2_top_match (g0_c2_L4_sound 0 (by decide))
def g0_m2 : BitVec 64 := 0xf0f0f0f0f0f0f0f
def g0_st2 : List (BitVec 64) := [0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0xf000f000f000f00,0xf0f00000f0f0000,0xf0f0f0f00000000]
def g0_ix2 : List ℕ := [0,1,2,3,8,9,10,11,16,17,18,19,24,25,26,27,32,33,34,35,40,41,42,43,48,49,50,51,56,57,58,59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_cspec_2 : g0_ix2.length = 32 ∧ (∀ idx ∈ g0_ix2, idx < 64) ∧ (∀ idx ∈ g0_ix2, g0_m2.getLsbD idx = true) ∧ projS 32 g0_ix2 g0goal = g0_c2goal ∧ g0_st2.all (fun w => rows5.contains (projS 32 g0_ix2 w)) = true := by decide +kernel
def g0_c3goal : BitVec 32 := 0xffecffe0
def g0_c3_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,16,4,20,2,18,6,22,8,24,12,28,10,26,14,30,1,17,5,21,3,19,7,23,9,25,13,29,11,27,15,31]]
def g0_c3_pow : Array (List ℕ) := g0_c3_idx.map (fun l => l.map (fun p => 2 ^ p))
def g0_c3_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c3_G_valid : (List.range 2).all (symValid 32 2 g0_c3_idx g0_c3_pow g0_c3_inv g0_c3goal) = true := by decide +kernel
def g0_c3_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c3_chk_4_0 : checkBlockP 32 jumps5 g0_c3goal 2 g0_c3_pow 4 g0_c3_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c3_chk_4 : ∀ i < g0_c3_L4.size, checkNodeP 32 jumps5 g0_c3goal 2 g0_c3_pow 4 g0_c3_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g0_c3_L4.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g0_c3_chk_4_0 i (by omega) (by omega)
theorem g0_c3_L4_sound : ∀ i < g0_c3_L4.size, ¬ live (basicOps 32) g0_c3goal 4 (g0_c3_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_c3_G_valid (fun j hj => by simp at hj) g0_c3_chk_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c3_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g0_c3goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g0_c3_top_match : sameSet (rows5.map (actB 32 (g0_c3_pow[0]?.getD []))) (g0_c3_L4[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g0_c3_no_build : ¬ build (basicOps 32) g0_c3goal 4 rows5.toFinset :=
  no_build_of_top g0_c3_G_valid (by decide) g0_c3_sublists g0_c3_top_match (g0_c3_L4_sound 0 (by decide))
def g0_m3 : BitVec 64 := 0xf0f0f0f0f0f0f0f0
def g0_st3 : List (BitVec 64) := [0xa0a0a0a0a0a0a0a0,0xc0c0c0c0c0c0c0c0,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0f0f000000000]
def g0_ix3 : List ℕ := [4,5,6,7,12,13,14,15,20,21,22,23,28,29,30,31,36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_cspec_3 : g0_ix3.length = 32 ∧ (∀ idx ∈ g0_ix3, idx < 64) ∧ (∀ idx ∈ g0_ix3, g0_m3.getLsbD idx = true) ∧ projS 32 g0_ix3 g0goal = g0_c3goal ∧ g0_st3.all (fun w => rows5.contains (projS 32 g0_ix3 w)) = true := by decide +kernel
def g0_c4goal : BitVec 32 := 0xfcccf800
def g0_c4_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,1,8,9,16,17,24,25,2,3,10,11,18,19,26,27,4,5,12,13,20,21,28,29,6,7,14,15,22,23,30,31]]
def g0_c4_pow : Array (List ℕ) := g0_c4_idx.map (fun l => l.map (fun p => 2 ^ p))
def g0_c4_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c4_G_valid : (List.range 2).all (symValid 32 2 g0_c4_idx g0_c4_pow g0_c4_inv g0_c4goal) = true := by decide +kernel
def g0_c4_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c4_chk_4_0 : checkBlockP 32 jumps5 g0_c4goal 2 g0_c4_pow 4 g0_c4_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c4_chk_4 : ∀ i < g0_c4_L4.size, checkNodeP 32 jumps5 g0_c4goal 2 g0_c4_pow 4 g0_c4_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g0_c4_L4.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g0_c4_chk_4_0 i (by omega) (by omega)
theorem g0_c4_L4_sound : ∀ i < g0_c4_L4.size, ¬ live (basicOps 32) g0_c4goal 4 (g0_c4_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_c4_G_valid (fun j hj => by simp at hj) g0_c4_chk_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c4_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g0_c4goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g0_c4_top_match : sameSet (rows5.map (actB 32 (g0_c4_pow[0]?.getD []))) (g0_c4_L4[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g0_c4_no_build : ¬ build (basicOps 32) g0_c4goal 4 rows5.toFinset :=
  no_build_of_top g0_c4_G_valid (by decide) g0_c4_sublists g0_c4_top_match (g0_c4_L4_sound 0 (by decide))
def g0_m4 : BitVec 64 := 0xff00ff00ff00ff
def g0_st4 : List (BitVec 64) := [0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xf000f000f000f0,0xff000000ff0000,0xff00ff00000000]
def g0_ix4 : List ℕ := [0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,48,49,50,51,52,53,54,55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_cspec_4 : g0_ix4.length = 32 ∧ (∀ idx ∈ g0_ix4, idx < 64) ∧ (∀ idx ∈ g0_ix4, g0_m4.getLsbD idx = true) ∧ projS 32 g0_ix4 g0goal = g0_c4goal ∧ g0_st4.all (fun w => rows5.contains (projS 32 g0_ix4 w)) = true := by decide +kernel
def g0_c5goal : BitVec 32 := 0xfeeefaea
def g0_c5_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,1,4,5,2,3,6,7,16,17,20,21,18,19,22,23,8,9,12,13,10,11,14,15,24,25,28,29,26,27,30,31]]
def g0_c5_pow : Array (List ℕ) := g0_c5_idx.map (fun l => l.map (fun p => 2 ^ p))
def g0_c5_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c5_G_valid : (List.range 2).all (symValid 32 2 g0_c5_idx g0_c5_pow g0_c5_inv g0_c5goal) = true := by decide +kernel
def g0_c5_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c5_chk_4_0 : checkBlockP 32 jumps5 g0_c5goal 2 g0_c5_pow 4 g0_c5_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c5_chk_4 : ∀ i < g0_c5_L4.size, checkNodeP 32 jumps5 g0_c5goal 2 g0_c5_pow 4 g0_c5_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g0_c5_L4.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g0_c5_chk_4_0 i (by omega) (by omega)
theorem g0_c5_L4_sound : ∀ i < g0_c5_L4.size, ¬ live (basicOps 32) g0_c5goal 4 (g0_c5_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_c5_G_valid (fun j hj => by simp at hj) g0_c5_chk_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c5_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g0_c5goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g0_c5_top_match : sameSet (rows5.map (actB 32 (g0_c5_pow[0]?.getD []))) (g0_c5_L4[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g0_c5_no_build : ¬ build (basicOps 32) g0_c5goal 4 rows5.toFinset :=
  no_build_of_top g0_c5_G_valid (by decide) g0_c5_sublists g0_c5_top_match (g0_c5_L4_sound 0 (by decide))
def g0_m5 : BitVec 64 := 0xff00ff00ff00ff00
def g0_st5 : List (BitVec 64) := [0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xf000f000f000f000,0xff000000ff000000,0xff00ff0000000000]
def g0_ix5 : List ℕ := [8,9,10,11,12,13,14,15,24,25,26,27,28,29,30,31,40,41,42,43,44,45,46,47,56,57,58,59,60,61,62,63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_cspec_5 : g0_ix5.length = 32 ∧ (∀ idx ∈ g0_ix5, idx < 64) ∧ (∀ idx ∈ g0_ix5, g0_m5.getLsbD idx = true) ∧ projS 32 g0_ix5 g0goal = g0_c5goal ∧ g0_st5.all (fun w => rows5.contains (projS 32 g0_ix5 w)) = true := by decide +kernel
def g0_c6goal : BitVec 32 := 0xeeccea00
def g0_c6_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,16,8,24,4,20,12,28,2,18,10,26,6,22,14,30,1,17,9,25,5,21,13,29,3,19,11,27,7,23,15,31]]
def g0_c6_pow : Array (List ℕ) := g0_c6_idx.map (fun l => l.map (fun p => 2 ^ p))
def g0_c6_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c6_G_valid : (List.range 2).all (symValid 32 2 g0_c6_idx g0_c6_pow g0_c6_inv g0_c6goal) = true := by decide +kernel
def g0_c6_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c6_chk_4_0 : checkBlockP 32 jumps5 g0_c6goal 2 g0_c6_pow 4 g0_c6_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c6_chk_4 : ∀ i < g0_c6_L4.size, checkNodeP 32 jumps5 g0_c6goal 2 g0_c6_pow 4 g0_c6_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g0_c6_L4.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g0_c6_chk_4_0 i (by omega) (by omega)
theorem g0_c6_L4_sound : ∀ i < g0_c6_L4.size, ¬ live (basicOps 32) g0_c6goal 4 (g0_c6_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_c6_G_valid (fun j hj => by simp at hj) g0_c6_chk_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c6_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g0_c6goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g0_c6_top_match : sameSet (rows5.map (actB 32 (g0_c6_pow[0]?.getD []))) (g0_c6_L4[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g0_c6_no_build : ¬ build (basicOps 32) g0_c6goal 4 rows5.toFinset :=
  no_build_of_top g0_c6_G_valid (by decide) g0_c6_sublists g0_c6_top_match (g0_c6_L4_sound 0 (by decide))
def g0_m6 : BitVec 64 := 0xffff0000ffff
def g0_st6 : List (BitVec 64) := [0xaaaa0000aaaa,0xcccc0000cccc,0xf0f00000f0f0,0xff000000ff00,0xffff00000000]
def g0_ix6 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_cspec_6 : g0_ix6.length = 32 ∧ (∀ idx ∈ g0_ix6, idx < 64) ∧ (∀ idx ∈ g0_ix6, g0_m6.getLsbD idx = true) ∧ projS 32 g0_ix6 g0goal = g0_c6goal ∧ g0_st6.all (fun w => rows5.contains (projS 32 g0_ix6 w)) = true := by decide +kernel
def g0_c7goal : BitVec 32 := 0xfefcfaf8
def g0_c7_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,2,1,3,4,6,5,7,16,18,17,19,20,22,21,23,8,10,9,11,12,14,13,15,24,26,25,27,28,30,29,31]]
def g0_c7_pow : Array (List ℕ) := g0_c7_idx.map (fun l => l.map (fun p => 2 ^ p))
def g0_c7_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c7_G_valid : (List.range 2).all (symValid 32 2 g0_c7_idx g0_c7_pow g0_c7_inv g0_c7goal) = true := by decide +kernel
def g0_c7_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c7_chk_4_0 : checkBlockP 32 jumps5 g0_c7goal 2 g0_c7_pow 4 g0_c7_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c7_chk_4 : ∀ i < g0_c7_L4.size, checkNodeP 32 jumps5 g0_c7goal 2 g0_c7_pow 4 g0_c7_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g0_c7_L4.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g0_c7_chk_4_0 i (by omega) (by omega)
theorem g0_c7_L4_sound : ∀ i < g0_c7_L4.size, ¬ live (basicOps 32) g0_c7goal 4 (g0_c7_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_c7_G_valid (fun j hj => by simp at hj) g0_c7_chk_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c7_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g0_c7goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g0_c7_top_match : sameSet (rows5.map (actB 32 (g0_c7_pow[0]?.getD []))) (g0_c7_L4[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g0_c7_no_build : ¬ build (basicOps 32) g0_c7goal 4 rows5.toFinset :=
  no_build_of_top g0_c7_G_valid (by decide) g0_c7_sublists g0_c7_top_match (g0_c7_L4_sound 0 (by decide))
def g0_m7 : BitVec 64 := 0xffff0000ffff0000
def g0_st7 : List (BitVec 64) := [0xaaaa0000aaaa0000,0xcccc0000cccc0000,0xf0f00000f0f00000,0xff000000ff000000,0xffff000000000000]
def g0_ix7 : List ℕ := [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_cspec_7 : g0_ix7.length = 32 ∧ (∀ idx ∈ g0_ix7, idx < 64) ∧ (∀ idx ∈ g0_ix7, g0_m7.getLsbD idx = true) ∧ projS 32 g0_ix7 g0goal = g0_c7goal ∧ g0_st7.all (fun w => rows5.contains (projS 32 g0_ix7 w)) = true := by decide +kernel
def g0_c8goal : BitVec 32 := 0xfaf8ea00
def g0_c8_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,4,2,6,1,5,3,7,16,20,18,22,17,21,19,23,8,12,10,14,9,13,11,15,24,28,26,30,25,29,27,31],
[0,8,2,10,16,24,18,26,1,9,3,11,17,25,19,27,4,12,6,14,20,28,22,30,5,13,7,15,21,29,23,31],
[0,16,2,18,8,24,10,26,4,20,6,22,12,28,14,30,1,17,3,19,9,25,11,27,5,21,7,23,13,29,15,31]]
def g0_c8_pow : Array (List ℕ) := g0_c8_idx.map (fun l => l.map (fun p => 2 ^ p))
def g0_c8_inv : Array ℕ := Array.mk [0,1,2,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c8_G_valid : (List.range 4).all (symValid 32 4 g0_c8_idx g0_c8_pow g0_c8_inv g0_c8goal) = true := by decide +kernel
def g0_c8_L2 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaa88aa88,0xf0f0f0f0,0xffffcc00],[])
]
def g0_c8_L3 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xf0f0f0f0,0xffccff00,0xffffcccc],[(1,0)]),
([0x88888888,0xee00ee00,0xf0f0f0f0,0xffff0000],[]),
([0x3333cccc,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xf0f0f0f0,0xffcccccc,0xffffff00],[]),
([0xffff00,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0],[]),
([0xf0ff0f0,0xaaaaaaaa,0xcccccccc,0xff00ff00],[]),
([0xaa00aa00,0xcc88cc88,0xf0f0f0f0,0xffff0000],[]),
([0xff00ff0,0xaaaaaaaa,0xcccccccc,0xffff0000],[])
]
def g0_c8_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffcc00],[(1,0)]),
([0x2a2a2a2a,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaa88aa88,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(2,1)]),
([0xfcfc,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xcccc,0x33330000,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00],[(0,2)]),
([0xaaaaaaaa,0xecececec,0xf0f0f0f0,0xff00ff00,0xffff0000],[(2,3)]),
([0xcccccc,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xa0a0a0a0,0xcccccccc,0xfafafafa,0xff00ff00,0xffff0000],[(2,3),(2,4)]),
([0xaaaaaaaa,0xc8c8c8c8,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0x32323232,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaaaaaa00,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xfafa,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xff00,0xff0000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0],[]),
([0xaaaaaaaa,0xeecceecc,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xc0ccccc,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffaa00],[]),
([0xa0aaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaa00aa00,0xcccccccc,0xf0f0f0f0,0xffaaffaa,0xffff0000],[(1,5),(0,6)]),
([0xaaaaaaaa,0xcc88cc88,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,6)]),
([0x33223322,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xf0f0,0xf0f0000,0xaaaaaaaa,0xcccccccc,0xff00ff00],[(0,5)]),
([0xaaaa0000,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffaaaa],[(1,7)]),
([0xaaaaaaaa,0xcccceeee,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0x8888cccc,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0f00],[]),
([0xaa00ff00,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xffff0000],[]),
([0xaaaa,0x55550000,0xcccccccc,0xf0f0f0f0,0xff00ff00],[(1,7)])
]
def g0_c8_L5 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0x88888888,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(2,0),(1,1)]),
([0xaaaaaaaa,0xcccccccc,0xeeeeeeee,0xf0f0f0f0,0xff00ff00,0xffff0000],[(2,2),(1,3)]),
([0x22222222,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(3,4)]),
([0xcccc,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,4)]),
([0xa0a0a0a0,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,5),(2,6),(0,7)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xfafafafa,0xff00ff00,0xffff0000],[(0,7),(0,8),(0,9),(2,10),(1,11),(3,10),(0,11)]),
([0xff00,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,12)]),
([0xaa00aa00,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,13),(1,14),(2,15),(1,16),(0,15),(3,16),(0,17)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffaaffaa,0xffff0000],[(0,17),(0,18),(0,19)]),
([0xf0f0,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,20)]),
([0xaaaa0000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,21)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xfff0fff0,0xffff0000],[]),
([0xaaaa,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,22),(3,23),(2,24),(3,25),(0,26)])
]
def g0_c8_L6 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,0),(0,1),(0,2),(3,3),(0,4),(0,5),(2,6),(3,6),(0,7),(0,8),(1,9),(3,9),(0,10),(1,11),(0,12),(3,12),(1,0),(1,1),(2,3),(1,2),(2,0),(2,1),(1,3),(2,2),(3,0),(3,1),(0,3),(3,2),(1,10),(0,11),(1,12),(2,12),(1,7),(1,8),(0,9),(2,9),(2,4),(2,5),(0,6),(1,6)])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c8_chk_2_0 : checkBlockP 32 jumps5 g0_c8goal 4 g0_c8_pow 2 g0_c8_L2 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c8_chk_2 : ∀ i < g0_c8_L2.size, checkNodeP 32 jumps5 g0_c8goal 4 g0_c8_pow 2 g0_c8_L2 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g0_c8_L2.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g0_c8_chk_2_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c8_chk_3_0 : checkBlockP 32 jumps5 g0_c8goal 4 g0_c8_pow 3 g0_c8_L3 g0_c8_L2 0 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c8_chk_3 : ∀ i < g0_c8_L3.size, checkNodeP 32 jumps5 g0_c8goal 4 g0_c8_pow 3 g0_c8_L3 g0_c8_L2 i = true := by
  intro i hi
  have hsz : g0_c8_L3.size = 8 := by decide +kernel
  have hi' : i < 8 := hsz ▸ hi
  exact checkBlockP_at g0_c8_chk_3_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c8_chk_4_0 : checkBlockP 32 jumps5 g0_c8goal 4 g0_c8_pow 4 g0_c8_L4 g0_c8_L3 0 27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c8_chk_4 : ∀ i < g0_c8_L4.size, checkNodeP 32 jumps5 g0_c8goal 4 g0_c8_pow 4 g0_c8_L4 g0_c8_L3 i = true := by
  intro i hi
  have hsz : g0_c8_L4.size = 27 := by decide +kernel
  have hi' : i < 27 := hsz ▸ hi
  exact checkBlockP_at g0_c8_chk_4_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c8_chk_5_0 : checkBlockP 32 jumps5 g0_c8goal 4 g0_c8_pow 5 g0_c8_L5 g0_c8_L4 0 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c8_chk_5 : ∀ i < g0_c8_L5.size, checkNodeP 32 jumps5 g0_c8goal 4 g0_c8_pow 5 g0_c8_L5 g0_c8_L4 i = true := by
  intro i hi
  have hsz : g0_c8_L5.size = 13 := by decide +kernel
  have hi' : i < 13 := hsz ▸ hi
  exact checkBlockP_at g0_c8_chk_5_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c8_chk_6_0 : checkBlockP 32 jumps5 g0_c8goal 4 g0_c8_pow 6 g0_c8_L6 g0_c8_L5 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c8_chk_6 : ∀ i < g0_c8_L6.size, checkNodeP 32 jumps5 g0_c8goal 4 g0_c8_pow 6 g0_c8_L6 g0_c8_L5 i = true := by
  intro i hi
  have hsz : g0_c8_L6.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g0_c8_chk_6_0 i (by omega) (by omega)
theorem g0_c8_L2_sound : ∀ i < g0_c8_L2.size, ¬ live (basicOps 32) g0_c8goal 2 (g0_c8_L2[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_c8_G_valid (fun j hj => by simp at hj) g0_c8_chk_2
theorem g0_c8_L3_sound : ∀ i < g0_c8_L3.size, ¬ live (basicOps 32) g0_c8goal 3 (g0_c8_L3[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_c8_G_valid g0_c8_L2_sound g0_c8_chk_3
theorem g0_c8_L4_sound : ∀ i < g0_c8_L4.size, ¬ live (basicOps 32) g0_c8goal 4 (g0_c8_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_c8_G_valid g0_c8_L3_sound g0_c8_chk_4
theorem g0_c8_L5_sound : ∀ i < g0_c8_L5.size, ¬ live (basicOps 32) g0_c8goal 5 (g0_c8_L5[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_c8_G_valid g0_c8_L4_sound g0_c8_chk_5
theorem g0_c8_L6_sound : ∀ i < g0_c8_L6.size, ¬ live (basicOps 32) g0_c8goal 6 (g0_c8_L6[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g0_c8_G_valid g0_c8_L5_sound g0_c8_chk_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_c8_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g0_c8goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g0_c8_top_match : sameSet (rows5.map (actB 32 (g0_c8_pow[0]?.getD []))) (g0_c8_L6[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g0_c8_no_build : ¬ build (basicOps 32) g0_c8goal 6 rows5.toFinset :=
  no_build_of_top g0_c8_G_valid (by decide) g0_c8_sublists g0_c8_top_match (g0_c8_L6_sound 0 (by decide))
def g0_m8 : BitVec 64 := 0xffffffff
def g0_st8 : List (BitVec 64) := [0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000]
def g0_ix8 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_cspec_8 : g0_ix8.length = 32 ∧ (∀ idx ∈ g0_ix8, idx < 64) ∧ (∀ idx ∈ g0_ix8, g0_m8.getLsbD idx = true) ∧ projS 32 g0_ix8 g0goal = g0_c8goal ∧ g0_st8.all (fun w => rows5.contains (projS 32 g0_ix8 w)) = true := by decide +kernel
def g0_cfMasks : Array (BitVec 64) := Array.mk [g0_m0,g0_m1,g0_m2,g0_m3,g0_m4,g0_m5,g0_m6,g0_m7,g0_m8]
def g0_cfB0s : Array ℕ := Array.mk [0,1,0,4,0,8,0,16,0]
def g0_cfStocks : Array (List (BitVec 64)) := Array.mk [g0_st0,g0_st1,g0_st2,g0_st3,g0_st4,g0_st5,g0_st6,g0_st7,g0_st8]
def g0_cfLBs : Array ℕ := Array.mk [5,5,5,5,5,5,5,5,7]
set_option maxRecDepth 100000 in
theorem g0_cof_sound (c fuel : ℕ) (hc : c < 9) (hist : List (BitVec 64 × BitVec 64 × BitVec 64)) (nxt : List (BitVec 64)) (hnd : nxt.Nodup) (hchk : checkCofClose64 (g0_cfLBs[c]?.getD 0) fuel (g0_cfMasks[c]?.getD 0) (g0_cfB0s[c]?.getD 0) (g0_cfStocks[c]?.getD []) hist nxt = true) : ¬ live (basicOps 64) g0goal fuel nxt.toFinset := by
  match c with
  | 0 => exact checkCofClose64_sound_aux g0goal 5 g0_ix0 g0_cspec_0.1 g0_cspec_0.2.1 g0_m0 g0_cspec_0.2.2.1 0 g0_st0 g0_c0goal (by decide) g0_cspec_0.2.2.2.1 g0_cspec_0.2.2.2.2 g0_c0_no_build fuel hist nxt hnd hchk
  | 1 => exact checkCofClose64_sound_aux g0goal 5 g0_ix1 g0_cspec_1.1 g0_cspec_1.2.1 g0_m1 g0_cspec_1.2.2.1 1 g0_st1 g0_c1goal (by decide) g0_cspec_1.2.2.2.1 g0_cspec_1.2.2.2.2 g0_c1_no_build fuel hist nxt hnd hchk
  | 2 => exact checkCofClose64_sound_aux g0goal 5 g0_ix2 g0_cspec_2.1 g0_cspec_2.2.1 g0_m2 g0_cspec_2.2.2.1 0 g0_st2 g0_c2goal (by decide) g0_cspec_2.2.2.2.1 g0_cspec_2.2.2.2.2 g0_c2_no_build fuel hist nxt hnd hchk
  | 3 => exact checkCofClose64_sound_aux g0goal 5 g0_ix3 g0_cspec_3.1 g0_cspec_3.2.1 g0_m3 g0_cspec_3.2.2.1 4 g0_st3 g0_c3goal (by decide) g0_cspec_3.2.2.2.1 g0_cspec_3.2.2.2.2 g0_c3_no_build fuel hist nxt hnd hchk
  | 4 => exact checkCofClose64_sound_aux g0goal 5 g0_ix4 g0_cspec_4.1 g0_cspec_4.2.1 g0_m4 g0_cspec_4.2.2.1 0 g0_st4 g0_c4goal (by decide) g0_cspec_4.2.2.2.1 g0_cspec_4.2.2.2.2 g0_c4_no_build fuel hist nxt hnd hchk
  | 5 => exact checkCofClose64_sound_aux g0goal 5 g0_ix5 g0_cspec_5.1 g0_cspec_5.2.1 g0_m5 g0_cspec_5.2.2.1 8 g0_st5 g0_c5goal (by decide) g0_cspec_5.2.2.2.1 g0_cspec_5.2.2.2.2 g0_c5_no_build fuel hist nxt hnd hchk
  | 6 => exact checkCofClose64_sound_aux g0goal 5 g0_ix6 g0_cspec_6.1 g0_cspec_6.2.1 g0_m6 g0_cspec_6.2.2.1 0 g0_st6 g0_c6goal (by decide) g0_cspec_6.2.2.2.1 g0_cspec_6.2.2.2.2 g0_c6_no_build fuel hist nxt hnd hchk
  | 7 => exact checkCofClose64_sound_aux g0goal 5 g0_ix7 g0_cspec_7.1 g0_cspec_7.2.1 g0_m7 g0_cspec_7.2.2.1 16 g0_st7 g0_c7goal (by decide) g0_cspec_7.2.2.2.1 g0_cspec_7.2.2.2.2 g0_c7_no_build fuel hist nxt hnd hchk
  | 8 => exact checkCofClose64_sound_aux g0goal 7 g0_ix8 g0_cspec_8.1 g0_cspec_8.2.1 g0_m8 g0_cspec_8.2.2.1 0 g0_st8 g0_c8goal (by decide) g0_cspec_8.2.2.2.1 g0_cspec_8.2.2.2.2 g0_c8_no_build fuel hist nxt hnd hchk
  | c + 9 => omega
def g0_v0 : BitVec 64 := 0xf0f00000f0f0
def g0_v1 : BitVec 64 := 0xaaaaaaaaaaaaaaaa
def g0_v2 : BitVec 64 := 0xcccccccccccccccc
def g0_v3 : BitVec 64 := 0xf0f0f0f0f0f0f0f0
def g0_v4 : BitVec 64 := 0xffccff00ffccff00
def g0_v5 : BitVec 64 := 0xffffffff00000000
def g0_v6 : BitVec 64 := 0xcccc0000cccc0000
def g0_v7 : BitVec 64 := 0xffff0000ffff0000
def g0_v8 : BitVec 64 := 0xff00ff00ff00ff00
def g0_v9 : BitVec 64 := 0xffffccccffffcccc
def g0_v10 : BitVec 64 := 0xcccccccc
def g0_v11 : BitVec 64 := 0xffffcc00ffffcc00
def g0_v12 : BitVec 64 := 0xcc00cc00cc00cc00
def g0_v13 : BitVec 64 := 0x2a2a2a2a2a2a2a2a
def g0_v14 : BitVec 64 := 0xc0c0c0c0c0c0c0c0
def g0_v15 : BitVec 64 := 0x3333cccc3333cccc
def g0_v16 : BitVec 64 := 0x8888888888888888
def g0_v17 : BitVec 64 := 0xee00ee00ee00ee00
def g0_v18 : BitVec 64 := 0xeeeeeeeeeeeeeeee
def g0_v19 : BitVec 64 := 0xff000000ff00
def g0_v20 : BitVec 64 := 0xaa88aa88aa88aa88
def g0_v21 : BitVec 64 := 0xffccffccffccffcc
def g0_v22 : BitVec 64 := 0xeeeeeeee22222222
def g0_v23 : BitVec 64 := 0xfcfc0000fcfc
def g0_v24 : BitVec 64 := 0xfcfcfcfcfcfcfcfc
def g0_v25 : BitVec 64 := 0x3333000033330000
def g0_v26 : BitVec 64 := 0xcccc0000cccc
def g0_v27 : BitVec 64 := 0x22222222eeeeeeee
def g0_v28 : BitVec 64 := 0x2222222222222222
def g0_v29 : BitVec 64 := 0xc0c0c0c0c0c0c0c
def g0_v30 : BitVec 64 := 0xf0f00000f0f00000
def g0_v31 : BitVec 64 := 0xfcfcccccfcfccccc
def g0_v32 : BitVec 64 := 0xffccccccffcccccc
def g0_v33 : BitVec 64 := 0xffffff00ffffff00
def g0_v34 : BitVec 64 := 0xff000000ff000000
def g0_v35 : BitVec 64 := 0xecececec
def g0_v36 : BitVec 64 := 0xa0a0a0a0a0a0a0a0
def g0_v37 : BitVec 64 := 0xecececececececec
def g0_v38 : BitVec 64 := 0xffff0000ffff00
def g0_v39 : BitVec 64 := 0xfafafafafafafafa
def g0_v40 : BitVec 64 := 0xeecceecceecceecc
def g0_v41 : BitVec 64 := 0xaa00aa00aa00aa00
def g0_v42 : BitVec 64 := 0xfaf0faf0faf0faf0
def g0_v43 : BitVec 64 := 0xaaaa0000aaaa
def g0_v44 : BitVec 64 := 0xf0f0f000f0f0f000
def g0_v45 : BitVec 64 := 0xffffffff32323232
def g0_v46 : BitVec 64 := 0x3232323232323232
def g0_v47 : BitVec 64 := 0xaaaaaa00aaaaaa00
def g0_v48 : BitVec 64 := 0xfafa0000fafa
def g0_v49 : BitVec 64 := 0xccccffcc
def g0_v50 : BitVec 64 := 0xccccffccccccffcc
def g0_v51 : BitVec 64 := 0xeecceecc
def g0_v52 : BitVec 64 := 0xc0ccccc
def g0_v53 : BitVec 64 := 0xc0ccccc0c0ccccc
def g0_v54 : BitVec 64 := 0xffffaa00ffffaa00
def g0_v55 : BitVec 64 := 0xa0aaaaa0a0aaaaa
def g0_v56 : BitVec 64 := 0xcccccccc88008800
def g0_v57 : BitVec 64 := 0xffffffffaa00aa00
def g0_v58 : BitVec 64 := 0xf0ff0f00f0ff0f0
def g0_v59 : BitVec 64 := 0xfffff0f0fffff0f0
def g0_v60 : BitVec 64 := 0xcc88cc88cc88cc88
def g0_v61 : BitVec 64 := 0xffaaffaaffaaffaa
def g0_v62 : BitVec 64 := 0xaa00aa00eecceecc
def g0_v63 : BitVec 64 := 0xffffffff33223322
def g0_v64 : BitVec 64 := 0x3322332233223322
def g0_v65 : BitVec 64 := 0xccccfcfc
def g0_v66 : BitVec 64 := 0xccccfcfcccccfcfc
def g0_v67 : BitVec 64 := 0xffffffffaaaa0000
def g0_v68 : BitVec 64 := 0xaaaa0000aaaa0000
def g0_v69 : BitVec 64 := 0xf0f00000f0f0000
def g0_v70 : BitVec 64 := 0xeeeecccc
def g0_v71 : BitVec 64 := 0xeeeecccceeeecccc
def g0_v72 : BitVec 64 := 0xccc0ccc
def g0_v73 : BitVec 64 := 0xf000f000f000f000
def g0_v74 : BitVec 64 := 0xccc0ccc0ccc0ccc
def g0_v75 : BitVec 64 := 0xcccccccc88880000
def g0_v76 : BitVec 64 := 0xff00ff00ff00ff0
def g0_v77 : BitVec 64 := 0xfff0fff0fff0fff0
def g0_v78 : BitVec 64 := 0xffffaaaaffffaaaa
def g0_v79 : BitVec 64 := 0xaaaa0000eeeecccc
def g0_v80 : BitVec 64 := 0xffffffff33303330
def g0_v81 : BitVec 64 := 0x3330333033303330
def g0_v82 : BitVec 64 := 0xcccceeee
def g0_v83 : BitVec 64 := 0xcccceeeecccceeee
def g0_v84 : BitVec 64 := 0xffff0f00ffff0f00
def g0_v85 : BitVec 64 := 0xf000f000f000f00
def g0_v86 : BitVec 64 := 0xaa00ff00aa00ff00
def g0_v87 : BitVec 64 := 0x5555000055550000
def g0_v88 : BitVec 64 := 0xcccccccc0000cccc
def g0_v89 : BitVec 64 := 0xcccc0000
def g0_v90 : BitVec 64 := 0xffff0000ffffcc00
def g0_v91 : BitVec 64 := 0xcc00cc00
def g0_v92 : BitVec 64 := 0xaaaaaaaa2a2a2a2a
def g0_v93 : BitVec 64 := 0xc0c0c0c0
def g0_v94 : BitVec 64 := 0x88888888
def g0_v95 : BitVec 64 := 0xaaaaaaaaeeeeeeee
def g0_v96 : BitVec 64 := 0xaa00aa00aa88aa88
def g0_v97 : BitVec 64 := 0xff00ff00ffccffcc
def g0_v98 : BitVec 64 := 0xf0f00000fcfc
def g0_v99 : BitVec 64 := 0xf0f0f0f0fcfcfcfc
def g0_v100 : BitVec 64 := 0xcccccccc88888888
def g0_v101 : BitVec 64 := 0x44444444
def g0_v102 : BitVec 64 := 0xcccc
def g0_v103 : BitVec 64 := 0xffff000033330000
def g0_v104 : BitVec 64 := 0xfaf0fa00faf0fa00
def g0_v105 : BitVec 64 := 0xaaaaaaaa66666666
def g0_v106 : BitVec 64 := 0xeeeeeeee
def g0_v107 : BitVec 64 := 0xffffffff22222222
def g0_v108 : BitVec 64 := 0xcccccc00cccccc
def g0_v109 : BitVec 64 := 0xc8c8c8c8c8c8c8c8
def g0_v110 : BitVec 64 := 0x8c8c8c8c8c8c8c8c
def g0_v111 : BitVec 64 := 0x5050505050505050
def g0_v112 : BitVec 64 := 0xff000000ff0000
def g0_v113 : BitVec 64 := 0x88cc88cc88cc88cc
def g0_v114 : BitVec 64 := 0x5500550055005500
def g0_v115 : BitVec 64 := 0xccc0ccc0ccc0ccc0
def g0_v116 : BitVec 64 := 0x8888cccc8888cccc
def g0_v117 : BitVec 64 := 0xaaaaaaaa22222222
def g0_L4 : Array W6Node := Array.mk [
([g0_v20,g0_v2,g0_v3,g0_v11,g0_v5],[(g0_v12,g0_v8,g0_v2),(g0_v11,g0_v12,g0_v7),(g0_v21,g0_v2,g0_v8),(g0_v20,g0_v1,g0_v21)],[8],[]),
([g0_v10,g0_v15,g0_v1,g0_v3,g0_v8],[(g0_v6,g0_v7,g0_v2),(g0_v9,g0_v7,g0_v2),(g0_v15,g0_v6,g0_v9),(g0_v10,g0_v2,g0_v5)],[],[]),
([g0_v10,g0_v38,g0_v1,g0_v2,g0_v3],[(g0_v34,g0_v8,g0_v7),(g0_v33,g0_v8,g0_v7),(g0_v10,g0_v2,g0_v5),(g0_v38,g0_v34,g0_v33)],[],[]),
([g0_v1,g0_v2,g0_v104,g0_v7,g0_v5],[(g0_v33,g0_v8,g0_v7),(g0_v41,g0_v8,g0_v1),(g0_v42,g0_v41,g0_v3),(g0_v104,g0_v42,g0_v33)],[],[]),
([g0_v10,g0_v58,g0_v1,g0_v2,g0_v8],[(g0_v30,g0_v3,g0_v7),(g0_v59,g0_v3,g0_v7),(g0_v58,g0_v30,g0_v59),(g0_v10,g0_v2,g0_v5)],[],[]),
([g0_v10,g0_v76,g0_v1,g0_v2,g0_v7],[(g0_v73,g0_v3,g0_v8),(g0_v77,g0_v3,g0_v8),(g0_v10,g0_v2,g0_v5),(g0_v76,g0_v73,g0_v77)],[],[]),
([g0_v105,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v10,g0_v2,g0_v5),(g0_v94,g0_v10,g0_v1),(g0_v95,g0_v10,g0_v1),(g0_v105,g0_v94,g0_v95)],[],[])
]
def g0_L5 : Array W6Node := Array.mk [
([g0_v0,g0_v1,g0_v2,g0_v3,g0_v4,g0_v5],[(g0_v6,g0_v7,g0_v2),(g0_v4,g0_v6,g0_v8),(g0_v0,g0_v3,g0_v7)],[],[]),
([g0_v1,g0_v2,g0_v3,g0_v4,g0_v9,g0_v5],[(g0_v6,g0_v7,g0_v2),(g0_v4,g0_v6,g0_v8),(g0_v9,g0_v2,g0_v7)],[8],[(1,0)]),
([g0_v10,g0_v1,g0_v2,g0_v3,g0_v8,g0_v11],[(g0_v12,g0_v8,g0_v2),(g0_v11,g0_v12,g0_v7),(g0_v10,g0_v2,g0_v5)],[],[]),
([g0_v10,g0_v13,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v14,g0_v3,g0_v2),(g0_v13,g0_v14,g0_v1),(g0_v10,g0_v2,g0_v5)],[],[]),
([g0_v15,g0_v1,g0_v2,g0_v3,g0_v8,g0_v5],[(g0_v6,g0_v7,g0_v2),(g0_v9,g0_v7,g0_v2),(g0_v15,g0_v6,g0_v9)],[8],[(0,1)]),
([g0_v16,g0_v2,g0_v17,g0_v3,g0_v7,g0_v5],[(g0_v16,g0_v1,g0_v2),(g0_v18,g0_v1,g0_v2),(g0_v17,g0_v18,g0_v8)],[],[(2,0)]),
([g0_v19,g0_v20,g0_v2,g0_v3,g0_v7,g0_v5],[(g0_v21,g0_v8,g0_v2),(g0_v19,g0_v8,g0_v7),(g0_v20,g0_v1,g0_v21)],[],[]),
([g0_v1,g0_v2,g0_v22,g0_v3,g0_v8,g0_v7],[(g0_v18,g0_v1,g0_v2),(g0_v10,g0_v2,g0_v5),(g0_v22,g0_v10,g0_v18)],[],[]),
([g0_v10,g0_v20,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v21,g0_v8,g0_v2),(g0_v10,g0_v2,g0_v5),(g0_v20,g0_v21,g0_v1)],[],[]),
([g0_v10,g0_v23,g0_v1,g0_v2,g0_v3,g0_v8],[(g0_v24,g0_v3,g0_v2),(g0_v10,g0_v2,g0_v5),(g0_v23,g0_v24,g0_v7)],[],[]),
([g0_v15,g0_v1,g0_v3,g0_v8,g0_v5],[(g0_v25,g0_v7,g0_v2),(g0_v26,g0_v7,g0_v2),(g0_v15,g0_v26,g0_v25)],[],[]),
([g0_v10,g0_v26,g0_v25,g0_v1,g0_v3,g0_v8],[(g0_v25,g0_v7,g0_v2),(g0_v26,g0_v7,g0_v2),(g0_v10,g0_v2,g0_v5)],[],[(0,1)]),
([g0_v27,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v28,g0_v1,g0_v2),(g0_v10,g0_v2,g0_v5),(g0_v27,g0_v10,g0_v28)],[],[]),
([g0_v26,g0_v29,g0_v1,g0_v30,g0_v8,g0_v5],[(g0_v26,g0_v7,g0_v2),(g0_v29,g0_v2,g0_v3),(g0_v30,g0_v3,g0_v7)],[],[]),
([g0_v26,g0_v1,g0_v3,g0_v31,g0_v8,g0_v5],[(g0_v26,g0_v7,g0_v2),(g0_v30,g0_v3,g0_v7),(g0_v31,g0_v2,g0_v30)],[],[]),
([g0_v1,g0_v2,g0_v3,g0_v32,g0_v33,g0_v5],[(g0_v34,g0_v8,g0_v7),(g0_v32,g0_v34,g0_v2),(g0_v33,g0_v8,g0_v7)],[],[]),
([g0_v35,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v36,g0_v1,g0_v3),(g0_v37,g0_v36,g0_v2),(g0_v35,g0_v37,g0_v5)],[],[]),
([g0_v38,g0_v1,g0_v2,g0_v3,g0_v5],[(g0_v34,g0_v8,g0_v7),(g0_v33,g0_v8,g0_v7),(g0_v38,g0_v34,g0_v33)],[],[]),
([g0_v10,g0_v36,g0_v2,g0_v39,g0_v8,g0_v7],[(g0_v36,g0_v1,g0_v3),(g0_v39,g0_v1,g0_v3),(g0_v10,g0_v2,g0_v5)],[],[(2,2)]),
([g0_v1,g0_v40,g0_v3,g0_v7,g0_v33,g0_v5],[(g0_v33,g0_v8,g0_v7),(g0_v41,g0_v8,g0_v1),(g0_v40,g0_v41,g0_v2)],[],[]),
([g0_v1,g0_v2,g0_v42,g0_v7,g0_v33,g0_v5],[(g0_v33,g0_v8,g0_v7),(g0_v41,g0_v8,g0_v1),(g0_v42,g0_v41,g0_v3)],[],[(0,3)]),
([g0_v43,g0_v2,g0_v30,g0_v39,g0_v8,g0_v5],[(g0_v39,g0_v3,g0_v1),(g0_v30,g0_v3,g0_v7),(g0_v43,g0_v7,g0_v1)],[],[]),
([g0_v41,g0_v1,g0_v2,g0_v44,g0_v7,g0_v5],[(g0_v33,g0_v8,g0_v7),(g0_v41,g0_v8,g0_v1),(g0_v44,g0_v3,g0_v33)],[],[(0,3)]),
([g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v45],[(g0_v39,g0_v1,g0_v3),(g0_v46,g0_v2,g0_v39),(g0_v45,g0_v46,g0_v5)],[],[]),
([g0_v10,g0_v47,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v33,g0_v8,g0_v7),(g0_v10,g0_v2,g0_v5),(g0_v47,g0_v33,g0_v1)],[],[]),
([g0_v10,g0_v48,g0_v1,g0_v2,g0_v3,g0_v8],[(g0_v39,g0_v3,g0_v1),(g0_v10,g0_v2,g0_v5),(g0_v48,g0_v39,g0_v7)],[],[]),
([g0_v49,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v19,g0_v8,g0_v7),(g0_v50,g0_v19,g0_v2),(g0_v49,g0_v50,g0_v5)],[],[]),
([g0_v51,g0_v1,g0_v40,g0_v3,g0_v8,g0_v7],[(g0_v41,g0_v1,g0_v8),(g0_v40,g0_v41,g0_v2),(g0_v51,g0_v40,g0_v5)],[],[]),
([g0_v10,g0_v1,g0_v40,g0_v3,g0_v8,g0_v7],[(g0_v41,g0_v1,g0_v8),(g0_v40,g0_v41,g0_v2),(g0_v10,g0_v2,g0_v5)],[],[]),
([g0_v51,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v41,g0_v1,g0_v8),(g0_v40,g0_v41,g0_v2),(g0_v51,g0_v40,g0_v5)],[],[]),
([g0_v52,g0_v53,g0_v1,g0_v3,g0_v8,g0_v7],[(g0_v30,g0_v3,g0_v7),(g0_v53,g0_v30,g0_v2),(g0_v52,g0_v53,g0_v5)],[],[]),
([g0_v52,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v30,g0_v3,g0_v7),(g0_v53,g0_v30,g0_v2),(g0_v52,g0_v53,g0_v5)],[],[]),
([g0_v10,g0_v53,g0_v1,g0_v3,g0_v8,g0_v7],[(g0_v30,g0_v3,g0_v7),(g0_v53,g0_v30,g0_v2),(g0_v10,g0_v2,g0_v5)],[],[]),
([g0_v10,g0_v1,g0_v2,g0_v3,g0_v8,g0_v54],[(g0_v41,g0_v8,g0_v1),(g0_v54,g0_v41,g0_v7),(g0_v10,g0_v2,g0_v5)],[],[]),
([g0_v10,g0_v55,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v30,g0_v3,g0_v7),(g0_v55,g0_v30,g0_v1),(g0_v10,g0_v2,g0_v5)],[],[]),
([g0_v1,g0_v56,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v41,g0_v1,g0_v8),(g0_v57,g0_v41,g0_v5),(g0_v56,g0_v2,g0_v57)],[],[]),
([g0_v58,g0_v1,g0_v2,g0_v8,g0_v5],[(g0_v30,g0_v3,g0_v7),(g0_v59,g0_v3,g0_v7),(g0_v58,g0_v30,g0_v59)],[8],[(0,4)]),
([g0_v41,g0_v60,g0_v2,g0_v3,g0_v7,g0_v5],[(g0_v41,g0_v1,g0_v8),(g0_v61,g0_v1,g0_v8),(g0_v60,g0_v2,g0_v61)],[8],[]),
([g0_v10,g0_v41,g0_v2,g0_v3,g0_v61,g0_v7],[(g0_v41,g0_v1,g0_v8),(g0_v61,g0_v1,g0_v8),(g0_v10,g0_v2,g0_v5)],[],[(1,4)]),
([g0_v62,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v41,g0_v1,g0_v8),(g0_v10,g0_v2,g0_v5),(g0_v62,g0_v10,g0_v41)],[],[]),
([g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v63],[(g0_v61,g0_v1,g0_v8),(g0_v64,g0_v2,g0_v61),(g0_v63,g0_v64,g0_v5)],[],[]),
([g0_v65,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v0,g0_v3,g0_v7),(g0_v66,g0_v0,g0_v2),(g0_v65,g0_v66,g0_v5)],[],[]),
([g0_v0,g0_v1,g0_v2,g0_v3,g0_v8,g0_v67],[(g0_v0,g0_v3,g0_v7),(g0_v68,g0_v1,g0_v7),(g0_v67,g0_v68,g0_v5)],[],[]),
([g0_v10,g0_v0,g0_v69,g0_v1,g0_v2,g0_v8],[(g0_v0,g0_v3,g0_v7),(g0_v10,g0_v2,g0_v5),(g0_v69,g0_v3,g0_v7)],[],[(0,4)]),
([g0_v70,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v68,g0_v1,g0_v7),(g0_v71,g0_v68,g0_v2),(g0_v70,g0_v71,g0_v5)],[],[]),
([g0_v72,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v73,g0_v3,g0_v8),(g0_v74,g0_v73,g0_v2),(g0_v72,g0_v74,g0_v5)],[],[]),
([g0_v1,g0_v75,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v68,g0_v1,g0_v7),(g0_v67,g0_v68,g0_v5),(g0_v75,g0_v2,g0_v67)],[],[]),
([g0_v76,g0_v1,g0_v2,g0_v7,g0_v5],[(g0_v73,g0_v3,g0_v8),(g0_v77,g0_v3,g0_v8),(g0_v76,g0_v73,g0_v77)],[],[]),
([g0_v10,g0_v68,g0_v2,g0_v3,g0_v8,g0_v78],[(g0_v68,g0_v1,g0_v7),(g0_v78,g0_v1,g0_v7),(g0_v10,g0_v2,g0_v5)],[],[(1,5)]),
([g0_v79,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v68,g0_v1,g0_v7),(g0_v10,g0_v2,g0_v5),(g0_v79,g0_v10,g0_v68)],[],[]),
([g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v80],[(g0_v77,g0_v3,g0_v8),(g0_v81,g0_v2,g0_v77),(g0_v80,g0_v81,g0_v5)],[],[]),
([g0_v82,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v43,g0_v1,g0_v7),(g0_v83,g0_v43,g0_v2),(g0_v82,g0_v83,g0_v5)],[],[]),
([g0_v10,g0_v1,g0_v2,g0_v3,g0_v8,g0_v84],[(g0_v85,g0_v8,g0_v3),(g0_v84,g0_v85,g0_v7),(g0_v10,g0_v2,g0_v5)],[],[]),
([g0_v10,g0_v86,g0_v1,g0_v2,g0_v3,g0_v7],[(g0_v87,g0_v7,g0_v1),(g0_v86,g0_v87,g0_v8),(g0_v10,g0_v2,g0_v5)],[],[]),
([g0_v10,g0_v43,g0_v87,g0_v2,g0_v3,g0_v8],[(g0_v43,g0_v1,g0_v7),(g0_v87,g0_v1,g0_v7),(g0_v10,g0_v2,g0_v5)],[],[(1,5)]),
([g0_v10,g0_v1,g0_v88,g0_v3,g0_v8,g0_v7],[(g0_v10,g0_v2,g0_v5),(g0_v89,g0_v10,g0_v7),(g0_v88,g0_v89,g0_v2)],[],[]),
([g0_v10,g0_v1,g0_v2,g0_v3,g0_v8,g0_v90],[(g0_v10,g0_v2,g0_v5),(g0_v91,g0_v10,g0_v8),(g0_v90,g0_v91,g0_v7)],[],[]),
([g0_v10,g0_v92,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v10,g0_v2,g0_v5),(g0_v93,g0_v10,g0_v3),(g0_v92,g0_v93,g0_v1)],[],[]),
([g0_v94,g0_v95,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v10,g0_v2,g0_v5),(g0_v94,g0_v10,g0_v1),(g0_v95,g0_v10,g0_v1)],[],[(0,6)]),
([g0_v10,g0_v96,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v10,g0_v2,g0_v5),(g0_v97,g0_v10,g0_v8),(g0_v96,g0_v97,g0_v1)],[],[]),
([g0_v10,g0_v98,g0_v1,g0_v2,g0_v3,g0_v8],[(g0_v10,g0_v2,g0_v5),(g0_v99,g0_v10,g0_v3),(g0_v98,g0_v99,g0_v7)],[],[]),
([g0_v10,g0_v1,g0_v100,g0_v3,g0_v8,g0_v7],[(g0_v10,g0_v2,g0_v5),(g0_v101,g0_v10,g0_v1),(g0_v100,g0_v101,g0_v2)],[],[]),
([g0_v102,g0_v1,g0_v2,g0_v3,g0_v8,g0_v103],[(g0_v10,g0_v2,g0_v5),(g0_v103,g0_v10,g0_v7),(g0_v102,g0_v10,g0_v7)],[],[])
]
def g0_L6 : Array W6Node := Array.mk [
([g0_v1,g0_v2,g0_v3,g0_v8,g0_v11,g0_v5],[(g0_v12,g0_v8,g0_v2),(g0_v11,g0_v12,g0_v7)],[4,7,8],[(1,0),(1,1),(0,2)]),
([g0_v13,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v14,g0_v3,g0_v2),(g0_v13,g0_v14,g0_v1)],[8],[(0,3)]),
([g0_v16,g0_v2,g0_v18,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v16,g0_v1,g0_v2),(g0_v18,g0_v1,g0_v2)],[],[(3,4),(3,1),(0,5)]),
([g0_v0,g0_v1,g0_v6,g0_v2,g0_v3,g0_v8,g0_v5],[(g0_v6,g0_v7,g0_v2),(g0_v0,g0_v7,g0_v3)],[],[(0,0)]),
([g0_v10,g0_v16,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v16,g0_v1,g0_v2),(g0_v10,g0_v2,g0_v5)],[],[(2,2),(1,3)]),
([g0_v19,g0_v1,g0_v2,g0_v3,g0_v21,g0_v7,g0_v5],[(g0_v21,g0_v8,g0_v2),(g0_v19,g0_v8,g0_v7)],[],[(0,6)]),
([g0_v1,g0_v18,g0_v3,g0_v8,g0_v21,g0_v7,g0_v5],[(g0_v18,g0_v1,g0_v2),(g0_v21,g0_v2,g0_v8)],[4],[]),
([g0_v26,g0_v1,g0_v3,g0_v24,g0_v8,g0_v7,g0_v5],[(g0_v24,g0_v3,g0_v2),(g0_v26,g0_v2,g0_v7)],[6],[]),
([g0_v10,g0_v1,g0_v2,g0_v18,g0_v3,g0_v8,g0_v7],[(g0_v18,g0_v1,g0_v2),(g0_v10,g0_v2,g0_v5)],[],[(0,7),(2,8),(1,9)]),
([g0_v20,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v21,g0_v8,g0_v2),(g0_v20,g0_v21,g0_v1)],[0,5,8],[(2,5),(0,8),(0,6)]),
([g0_v23,g0_v1,g0_v2,g0_v3,g0_v8,g0_v5],[(g0_v24,g0_v3,g0_v2),(g0_v23,g0_v24,g0_v7)],[8],[(0,9)]),
([g0_v106,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v18,g0_v1,g0_v2),(g0_v106,g0_v18,g0_v5)],[8],[]),
([g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v107],[(g0_v28,g0_v1,g0_v2),(g0_v107,g0_v28,g0_v5)],[8],[]),
([g0_v26,g0_v25,g0_v1,g0_v3,g0_v8,g0_v5],[(g0_v25,g0_v7,g0_v2),(g0_v26,g0_v7,g0_v2)],[6,7],[(0,10)]),
([g0_v26,g0_v25,g0_v1,g0_v2,g0_v3,g0_v8,g0_v5],[(g0_v25,g0_v7,g0_v2),(g0_v26,g0_v7,g0_v2)],[8],[(0,4),(0,11)]),
([g0_v28,g0_v2,g0_v3,g0_v39,g0_v8,g0_v7,g0_v5],[(g0_v28,g0_v1,g0_v2),(g0_v39,g0_v1,g0_v3)],[0],[]),
([g0_v10,g0_v28,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v28,g0_v1,g0_v2),(g0_v10,g0_v2,g0_v5)],[],[(0,12),(3,11)]),
([g0_v26,g0_v29,g0_v1,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v26,g0_v7,g0_v2),(g0_v29,g0_v2,g0_v3)],[2,6],[(0,13)]),
([g0_v10,g0_v26,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v26,g0_v7,g0_v2),(g0_v10,g0_v2,g0_v5)],[],[(0,11)]),
([g0_v26,g0_v1,g0_v2,g0_v30,g0_v3,g0_v8,g0_v5],[(g0_v26,g0_v7,g0_v2),(g0_v30,g0_v3,g0_v7)],[3],[(0,14),(0,13)]),
([g0_v1,g0_v2,g0_v37,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v36,g0_v1,g0_v3),(g0_v37,g0_v36,g0_v2)],[8],[(2,15),(0,16)]),
([g0_v108,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v34,g0_v8,g0_v7),(g0_v108,g0_v34,g0_v2)],[8],[]),
([g0_v36,g0_v2,g0_v39,g0_v8,g0_v7,g0_v5],[(g0_v36,g0_v1,g0_v3),(g0_v39,g0_v1,g0_v3)],[0,1,8],[(2,15),(2,17),(0,18)]),
([g0_v10,g0_v36,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v36,g0_v1,g0_v3),(g0_v10,g0_v2,g0_v5)],[],[(0,18)]),
([g0_v41,g0_v1,g0_v2,g0_v3,g0_v7,g0_v33,g0_v5],[(g0_v33,g0_v8,g0_v7),(g0_v41,g0_v8,g0_v1)],[1,6],[(0,19),(0,20),(3,21),(0,22)]),
([g0_v43,g0_v2,g0_v3,g0_v39,g0_v8,g0_v7,g0_v5],[(g0_v39,g0_v1,g0_v3),(g0_v43,g0_v1,g0_v7)],[2,6],[(0,21)]),
([g0_v1,g0_v109,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v39,g0_v1,g0_v3),(g0_v109,g0_v2,g0_v39)],[0,1,8],[]),
([g0_v46,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v39,g0_v1,g0_v3),(g0_v46,g0_v2,g0_v39)],[8],[(0,23)]),
([g0_v10,g0_v1,g0_v2,g0_v3,g0_v39,g0_v8,g0_v7],[(g0_v39,g0_v1,g0_v3),(g0_v10,g0_v2,g0_v5)],[],[(0,18),(2,24),(1,25),(3,24),(0,25)]),
([g0_v47,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v33,g0_v8,g0_v7),(g0_v47,g0_v33,g0_v1)],[0,7,8],[(0,24),(1,22)]),
([g0_v48,g0_v1,g0_v2,g0_v3,g0_v8,g0_v5],[(g0_v39,g0_v3,g0_v1),(g0_v48,g0_v39,g0_v7)],[3,7,8],[(0,25)]),
([g0_v1,g0_v2,g0_v50,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v19,g0_v8,g0_v7),(g0_v50,g0_v19,g0_v2)],[8],[(0,26)]),
([g0_v110,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v111,g0_v3,g0_v1),(g0_v110,g0_v111,g0_v2)],[0,2],[]),
([g0_v0,g0_v112,g0_v1,g0_v2,g0_v3,g0_v8,g0_v5],[(g0_v112,g0_v7,g0_v8),(g0_v0,g0_v3,g0_v7)],[],[]),
([g0_v10,g0_v19,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v19,g0_v8,g0_v7),(g0_v10,g0_v2,g0_v5)],[],[]),
([g0_v19,g0_v1,g0_v2,g0_v3,g0_v77,g0_v7,g0_v5],[(g0_v19,g0_v8,g0_v7),(g0_v77,g0_v3,g0_v8)],[],[]),
([g0_v19,g0_v112,g0_v1,g0_v2,g0_v3,g0_v5],[(g0_v19,g0_v8,g0_v7),(g0_v112,g0_v8,g0_v7)],[4,5],[]),
([g0_v1,g0_v40,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v41,g0_v1,g0_v8),(g0_v40,g0_v41,g0_v2)],[0,4,8],[(3,14),(2,19),(1,14),(0,27),(0,19)]),
([g0_v1,g0_v2,g0_v40,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v41,g0_v1,g0_v8),(g0_v40,g0_v41,g0_v2)],[0,4,8],[(3,14),(1,14),(0,28),(0,29)]),
([g0_v53,g0_v1,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v30,g0_v3,g0_v7),(g0_v53,g0_v30,g0_v2)],[8],[(0,30)]),
([g0_v53,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v30,g0_v3,g0_v7),(g0_v53,g0_v30,g0_v2)],[8],[(0,31),(0,32)]),
([g0_v1,g0_v2,g0_v3,g0_v8,g0_v54,g0_v5],[(g0_v41,g0_v8,g0_v1),(g0_v54,g0_v41,g0_v7)],[0,7,8],[(2,20),(0,33)]),
([g0_v55,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v30,g0_v3,g0_v7),(g0_v55,g0_v30,g0_v1)],[0,8],[(0,34)]),
([g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v57],[(g0_v41,g0_v1,g0_v8),(g0_v57,g0_v41,g0_v5)],[],[(0,35),(1,31)]),
([g0_v41,g0_v2,g0_v3,g0_v61,g0_v7,g0_v5],[(g0_v41,g0_v1,g0_v8),(g0_v61,g0_v1,g0_v8)],[0,1,8],[(1,36),(0,37),(0,38)]),
([g0_v43,g0_v1,g0_v2,g0_v30,g0_v3,g0_v8,g0_v5],[(g0_v30,g0_v7,g0_v3),(g0_v43,g0_v7,g0_v1)],[1,3],[(0,21)]),
([g0_v10,g0_v41,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v41,g0_v1,g0_v8),(g0_v10,g0_v2,g0_v5)],[],[(0,39),(1,31),(0,28),(1,32),(2,33),(1,34),(0,33),(3,34),(0,38)]),
([g0_v1,g0_v60,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v61,g0_v1,g0_v8),(g0_v60,g0_v2,g0_v61)],[8],[(0,37)]),
([g0_v64,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v61,g0_v1,g0_v8),(g0_v64,g0_v2,g0_v61)],[8],[(0,40)]),
([g0_v10,g0_v1,g0_v2,g0_v3,g0_v8,g0_v61,g0_v7],[(g0_v61,g0_v1,g0_v8),(g0_v10,g0_v2,g0_v5)],[],[(0,38)]),
([g0_v1,g0_v2,g0_v66,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v0,g0_v3,g0_v7),(g0_v66,g0_v0,g0_v2)],[7,8],[(0,41)]),
([g0_v113,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v114,g0_v8,g0_v1),(g0_v113,g0_v114,g0_v2)],[],[]),
([g0_v0,g0_v68,g0_v1,g0_v2,g0_v3,g0_v8,g0_v5],[(g0_v0,g0_v3,g0_v7),(g0_v68,g0_v1,g0_v7)],[],[(0,42)]),
([g0_v10,g0_v0,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v0,g0_v3,g0_v7),(g0_v10,g0_v2,g0_v5)],[],[(0,43)]),
([g0_v0,g0_v69,g0_v1,g0_v2,g0_v8,g0_v5],[(g0_v0,g0_v3,g0_v7),(g0_v69,g0_v3,g0_v7)],[2,3,8],[(0,36),(0,43)]),
([g0_v1,g0_v2,g0_v71,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v68,g0_v1,g0_v7),(g0_v71,g0_v68,g0_v2)],[8],[(0,44)]),
([g0_v74,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v73,g0_v3,g0_v8),(g0_v74,g0_v73,g0_v2)],[8],[(0,45)]),
([g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v67],[(g0_v68,g0_v1,g0_v7),(g0_v67,g0_v68,g0_v5)],[0,6],[(3,42),(0,46),(1,45),(0,42)]),
([g0_v68,g0_v2,g0_v3,g0_v8,g0_v78,g0_v5],[(g0_v68,g0_v1,g0_v7),(g0_v78,g0_v1,g0_v7)],[0,1,8],[(1,47),(0,48)]),
([g0_v10,g0_v68,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v68,g0_v1,g0_v7),(g0_v10,g0_v2,g0_v5)],[],[(0,49),(1,45),(0,48)]),
([g0_v1,g0_v115,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v77,g0_v3,g0_v8),(g0_v115,g0_v2,g0_v77)],[],[]),
([g0_v81,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v77,g0_v3,g0_v8),(g0_v81,g0_v2,g0_v77)],[8],[(0,50)]),
([g0_v10,g0_v1,g0_v2,g0_v3,g0_v8,g0_v77,g0_v7],[(g0_v77,g0_v3,g0_v8),(g0_v10,g0_v2,g0_v5)],[],[]),
([g0_v1,g0_v2,g0_v83,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v43,g0_v1,g0_v7),(g0_v83,g0_v43,g0_v2)],[8],[(0,51)]),
([g0_v116,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v87,g0_v7,g0_v1),(g0_v116,g0_v87,g0_v2)],[8],[]),
([g0_v1,g0_v2,g0_v3,g0_v8,g0_v84,g0_v5],[(g0_v85,g0_v8,g0_v3),(g0_v84,g0_v85,g0_v7)],[7,8],[(0,52)]),
([g0_v86,g0_v1,g0_v2,g0_v3,g0_v7,g0_v5],[(g0_v87,g0_v7,g0_v1),(g0_v86,g0_v87,g0_v8)],[4,8],[(0,53)]),
([g0_v43,g0_v87,g0_v2,g0_v3,g0_v8,g0_v5],[(g0_v43,g0_v1,g0_v7),(g0_v87,g0_v1,g0_v7)],[0,1,8],[(1,47),(0,54)]),
([g0_v10,g0_v43,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v43,g0_v1,g0_v7),(g0_v10,g0_v2,g0_v5)],[],[(2,52),(3,53),(0,54)]),
([g0_v94,g0_v10,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v10,g0_v2,g0_v5),(g0_v94,g0_v10,g0_v1)],[],[(3,55),(2,56),(1,57),(0,58)]),
([g0_v10,g0_v1,g0_v95,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v10,g0_v2,g0_v5),(g0_v95,g0_v10,g0_v1)],[],[(0,58),(2,59),(1,60)]),
([g0_v102,g0_v10,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v10,g0_v2,g0_v5),(g0_v102,g0_v10,g0_v7)],[],[(3,61)]),
([g0_v10,g0_v117,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v10,g0_v2,g0_v5),(g0_v117,g0_v10,g0_v1)],[],[(3,62)])
]
def g0_L7 : Array W6Node := Array.mk [
([g0_v16,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v16,g0_v1,g0_v2)],[0,1,2,3,4,5,6,7,8],[(2,0),(1,1),(0,2),(3,3),(0,4)]),
([g0_v1,g0_v2,g0_v18,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v18,g0_v1,g0_v2)],[0,1,2,3,4,5,6,7,8],[(0,2),(2,5),(0,6),(1,7),(0,8),(2,9),(1,10),(0,11)]),
([g0_v28,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v28,g0_v1,g0_v2)],[0,1,2,3,4,5,6,7,8],[(0,12),(3,13),(3,14),(0,15),(0,16)]),
([g0_v26,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v26,g0_v7,g0_v2)],[0,1,2,3,4,5,6,7,8],[(0,7),(0,17),(0,13),(0,14),(0,18),(0,19)]),
([g0_v36,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v36,g0_v1,g0_v3)],[0,1,2,4,5,6,7,8],[(0,20),(2,21),(0,22),(0,23)]),
([g0_v1,g0_v2,g0_v3,g0_v39,g0_v8,g0_v7,g0_v5],[(g0_v39,g0_v1,g0_v3)],[1,2,3,4,5,6,7,8],[(0,15),(0,22),(2,24),(0,25),(1,15),(0,26),(0,27),(0,28),(1,25),(3,24),(2,29),(1,30),(3,29),(0,30)]),
([g0_v19,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v19,g0_v8,g0_v7)],[0,1,2,3,4,5,6,8],[(0,31),(3,32),(1,33),(0,5),(0,34),(0,35),(0,36)]),
([g0_v41,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v41,g0_v1,g0_v8)],[0,1,2,3,4,6,7,8],[(0,37),(0,38),(1,39),(1,40),(2,41),(1,42),(0,41),(3,42),(0,43),(3,19),(2,24),(0,44),(3,45),(1,19),(0,46),(1,45),(0,24)]),
([g0_v1,g0_v2,g0_v3,g0_v8,g0_v61,g0_v7,g0_v5],[(g0_v61,g0_v1,g0_v8)],[0,1,2,3,4,6,7,8],[(0,44),(0,47),(0,48),(0,49)]),
([g0_v0,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v0,g0_v3,g0_v7)],[0,1,2,3,4,5,7,8],[(0,50),(3,51),(0,52),(0,3),(0,53),(0,54),(0,33)]),
([g0_v68,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v68,g0_v1,g0_v7)],[0,1,2,3,4,5,6,8],[(0,55),(1,56),(0,57),(3,52),(0,58),(0,59),(0,52)]),
([g0_v1,g0_v2,g0_v3,g0_v8,g0_v77,g0_v7,g0_v5],[(g0_v77,g0_v3,g0_v8)],[0,1,2,3,4,5,6,7,8],[(3,35),(0,60),(0,61),(0,62),(0,35)]),
([g0_v43,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[(g0_v43,g0_v1,g0_v7)],[0,1,2,3,4,5,6,7,8],[(0,63),(3,64),(2,65),(3,66),(0,25),(0,67),(0,68),(0,45)]),
([g0_v10,g0_v1,g0_v2,g0_v3,g0_v8,g0_v7],[(g0_v10,g0_v2,g0_v5)],[8],[(0,69),(0,70),(3,71),(0,72),(1,69),(1,70),(2,71),(1,72),(2,69),(2,70),(1,71),(2,72),(3,69),(3,70),(0,71),(3,72),(0,4),(0,8),(0,16),(3,18),(0,23),(0,28),(2,34),(3,34),(0,46),(0,49),(1,53),(3,53),(0,59),(1,62),(0,68),(3,68),(1,4),(1,8),(2,18),(1,16),(2,4),(2,8),(1,18),(2,16),(3,4),(3,8),(0,18),(3,16),(1,59),(0,62),(1,68),(2,68),(1,46),(1,49),(0,53),(2,53),(2,23),(2,28),(0,34),(1,34)])
]
def g0_L8 : Array W6Node := Array.mk [
([g0_v1,g0_v2,g0_v3,g0_v8,g0_v7,g0_v5],[],[8],[(0,0),(0,1),(0,2),(3,3),(0,4),(0,5),(2,6),(3,6),(0,7),(0,8),(1,9),(3,9),(0,10),(1,11),(0,12),(3,12),(1,0),(1,1),(2,3),(1,2),(2,0),(2,1),(1,3),(2,2),(3,0),(3,1),(0,3),(3,2),(0,13),(1,10),(0,11),(1,12),(2,12),(1,7),(1,8),(0,9),(2,9),(2,4),(2,5),(0,6),(1,6)])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_4_0 : checkBlockW6 g0goal 4 g0_pow 9 g0_cfLBs g0_cfMasks g0_cfB0s g0_cfStocks 4 g0_L4 (Array.mk [] : Array W6Node) 0 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_4 : ∀ i < g0_L4.size, checkNodeW6 g0goal 4 g0_pow 9 g0_cfLBs g0_cfMasks g0_cfB0s g0_cfStocks 4 g0_L4 (Array.mk [] : Array W6Node) i = true := by
  intro i hi
  have hsz : g0_L4.size = 7 := by decide +kernel
  have hi' : i < 7 := hsz ▸ hi
  exact checkBlockW6_at g0_chk_4_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_5_0 : checkBlockW6 g0goal 4 g0_pow 9 g0_cfLBs g0_cfMasks g0_cfB0s g0_cfStocks 5 g0_L5 g0_L4 0 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_5_1 : checkBlockW6 g0goal 4 g0_pow 9 g0_cfLBs g0_cfMasks g0_cfB0s g0_cfStocks 5 g0_L5 g0_L4 40 23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_5 : ∀ i < g0_L5.size, checkNodeW6 g0goal 4 g0_pow 9 g0_cfLBs g0_cfMasks g0_cfB0s g0_cfStocks 5 g0_L5 g0_L4 i = true := by
  intro i hi
  have hsz : g0_L5.size = 63 := by decide +kernel
  have hi' : i < 63 := hsz ▸ hi
  by_cases h0 : i < 40
  · exact checkBlockW6_at g0_chk_5_0 i (by omega) (by omega)
  ·
    exact checkBlockW6_at g0_chk_5_1 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_6_0 : checkBlockW6 g0goal 4 g0_pow 9 g0_cfLBs g0_cfMasks g0_cfB0s g0_cfStocks 6 g0_L6 g0_L5 0 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_6_1 : checkBlockW6 g0goal 4 g0_pow 9 g0_cfLBs g0_cfMasks g0_cfB0s g0_cfStocks 6 g0_L6 g0_L5 40 33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_6 : ∀ i < g0_L6.size, checkNodeW6 g0goal 4 g0_pow 9 g0_cfLBs g0_cfMasks g0_cfB0s g0_cfStocks 6 g0_L6 g0_L5 i = true := by
  intro i hi
  have hsz : g0_L6.size = 73 := by decide +kernel
  have hi' : i < 73 := hsz ▸ hi
  by_cases h0 : i < 40
  · exact checkBlockW6_at g0_chk_6_0 i (by omega) (by omega)
  ·
    exact checkBlockW6_at g0_chk_6_1 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_7_0 : checkBlockW6 g0goal 4 g0_pow 9 g0_cfLBs g0_cfMasks g0_cfB0s g0_cfStocks 7 g0_L7 g0_L6 0 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_7 : ∀ i < g0_L7.size, checkNodeW6 g0goal 4 g0_pow 9 g0_cfLBs g0_cfMasks g0_cfB0s g0_cfStocks 7 g0_L7 g0_L6 i = true := by
  intro i hi
  have hsz : g0_L7.size = 14 := by decide +kernel
  have hi' : i < 14 := hsz ▸ hi
  exact checkBlockW6_at g0_chk_7_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_8_0 : checkBlockW6 g0goal 4 g0_pow 9 g0_cfLBs g0_cfMasks g0_cfB0s g0_cfStocks 8 g0_L8 g0_L7 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_chk_8 : ∀ i < g0_L8.size, checkNodeW6 g0goal 4 g0_pow 9 g0_cfLBs g0_cfMasks g0_cfB0s g0_cfStocks 8 g0_L8 g0_L7 i = true := by
  intro i hi
  have hsz : g0_L8.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockW6_at g0_chk_8_0 i (by omega) (by omega)
theorem g0_L4_sound : ∀ i < g0_L4.size, ¬ live (basicOps 64) g0goal 4 (g0_L4[i]?.getD ([], [], [], [])).1.toFinset :=
  level_sound_W6 (by decide) g0_G_valid g0_cof_sound (fun j hj => by simp at hj) g0_chk_4
theorem g0_L5_sound : ∀ i < g0_L5.size, ¬ live (basicOps 64) g0goal 5 (g0_L5[i]?.getD ([], [], [], [])).1.toFinset :=
  level_sound_W6 (by decide) g0_G_valid g0_cof_sound g0_L4_sound g0_chk_5
theorem g0_L6_sound : ∀ i < g0_L6.size, ¬ live (basicOps 64) g0goal 6 (g0_L6[i]?.getD ([], [], [], [])).1.toFinset :=
  level_sound_W6 (by decide) g0_G_valid g0_cof_sound g0_L5_sound g0_chk_6
theorem g0_L7_sound : ∀ i < g0_L7.size, ¬ live (basicOps 64) g0goal 7 (g0_L7[i]?.getD ([], [], [], [])).1.toFinset :=
  level_sound_W6 (by decide) g0_G_valid g0_cof_sound g0_L6_sound g0_chk_7
theorem g0_L8_sound : ∀ i < g0_L8.size, ¬ live (basicOps 64) g0goal 8 (g0_L8[i]?.getD ([], [], [], [])).1.toFinset :=
  level_sound_W6 (by decide) g0_G_valid g0_cof_sound g0_L7_sound g0_chk_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0_sublists : rows6.sublists.filter (fun ws => cover 64 jumps6 g0goal ws) = [rows6] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g0_top_match : sameSet (rows6.map (actB 64 (g0_pow[0]?.getD []))) (g0_L8[0]?.getD ([], [], [], [])).1 = true := by decide +kernel
theorem g0_no_build : ¬ build (basicOps 64) g0goal 8 rows6.toFinset :=
  no_build_of_top g0_G_valid (by decide) g0_sublists g0_top_match (g0_L8_sound 0 (by decide))
def g1goal : BitVec 64 := 0xfefceeecfaf8eaa8
def g1_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],
[0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15,32,33,36,37,34,35,38,39,40,41,44,45,42,43,46,47,16,17,20,21,18,19,22,23,24,25,28,29,26,27,30,31,48,49,52,53,50,51,54,55,56,57,60,61,58,59,62,63]]
def g1_pow : Array (List ℕ) := g1_idx.map (fun l => l.map (fun p => 2 ^ p))
def g1_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_G_valid : (List.range 2).all (symValid 64 2 g1_idx g1_pow g1_inv g1goal) = true := by decide +kernel
def g1_c0goal : BitVec 32 := 0xeeaacc80
def g1_c0_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,2,1,3,4,6,5,7,16,18,17,19,20,22,21,23,8,10,9,11,12,14,13,15,24,26,25,27,28,30,29,31]]
def g1_c0_pow : Array (List ℕ) := g1_c0_idx.map (fun l => l.map (fun p => 2 ^ p))
def g1_c0_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c0_G_valid : (List.range 2).all (symValid 32 2 g1_c0_idx g1_c0_pow g1_c0_inv g1_c0goal) = true := by decide +kernel
def g1_c0_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c0_chk_4_0 : checkBlockP 32 jumps5 g1_c0goal 2 g1_c0_pow 4 g1_c0_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c0_chk_4 : ∀ i < g1_c0_L4.size, checkNodeP 32 jumps5 g1_c0goal 2 g1_c0_pow 4 g1_c0_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g1_c0_L4.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g1_c0_chk_4_0 i (by omega) (by omega)
theorem g1_c0_L4_sound : ∀ i < g1_c0_L4.size, ¬ live (basicOps 32) g1_c0goal 4 (g1_c0_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_c0_G_valid (fun j hj => by simp at hj) g1_c0_chk_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c0_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g1_c0goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g1_c0_top_match : sameSet (rows5.map (actB 32 (g1_c0_pow[0]?.getD []))) (g1_c0_L4[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g1_c0_no_build : ¬ build (basicOps 32) g1_c0goal 4 rows5.toFinset :=
  no_build_of_top g1_c0_G_valid (by decide) g1_c0_sublists g1_c0_top_match (g1_c0_L4_sound 0 (by decide))
def g1_m0 : BitVec 64 := 0x5555555555555555
def g1_st0 : List (BitVec 64) := [0x4444444444444444,0x5050505050505050,0x5500550055005500,0x5555000055550000,0x5555555500000000]
def g1_ix0 : List ℕ := [0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_cspec_0 : g1_ix0.length = 32 ∧ (∀ idx ∈ g1_ix0, idx < 64) ∧ (∀ idx ∈ g1_ix0, g1_m0.getLsbD idx = true) ∧ projS 32 g1_ix0 g1goal = g1_c0goal ∧ g1_st0.all (fun w => rows5.contains (projS 32 g1_ix0 w)) = true := by decide +kernel
def g1_c1goal : BitVec 32 := 0xfcecf8a8
def g1_c1_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,1,4,5,2,3,6,7,16,17,20,21,18,19,22,23,8,9,12,13,10,11,14,15,24,25,28,29,26,27,30,31]]
def g1_c1_pow : Array (List ℕ) := g1_c1_idx.map (fun l => l.map (fun p => 2 ^ p))
def g1_c1_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c1_G_valid : (List.range 2).all (symValid 32 2 g1_c1_idx g1_c1_pow g1_c1_inv g1_c1goal) = true := by decide +kernel
def g1_c1_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c1_chk_4_0 : checkBlockP 32 jumps5 g1_c1goal 2 g1_c1_pow 4 g1_c1_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c1_chk_4 : ∀ i < g1_c1_L4.size, checkNodeP 32 jumps5 g1_c1goal 2 g1_c1_pow 4 g1_c1_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g1_c1_L4.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g1_c1_chk_4_0 i (by omega) (by omega)
theorem g1_c1_L4_sound : ∀ i < g1_c1_L4.size, ¬ live (basicOps 32) g1_c1goal 4 (g1_c1_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_c1_G_valid (fun j hj => by simp at hj) g1_c1_chk_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c1_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g1_c1goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g1_c1_top_match : sameSet (rows5.map (actB 32 (g1_c1_pow[0]?.getD []))) (g1_c1_L4[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g1_c1_no_build : ¬ build (basicOps 32) g1_c1goal 4 rows5.toFinset :=
  no_build_of_top g1_c1_G_valid (by decide) g1_c1_sublists g1_c1_top_match (g1_c1_L4_sound 0 (by decide))
def g1_m1 : BitVec 64 := 0xff00ff00ff00ff
def g1_st1 : List (BitVec 64) := [0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xf000f000f000f0,0xff000000ff0000,0xff00ff00000000]
def g1_ix1 : List ℕ := [0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,48,49,50,51,52,53,54,55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_cspec_1 : g1_ix1.length = 32 ∧ (∀ idx ∈ g1_ix1, idx < 64) ∧ (∀ idx ∈ g1_ix1, g1_m1.getLsbD idx = true) ∧ projS 32 g1_ix1 g1goal = g1_c1goal ∧ g1_st1.all (fun w => rows5.contains (projS 32 g1_ix1 w)) = true := by decide +kernel
def g1_c2goal : BitVec 32 := 0xfeeefaea
def g1_c2_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,1,4,5,2,3,6,7,16,17,20,21,18,19,22,23,8,9,12,13,10,11,14,15,24,25,28,29,26,27,30,31]]
def g1_c2_pow : Array (List ℕ) := g1_c2_idx.map (fun l => l.map (fun p => 2 ^ p))
def g1_c2_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c2_G_valid : (List.range 2).all (symValid 32 2 g1_c2_idx g1_c2_pow g1_c2_inv g1_c2goal) = true := by decide +kernel
def g1_c2_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c2_chk_4_0 : checkBlockP 32 jumps5 g1_c2goal 2 g1_c2_pow 4 g1_c2_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c2_chk_4 : ∀ i < g1_c2_L4.size, checkNodeP 32 jumps5 g1_c2goal 2 g1_c2_pow 4 g1_c2_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g1_c2_L4.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g1_c2_chk_4_0 i (by omega) (by omega)
theorem g1_c2_L4_sound : ∀ i < g1_c2_L4.size, ¬ live (basicOps 32) g1_c2goal 4 (g1_c2_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_c2_G_valid (fun j hj => by simp at hj) g1_c2_chk_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c2_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g1_c2goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g1_c2_top_match : sameSet (rows5.map (actB 32 (g1_c2_pow[0]?.getD []))) (g1_c2_L4[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g1_c2_no_build : ¬ build (basicOps 32) g1_c2goal 4 rows5.toFinset :=
  no_build_of_top g1_c2_G_valid (by decide) g1_c2_sublists g1_c2_top_match (g1_c2_L4_sound 0 (by decide))
def g1_m2 : BitVec 64 := 0xff00ff00ff00ff00
def g1_st2 : List (BitVec 64) := [0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xf000f000f000f000,0xff000000ff000000,0xff00ff0000000000]
def g1_ix2 : List ℕ := [8,9,10,11,12,13,14,15,24,25,26,27,28,29,30,31,40,41,42,43,44,45,46,47,56,57,58,59,60,61,62,63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_cspec_2 : g1_ix2.length = 32 ∧ (∀ idx ∈ g1_ix2, idx < 64) ∧ (∀ idx ∈ g1_ix2, g1_m2.getLsbD idx = true) ∧ projS 32 g1_ix2 g1goal = g1_c2goal ∧ g1_st2.all (fun w => rows5.contains (projS 32 g1_ix2 w)) = true := by decide +kernel
def g1_c3goal : BitVec 32 := 0xeeeceaa8
def g1_c3_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15,16,17,18,19,24,25,26,27,20,21,22,23,28,29,30,31]]
def g1_c3_pow : Array (List ℕ) := g1_c3_idx.map (fun l => l.map (fun p => 2 ^ p))
def g1_c3_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c3_G_valid : (List.range 2).all (symValid 32 2 g1_c3_idx g1_c3_pow g1_c3_inv g1_c3goal) = true := by decide +kernel
def g1_c3_L3 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xcccccccc,0xeeeeaaaa,0xf0f0f0f0,0xff00ff00],[]),
([0x55aa55aa,0xcccccccc,0xf0f0f0f0,0xffff0000],[]),
([0x5555aaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xcccccccc,0xf5f5f0f0,0xff55ff00],[]),
([0x33cc33cc,0xaaaaaaaa,0xf0f0f0f0,0xffff0000],[]),
([0xcccccccc,0xeeeeaaaa,0xf0f0f0f0,0xffccff00],[]),
([0x3030f0f0,0xcccccccc,0xeeeeaaaa,0xff00ff00],[]),
([0xaaaaaaaa,0xcccccccc,0xfcfcf0f0,0xffccff00],[]),
([0x3333cccc,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xcccccccc,0xfff0fff0,0xfffff000],[]),
([0xff00ff0,0xaaaaaaaa,0xcccccccc,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xfff0f0f0,0xffffff00],[]),
([0xffff00,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0],[])
]
def g1_c3_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff88ff88,0xffff0000],[]),
([0x70707070,0xaaaaaaaa,0xcccccccc,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff8888],[]),
([0x77770000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xcccccccc,0xeeeeeeee,0xf0f0f0f0,0xff00ff00,0xffffaaaa],[(0,0)]),
([0xaaaaaaaa,0xcccccccc,0xe0e0e0e0,0xff00ff00,0xffff0000],[]),
([0xee00ee,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xeeee0000,0xf0f0f0f0,0xff00ff00],[(0,0)]),
([0xeeee,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff2222],[]),
([0xaaaaaaaa,0xcccccccc,0xdddd0000,0xf0f0f0f0,0xff00ff00],[]),
([0x22222222,0x44444444,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0x22222222,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffaaaa],[]),
([0x44440000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[(0,0)]),
([0x4444,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xecececec,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0x44cc44cc,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xffa0ffa0,0xffff0000],[]),
([0x50f050f0,0xaaaaaaaa,0xcccccccc,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffa0a0],[]),
([0x55ff0000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xa0a0a0a0,0xcccccccc,0xfafafafa,0xff00ff00,0xffff0000],[(1,1)]),
([0xaaaaaaaa,0xcccccccc,0xf0a0f0a0,0xff00ff00,0xffff0000],[]),
([0xfa00fa,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff00aa],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xf5f50000,0xff00ff00],[]),
([0xaa00aa,0x55005500,0xcccccccc,0xf0f0f0f0,0xffff0000],[(0,1)]),
([0x55550000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaa0000,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffaaaa],[(0,2)]),
([0x55550000,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffaaaa],[]),
([0xaaaaaaaa,0xcccc8888,0xcccccccc,0xf0f0f0f0,0xff00ff00],[(0,0)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffaaaa],[]),
([0xaaaa,0x55550000,0xcccccccc,0xf0f0f0f0,0xff00ff00],[(0,2)]),
([0x8888cccc,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0x55550000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff55ff00],[(0,3)]),
([0x55550000,0xa0a0f0f0,0xaaaaaaaa,0xcccccccc,0xff00ff00],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff55ff00,0xffff0000],[]),
([0xa0a0f0f0,0xaaaaaaaa,0xcccccccc,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xfcfc0000,0xff00ff00],[]),
([0xfcfc,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff0cff0c,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf030f030,0xff00ff00,0xffff0000],[]),
([0xcc00cc,0x33003300,0xaaaaaaaa,0xf0f0f0f0,0xffff0000],[(0,4)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff30ff30,0xffff0000],[]),
([0xaaaaaaaa,0xc0f0c0f0,0xcccccccc,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff3030],[]),
([0xaaaaaaaa,0xcccccccc,0xccff0000,0xf0f0f0f0,0xff00ff00],[]),
([0xcccccccc,0xeeeeaaaa,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xcccccccc,0xeeeeaaaa,0xf0f0f0f0,0xff00ff00],[]),
([0xcccc0000,0xcccccccc,0xeeeeaaaa,0xf0f0f0f0,0xff00ff00],[(1,5),(0,6),(0,5),(1,6)]),
([0x2222aaaa,0xcccc0000,0xcccccccc,0xf0f0f0f0,0xff00ff00],[(0,0)]),
([0xcccc,0xaaaaaaaa,0xcccc0000,0xf0f0f0f0,0xff00ff00],[]),
([0xcccc,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xcccc0000,0xcccccccc,0xf0f0f0f0,0xffccff00],[(0,5),(0,7)]),
([0x3030f0f0,0xaaaaaaaa,0xcccc0000,0xcccccccc,0xff00ff00],[(0,6)]),
([0xcccccccc,0xeeeeaaaa,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0x2222aaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xffccff00,0xffff0000],[]),
([0x3030f0f0,0xaaaaaaaa,0xcccccccc,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccc0000,0xf0f0f0f0,0xff00ff00,0xffffcccc],[(0,8)]),
([0xaaaaaaaa,0xaaaaeeee,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xcccc0000,0xcccccccc,0xf0f0f0f0,0xff00ff00],[(0,0)]),
([0xcccc,0x33330000,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00],[(0,8)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xfffff000],[(0,9)]),
([0xfff0000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xcccccccc,0xf000f000,0xfff0fff0,0xffff0000],[(0,10),(0,9)]),
([0xf000f0,0xf000f00,0xaaaaaaaa,0xcccccccc,0xffff0000],[(0,10)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xfff0ff00,0xffff0000],[(1,11)]),
([0xf0f0f0,0xaaaaaaaa,0xcccccccc,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f00000,0xff00ff00,0xfffff0f0],[(1,11),(1,12)]),
([0xf0f0,0xf0f0000,0xaaaaaaaa,0xcccccccc,0xff00ff00],[(1,12)])
]
def g1_c3_L5 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0x88888888,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(1,0),(0,1),(0,0),(1,1),(0,2),(0,3)]),
([0xaaaaaaaa,0xcccccccc,0xeeeeeeee,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,4),(0,5),(1,6),(1,5),(0,6),(0,7),(0,8)]),
([0x22222222,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,9),(0,10),(0,11),(0,12)]),
([0x44444444,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,13),(0,14),(0,11)]),
([0xa0a0a0a0,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,15),(1,16),(0,17),(1,18),(0,19),(1,20),(0,21)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xfafafafa,0xff00ff00,0xffff0000],[(0,21),(1,22),(0,23)]),
([0xaa00aa,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,24),(1,25),(0,26)]),
([0x50505050,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(1,26)]),
([0xaaaa0000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,27),(0,28)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffaaaa],[(0,4),(0,12),(0,27),(0,29),(0,30),(0,14)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000,0xffffaaaa],[(0,28),(0,29)]),
([0xaaaa,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,31),(0,32)]),
([0x55550000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[(0,29),(0,31),(0,13),(0,33),(1,34),(0,35),(0,34),(1,35)]),
([0x55550000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(1,36),(0,37),(0,36),(1,37),(0,29),(0,32)]),
([0xaaaaaaaa,0xc0c0c0c0,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xfcfcfcfc,0xff00ff00,0xffff0000],[(0,38),(0,39)]),
([0xcc00cc,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(1,40),(0,41),(0,42)]),
([0x30303030,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,43),(1,44),(0,45),(1,46),(1,42)]),
([0xaaaaaaaa,0xcccc0000,0xcccccccc,0xf0f0f0f0,0xff00ff00],[(0,47),(0,48),(0,49),(0,50),(0,13),(0,51),(0,52),(1,53),(0,54),(0,53),(1,54)]),
([0xaaaaaaaa,0xcccc0000,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,55),(0,56),(1,57),(0,58),(0,57),(1,58),(0,59),(0,51)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000,0xffffcccc],[(0,59),(0,52)]),
([0xcccc,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[(0,60),(0,14),(0,51),(0,61)]),
([0xcccc,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,51),(0,62)]),
([0x33330000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,61),(0,62)]),
([0xaaaaaaaa,0xcccccccc,0xf000f000,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,63),(0,64),(0,65)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xfff0fff0,0xffff0000],[(0,65)]),
([0xf000f0,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,66)]),
([0xaaaaaaaa,0xcccccccc,0xf0f00000,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,67),(1,68),(0,69)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000,0xfffff0f0],[(0,69)]),
([0xf0f0,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,70)]),
([0xff0000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(1,70)])
]
def g1_c3_L6 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(0,7),(1,4),(1,5),(0,6),(1,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(1,16),(0,17),(1,14),(1,15),(0,16),(1,17),(0,18),(0,19),(0,20),(0,21),(0,22),(0,23),(0,24),(0,25),(0,26),(1,26),(0,27),(0,28),(0,29),(1,30),(1,27),(1,28),(1,29),(0,30)])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c3_chk_3_0 : checkBlockP 32 jumps5 g1_c3goal 2 g1_c3_pow 3 g1_c3_L3 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c3_chk_3 : ∀ i < g1_c3_L3.size, checkNodeP 32 jumps5 g1_c3goal 2 g1_c3_pow 3 g1_c3_L3 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g1_c3_L3.size = 13 := by decide +kernel
  have hi' : i < 13 := hsz ▸ hi
  exact checkBlockP_at g1_c3_chk_3_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c3_chk_4_0 : checkBlockP 32 jumps5 g1_c3goal 2 g1_c3_pow 4 g1_c3_L4 g1_c3_L3 0 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c3_chk_4_1 : checkBlockP 32 jumps5 g1_c3goal 2 g1_c3_pow 4 g1_c3_L4 g1_c3_L3 40 31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c3_chk_4 : ∀ i < g1_c3_L4.size, checkNodeP 32 jumps5 g1_c3goal 2 g1_c3_pow 4 g1_c3_L4 g1_c3_L3 i = true := by
  intro i hi
  have hsz : g1_c3_L4.size = 71 := by decide +kernel
  have hi' : i < 71 := hsz ▸ hi
  by_cases h0 : i < 40
  · exact checkBlockP_at g1_c3_chk_4_0 i (by omega) (by omega)
  ·
    exact checkBlockP_at g1_c3_chk_4_1 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c3_chk_5_0 : checkBlockP 32 jumps5 g1_c3goal 2 g1_c3_pow 5 g1_c3_L5 g1_c3_L4 0 31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c3_chk_5 : ∀ i < g1_c3_L5.size, checkNodeP 32 jumps5 g1_c3goal 2 g1_c3_pow 5 g1_c3_L5 g1_c3_L4 i = true := by
  intro i hi
  have hsz : g1_c3_L5.size = 31 := by decide +kernel
  have hi' : i < 31 := hsz ▸ hi
  exact checkBlockP_at g1_c3_chk_5_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c3_chk_6_0 : checkBlockP 32 jumps5 g1_c3goal 2 g1_c3_pow 6 g1_c3_L6 g1_c3_L5 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c3_chk_6 : ∀ i < g1_c3_L6.size, checkNodeP 32 jumps5 g1_c3goal 2 g1_c3_pow 6 g1_c3_L6 g1_c3_L5 i = true := by
  intro i hi
  have hsz : g1_c3_L6.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g1_c3_chk_6_0 i (by omega) (by omega)
theorem g1_c3_L3_sound : ∀ i < g1_c3_L3.size, ¬ live (basicOps 32) g1_c3goal 3 (g1_c3_L3[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_c3_G_valid (fun j hj => by simp at hj) g1_c3_chk_3
theorem g1_c3_L4_sound : ∀ i < g1_c3_L4.size, ¬ live (basicOps 32) g1_c3goal 4 (g1_c3_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_c3_G_valid g1_c3_L3_sound g1_c3_chk_4
theorem g1_c3_L5_sound : ∀ i < g1_c3_L5.size, ¬ live (basicOps 32) g1_c3goal 5 (g1_c3_L5[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_c3_G_valid g1_c3_L4_sound g1_c3_chk_5
theorem g1_c3_L6_sound : ∀ i < g1_c3_L6.size, ¬ live (basicOps 32) g1_c3goal 6 (g1_c3_L6[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_c3_G_valid g1_c3_L5_sound g1_c3_chk_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c3_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g1_c3goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g1_c3_top_match : sameSet (rows5.map (actB 32 (g1_c3_pow[0]?.getD []))) (g1_c3_L6[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g1_c3_no_build : ¬ build (basicOps 32) g1_c3goal 6 rows5.toFinset :=
  no_build_of_top g1_c3_G_valid (by decide) g1_c3_sublists g1_c3_top_match (g1_c3_L6_sound 0 (by decide))
def g1_m3 : BitVec 64 := 0xffff0000ffff
def g1_st3 : List (BitVec 64) := [0xaaaa0000aaaa,0xcccc0000cccc,0xf0f00000f0f0,0xff000000ff00,0xffff00000000]
def g1_ix3 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_cspec_3 : g1_ix3.length = 32 ∧ (∀ idx ∈ g1_ix3, idx < 64) ∧ (∀ idx ∈ g1_ix3, g1_m3.getLsbD idx = true) ∧ projS 32 g1_ix3 g1goal = g1_c3goal ∧ g1_st3.all (fun w => rows5.contains (projS 32 g1_ix3 w)) = true := by decide +kernel
def g1_c4goal : BitVec 32 := 0xfefcfaf8
def g1_c4_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,2,1,3,4,6,5,7,16,18,17,19,20,22,21,23,8,10,9,11,12,14,13,15,24,26,25,27,28,30,29,31]]
def g1_c4_pow : Array (List ℕ) := g1_c4_idx.map (fun l => l.map (fun p => 2 ^ p))
def g1_c4_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c4_G_valid : (List.range 2).all (symValid 32 2 g1_c4_idx g1_c4_pow g1_c4_inv g1_c4goal) = true := by decide +kernel
def g1_c4_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c4_chk_4_0 : checkBlockP 32 jumps5 g1_c4goal 2 g1_c4_pow 4 g1_c4_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c4_chk_4 : ∀ i < g1_c4_L4.size, checkNodeP 32 jumps5 g1_c4goal 2 g1_c4_pow 4 g1_c4_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g1_c4_L4.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g1_c4_chk_4_0 i (by omega) (by omega)
theorem g1_c4_L4_sound : ∀ i < g1_c4_L4.size, ¬ live (basicOps 32) g1_c4goal 4 (g1_c4_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_c4_G_valid (fun j hj => by simp at hj) g1_c4_chk_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c4_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g1_c4goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g1_c4_top_match : sameSet (rows5.map (actB 32 (g1_c4_pow[0]?.getD []))) (g1_c4_L4[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g1_c4_no_build : ¬ build (basicOps 32) g1_c4goal 4 rows5.toFinset :=
  no_build_of_top g1_c4_G_valid (by decide) g1_c4_sublists g1_c4_top_match (g1_c4_L4_sound 0 (by decide))
def g1_m4 : BitVec 64 := 0xffff0000ffff0000
def g1_st4 : List (BitVec 64) := [0xaaaa0000aaaa0000,0xcccc0000cccc0000,0xf0f00000f0f00000,0xff000000ff000000,0xffff000000000000]
def g1_ix4 : List ℕ := [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_cspec_4 : g1_ix4.length = 32 ∧ (∀ idx ∈ g1_ix4, idx < 64) ∧ (∀ idx ∈ g1_ix4, g1_m4.getLsbD idx = true) ∧ projS 32 g1_ix4 g1goal = g1_c4goal ∧ g1_st4.all (fun w => rows5.contains (projS 32 g1_ix4 w)) = true := by decide +kernel
def g1_c5goal : BitVec 32 := 0xfaf8eaa8
def g1_c5_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,1,8,9,4,5,12,13,2,3,10,11,6,7,14,15,16,17,24,25,20,21,28,29,18,19,26,27,22,23,30,31]]
def g1_c5_pow : Array (List ℕ) := g1_c5_idx.map (fun l => l.map (fun p => 2 ^ p))
def g1_c5_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c5_G_valid : (List.range 2).all (symValid 32 2 g1_c5_idx g1_c5_pow g1_c5_inv g1_c5goal) = true := by decide +kernel
def g1_c5_L3 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0x55aa55aa,0xcccccccc,0xf0f0f0f0,0xffff0000],[]),
([0x5a5a5a5a,0xcccccccc,0xff00ff00,0xffff0000],[]),
([0xcccccccc,0xf0f0a0a0,0xfafafafa,0xff00ff00],[]),
([0xcccccccc,0xf0f0f0f0,0xfafaaaaa,0xff00ff00],[]),
([0x5555aaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xddddcccc,0xf0f0f0f0,0xff55ff00],[]),
([0xaaaaaaaa,0xf0f0f0f0,0xffccffcc,0xffffcc00],[]),
([0x33cc33cc,0xaaaaaaaa,0xf0f0f0f0,0xffff0000],[]),
([0xaaaaaaaa,0xf0f0f0f0,0xffcccccc,0xffffff00],[]),
([0xffff00,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0],[]),
([0xcccccccc,0xf0f0f0f0,0xfafaaaaa,0xfff0ff00],[]),
([0xc0ccccc,0xf0f0f0f0,0xfafaaaaa,0xff00ff00],[]),
([0xaaaaaaaa,0xf0f0f0f0,0xfcfccccc,0xfff0ff00],[]),
([0xf0ff0f0,0xaaaaaaaa,0xcccccccc,0xff00ff00],[])
]
def g1_c5_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf8f8f8f8,0xff00ff00,0xffff0000],[]),
([0x50f050f0,0xaaaaaaaa,0xcccccccc,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff88ff88,0xffff0000],[]),
([0x44cc44cc,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff8888],[]),
([0x55ff0000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xcc88cc88,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xee00ee,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff00aa],[]),
([0xaaaaaaaa,0xcccccccc,0xdddd0000,0xf0f0f0f0,0xff00ff00],[]),
([0xaa00aa,0x55005500,0xcccccccc,0xf0f0f0f0,0xffff0000],[(0,0)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xffa0ffa0,0xffff0000],[]),
([0x4c4c4c4c,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffa0a0],[]),
([0x5f5f0000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xa0a0a0a0,0xcccccccc,0xfafafafa,0xff00ff00,0xffff0000],[(0,1)]),
([0xcccccccc,0xf0f0f0f0,0xfafafafa,0xff00ff00,0xffffaaaa],[(0,2),(0,3)]),
([0xaaaaaaaa,0xc8c8c8c8,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xfa00fa,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xfafa0000,0xff00ff00],[(0,3)]),
([0xfafa,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0a0a],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xf5f50000,0xff00ff00],[]),
([0xa0a0a0a,0x50505050,0xcccccccc,0xff00ff00,0xffff0000],[(0,1)]),
([0xa0a0a0a,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffaaaa],[]),
([0x50500000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[(0,3)]),
([0x5050,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0x55550000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaa0000,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffaaaa],[(0,4)]),
([0x55550000,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffaaaa],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0a0a0,0xf0f0f0f0,0xff00ff00],[(0,3),(0,2)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffaaaa],[]),
([0xaaaa,0x55550000,0xcccccccc,0xf0f0f0f0,0xff00ff00],[(0,4)]),
([0x55550000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff55ff00],[(0,5)]),
([0x55550000,0x8888cccc,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00],[]),
([0xa0a0f0f0,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff55ff00,0xffff0000],[]),
([0x8888cccc,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xfcfc0000,0xff00ff00],[]),
([0xfcfc,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff0cff0c,0xffff0000],[]),
([0xaaaaaaaa,0xc0ccc0cc,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0c0c],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xf0ff0000,0xff00ff00],[]),
([0xf000f0,0xf000f00,0xaaaaaaaa,0xcccccccc,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff30ff30,0xffff0000],[]),
([0xaaaaaaaa,0xcc0ccc0c,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffcc00],[(0,6)]),
([0x33ff0000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xcc00cc00,0xf0f0f0f0,0xffccffcc,0xffff0000],[(0,7),(0,6)]),
([0xcc00cc,0x33003300,0xaaaaaaaa,0xf0f0f0f0,0xffff0000],[(0,7)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xffccff00,0xffff0000],[(1,8)]),
([0xcccccc,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccc0000,0xf0f0f0f0,0xff00ff00,0xffffcccc],[(1,8),(1,9)]),
([0xcccc,0x33330000,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00],[(1,9)]),
([0xcccccccc,0xf0f0f0f0,0xfafaaaaa,0xff00ff00],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xfafaaaaa,0xff00ff00],[]),
([0xcccccccc,0xf0f00000,0xf0f0f0f0,0xfafaaaaa,0xff00ff00],[(1,10),(0,11),(0,10),(1,11)]),
([0xa0aaaaa,0xcccccccc,0xf0f00000,0xf0f0f0f0,0xff00ff00],[(0,3)]),
([0xaaaaaaaa,0xcccccccc,0xf0f00000,0xf0f0f0f0,0xfff0ff00],[(0,10),(0,12)]),
([0xc0ccccc,0xaaaaaaaa,0xf0f00000,0xf0f0f0f0,0xff00ff00],[(0,11)]),
([0xf0f0,0xaaaaaaaa,0xcccccccc,0xf0f00000,0xff00ff00],[]),
([0xf0f0,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xcccccccc,0xf0f0f0f0,0xfafaaaaa,0xff00ff00,0xffff0000],[]),
([0xa0aaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xfff0ff00,0xffff0000],[]),
([0xc0ccccc,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f00000,0xff00ff00,0xfffff0f0],[(0,13)]),
([0xaaaaaaaa,0xaaaafafa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f00000,0xf0f0f0f0,0xff00ff00],[(0,3)]),
([0xf0f0,0xf0f0000,0xaaaaaaaa,0xcccccccc,0xff00ff00],[(0,13)])
]
def g1_c5_L5 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0x88888888,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,0),(1,1),(0,2),(1,3),(0,4),(1,5)]),
([0xaaaaaaaa,0xcccccccc,0xeeeeeeee,0xf0f0f0f0,0xff00ff00,0xffff0000],[(1,6),(0,7)]),
([0xaa00aa,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,8),(1,9),(0,10)]),
([0x44444444,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(1,10)]),
([0xa0a0a0a0,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(1,11),(0,12),(0,11),(1,12),(0,13),(0,14),(0,15)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xfafafafa,0xff00ff00,0xffff0000],[(0,15),(0,16),(0,17),(1,18),(1,17),(0,18),(0,19),(0,20)]),
([0xa0a0a0a,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,21),(0,22),(0,23),(0,24)]),
([0x50505050,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,25),(0,26),(0,23)]),
([0xaaaa0000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,27),(0,28)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffffaaaa],[(0,16),(0,24),(0,27),(0,29),(0,30),(0,26)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000,0xffffaaaa],[(0,28),(0,29)]),
([0xaaaa,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,31),(0,32)]),
([0x55550000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[(0,29),(0,31),(1,33),(0,34),(0,25),(0,35),(0,33),(1,34)]),
([0x55550000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(1,36),(0,37),(0,36),(1,37),(0,29),(0,32)]),
([0xaaaaaaaa,0xc0c0c0c0,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xfcfcfcfc,0xff00ff00,0xffff0000],[(0,38),(0,39)]),
([0xc0c0c0c,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,40),(1,41),(0,42),(1,43),(1,44)]),
([0xf000f0,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(1,45),(0,46),(0,44)]),
([0xaaaaaaaa,0xcc00cc00,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,47),(0,48),(0,49)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffccffcc,0xffff0000],[(0,49)]),
([0xcc00cc,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,50)]),
([0xaaaaaaaa,0xcccc0000,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,51),(1,52),(0,53)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000,0xffffcccc],[(0,53)]),
([0xcccc,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,54)]),
([0xff0000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(1,54)]),
([0xaaaaaaaa,0xcccccccc,0xf0f00000,0xf0f0f0f0,0xff00ff00],[(0,55),(0,56),(0,57),(0,58),(0,25),(1,59),(0,60),(0,61),(0,62),(0,59),(1,60)]),
([0xaaaaaaaa,0xcccccccc,0xf0f00000,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,63),(0,64),(1,65),(0,66),(0,65),(1,66),(0,67),(0,61)]),
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000,0xfffff0f0],[(0,67),(0,62)]),
([0xf0f0,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00],[(0,68),(0,26),(0,61),(0,69)]),
([0xf0f0,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,61),(0,70)]),
([0xf0f0000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,69),(0,70)])
]
def g1_c5_L6 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[(0,0),(0,1),(1,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(1,1),(0,2),(1,3),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(1,17),(0,18),(0,19),(0,20),(1,20),(0,21),(0,22),(0,23),(1,24),(1,14),(1,15),(0,17),(1,16),(0,25),(0,26),(0,27),(0,28),(0,29),(0,30),(1,21),(1,22),(1,23),(0,24)])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c5_chk_3_0 : checkBlockP 32 jumps5 g1_c5goal 2 g1_c5_pow 3 g1_c5_L3 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c5_chk_3 : ∀ i < g1_c5_L3.size, checkNodeP 32 jumps5 g1_c5goal 2 g1_c5_pow 3 g1_c5_L3 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g1_c5_L3.size = 14 := by decide +kernel
  have hi' : i < 14 := hsz ▸ hi
  exact checkBlockP_at g1_c5_chk_3_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c5_chk_4_0 : checkBlockP 32 jumps5 g1_c5goal 2 g1_c5_pow 4 g1_c5_L4 g1_c5_L3 0 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c5_chk_4_1 : checkBlockP 32 jumps5 g1_c5goal 2 g1_c5_pow 4 g1_c5_L4 g1_c5_L3 40 31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c5_chk_4 : ∀ i < g1_c5_L4.size, checkNodeP 32 jumps5 g1_c5goal 2 g1_c5_pow 4 g1_c5_L4 g1_c5_L3 i = true := by
  intro i hi
  have hsz : g1_c5_L4.size = 71 := by decide +kernel
  have hi' : i < 71 := hsz ▸ hi
  by_cases h0 : i < 40
  · exact checkBlockP_at g1_c5_chk_4_0 i (by omega) (by omega)
  ·
    exact checkBlockP_at g1_c5_chk_4_1 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c5_chk_5_0 : checkBlockP 32 jumps5 g1_c5goal 2 g1_c5_pow 5 g1_c5_L5 g1_c5_L4 0 31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c5_chk_5 : ∀ i < g1_c5_L5.size, checkNodeP 32 jumps5 g1_c5goal 2 g1_c5_pow 5 g1_c5_L5 g1_c5_L4 i = true := by
  intro i hi
  have hsz : g1_c5_L5.size = 31 := by decide +kernel
  have hi' : i < 31 := hsz ▸ hi
  exact checkBlockP_at g1_c5_chk_5_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c5_chk_6_0 : checkBlockP 32 jumps5 g1_c5goal 2 g1_c5_pow 6 g1_c5_L6 g1_c5_L5 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c5_chk_6 : ∀ i < g1_c5_L6.size, checkNodeP 32 jumps5 g1_c5goal 2 g1_c5_pow 6 g1_c5_L6 g1_c5_L5 i = true := by
  intro i hi
  have hsz : g1_c5_L6.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g1_c5_chk_6_0 i (by omega) (by omega)
theorem g1_c5_L3_sound : ∀ i < g1_c5_L3.size, ¬ live (basicOps 32) g1_c5goal 3 (g1_c5_L3[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_c5_G_valid (fun j hj => by simp at hj) g1_c5_chk_3
theorem g1_c5_L4_sound : ∀ i < g1_c5_L4.size, ¬ live (basicOps 32) g1_c5goal 4 (g1_c5_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_c5_G_valid g1_c5_L3_sound g1_c5_chk_4
theorem g1_c5_L5_sound : ∀ i < g1_c5_L5.size, ¬ live (basicOps 32) g1_c5goal 5 (g1_c5_L5[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_c5_G_valid g1_c5_L4_sound g1_c5_chk_5
theorem g1_c5_L6_sound : ∀ i < g1_c5_L6.size, ¬ live (basicOps 32) g1_c5goal 6 (g1_c5_L6[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_c5_G_valid g1_c5_L5_sound g1_c5_chk_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c5_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g1_c5goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g1_c5_top_match : sameSet (rows5.map (actB 32 (g1_c5_pow[0]?.getD []))) (g1_c5_L6[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g1_c5_no_build : ¬ build (basicOps 32) g1_c5goal 6 rows5.toFinset :=
  no_build_of_top g1_c5_G_valid (by decide) g1_c5_sublists g1_c5_top_match (g1_c5_L6_sound 0 (by decide))
def g1_m5 : BitVec 64 := 0xffffffff
def g1_st5 : List (BitVec 64) := [0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000]
def g1_ix5 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_cspec_5 : g1_ix5.length = 32 ∧ (∀ idx ∈ g1_ix5, idx < 64) ∧ (∀ idx ∈ g1_ix5, g1_m5.getLsbD idx = true) ∧ projS 32 g1_ix5 g1goal = g1_c5goal ∧ g1_st5.all (fun w => rows5.contains (projS 32 g1_ix5 w)) = true := by decide +kernel
def g1_c6goal : BitVec 32 := 0xfefceeec
def g1_c6_idx : Array (List ℕ) := Array.mk [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
[0,4,2,6,1,5,3,7,16,20,18,22,17,21,19,23,8,12,10,14,9,13,11,15,24,28,26,30,25,29,27,31]]
def g1_c6_pow : Array (List ℕ) := g1_c6_idx.map (fun l => l.map (fun p => 2 ^ p))
def g1_c6_inv : Array ℕ := Array.mk [0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c6_G_valid : (List.range 2).all (symValid 32 2 g1_c6_idx g1_c6_pow g1_c6_inv g1_c6goal) = true := by decide +kernel
def g1_c6_L4 : Array (List (BitVec 32) × List (ℕ × ℕ)) := Array.mk [
([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c6_chk_4_0 : checkBlockP 32 jumps5 g1_c6goal 2 g1_c6_pow 4 g1_c6_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c6_chk_4 : ∀ i < g1_c6_L4.size, checkNodeP 32 jumps5 g1_c6goal 2 g1_c6_pow 4 g1_c6_L4 (Array.mk [] : Array (List (BitVec 32) × List (ℕ × ℕ))) i = true := by
  intro i hi
  have hsz : g1_c6_L4.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockP_at g1_c6_chk_4_0 i (by omega) (by omega)
theorem g1_c6_L4_sound : ∀ i < g1_c6_L4.size, ¬ live (basicOps 32) g1_c6goal 4 (g1_c6_L4[i]?.getD ([], [])).1.toFinset :=
  level_sound_P (by decide) g1_c6_G_valid (fun j hj => by simp at hj) g1_c6_chk_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_c6_sublists : rows5.sublists.filter (fun ws => cover 32 jumps5 g1_c6goal ws) = [rows5] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g1_c6_top_match : sameSet (rows5.map (actB 32 (g1_c6_pow[0]?.getD []))) (g1_c6_L4[0]?.getD ([], [])).1 = true := by decide +kernel
theorem g1_c6_no_build : ¬ build (basicOps 32) g1_c6goal 4 rows5.toFinset :=
  no_build_of_top g1_c6_G_valid (by decide) g1_c6_sublists g1_c6_top_match (g1_c6_L4_sound 0 (by decide))
def g1_m6 : BitVec 64 := 0xffffffff00000000
def g1_st6 : List (BitVec 64) := [0xaaaaaaaa00000000,0xcccccccc00000000,0xf0f0f0f000000000,0xff00ff0000000000,0xffff000000000000]
def g1_ix6 : List ℕ := [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_cspec_6 : g1_ix6.length = 32 ∧ (∀ idx ∈ g1_ix6, idx < 64) ∧ (∀ idx ∈ g1_ix6, g1_m6.getLsbD idx = true) ∧ projS 32 g1_ix6 g1goal = g1_c6goal ∧ g1_st6.all (fun w => rows5.contains (projS 32 g1_ix6 w)) = true := by decide +kernel
def g1_cfMasks : Array (BitVec 64) := Array.mk [g1_m0,g1_m1,g1_m2,g1_m3,g1_m4,g1_m5,g1_m6]
def g1_cfB0s : Array ℕ := Array.mk [0,0,8,0,16,0,32]
def g1_cfStocks : Array (List (BitVec 64)) := Array.mk [g1_st0,g1_st1,g1_st2,g1_st3,g1_st4,g1_st5,g1_st6]
def g1_cfLBs : Array ℕ := Array.mk [5,5,5,7,5,7,5]
set_option maxRecDepth 100000 in
theorem g1_cof_sound (c fuel : ℕ) (hc : c < 7) (hist : List (BitVec 64 × BitVec 64 × BitVec 64)) (nxt : List (BitVec 64)) (hnd : nxt.Nodup) (hchk : checkCofClose64 (g1_cfLBs[c]?.getD 0) fuel (g1_cfMasks[c]?.getD 0) (g1_cfB0s[c]?.getD 0) (g1_cfStocks[c]?.getD []) hist nxt = true) : ¬ live (basicOps 64) g1goal fuel nxt.toFinset := by
  match c with
  | 0 => exact checkCofClose64_sound_aux g1goal 5 g1_ix0 g1_cspec_0.1 g1_cspec_0.2.1 g1_m0 g1_cspec_0.2.2.1 0 g1_st0 g1_c0goal (by decide) g1_cspec_0.2.2.2.1 g1_cspec_0.2.2.2.2 g1_c0_no_build fuel hist nxt hnd hchk
  | 1 => exact checkCofClose64_sound_aux g1goal 5 g1_ix1 g1_cspec_1.1 g1_cspec_1.2.1 g1_m1 g1_cspec_1.2.2.1 0 g1_st1 g1_c1goal (by decide) g1_cspec_1.2.2.2.1 g1_cspec_1.2.2.2.2 g1_c1_no_build fuel hist nxt hnd hchk
  | 2 => exact checkCofClose64_sound_aux g1goal 5 g1_ix2 g1_cspec_2.1 g1_cspec_2.2.1 g1_m2 g1_cspec_2.2.2.1 8 g1_st2 g1_c2goal (by decide) g1_cspec_2.2.2.2.1 g1_cspec_2.2.2.2.2 g1_c2_no_build fuel hist nxt hnd hchk
  | 3 => exact checkCofClose64_sound_aux g1goal 7 g1_ix3 g1_cspec_3.1 g1_cspec_3.2.1 g1_m3 g1_cspec_3.2.2.1 0 g1_st3 g1_c3goal (by decide) g1_cspec_3.2.2.2.1 g1_cspec_3.2.2.2.2 g1_c3_no_build fuel hist nxt hnd hchk
  | 4 => exact checkCofClose64_sound_aux g1goal 5 g1_ix4 g1_cspec_4.1 g1_cspec_4.2.1 g1_m4 g1_cspec_4.2.2.1 16 g1_st4 g1_c4goal (by decide) g1_cspec_4.2.2.2.1 g1_cspec_4.2.2.2.2 g1_c4_no_build fuel hist nxt hnd hchk
  | 5 => exact checkCofClose64_sound_aux g1goal 7 g1_ix5 g1_cspec_5.1 g1_cspec_5.2.1 g1_m5 g1_cspec_5.2.2.1 0 g1_st5 g1_c5goal (by decide) g1_cspec_5.2.2.2.1 g1_cspec_5.2.2.2.2 g1_c5_no_build fuel hist nxt hnd hchk
  | 6 => exact checkCofClose64_sound_aux g1goal 5 g1_ix6 g1_cspec_6.1 g1_cspec_6.2.1 g1_m6 g1_cspec_6.2.2.1 32 g1_st6 g1_c6goal (by decide) g1_cspec_6.2.2.2.1 g1_cspec_6.2.2.2.2 g1_c6_no_build fuel hist nxt hnd hchk
  | c + 7 => omega
def g1_v0 : BitVec 64 := 0x4444444444444444
def g1_v1 : BitVec 64 := 0xaaaaaaaaaaaaaaaa
def g1_v2 : BitVec 64 := 0xcccccccccccccccc
def g1_v3 : BitVec 64 := 0xf0f0f0f0f0f0f0f0
def g1_v4 : BitVec 64 := 0xff00ff00ff00ff00
def g1_v5 : BitVec 64 := 0xffff0000ffff0000
def g1_v6 : BitVec 64 := 0xffffffff00000000
def g1_v7 : BitVec 64 := 0x8888888888888888
def g1_v8 : BitVec 64 := 0xf8f8f8f8f8f8f8f8
def g1_v9 : BitVec 64 := 0xecececececececec
def g1_v10 : BitVec 64 := 0xa0a0a0a0a0a0a0a0
def g1_v11 : BitVec 64 := 0x4c4c4c4c4c4c4c4c
def g1_v12 : BitVec 64 := 0xff88ff88ff88ff88
def g1_v13 : BitVec 64 := 0x5f005f005f005f00
def g1_v14 : BitVec 64 := 0xffffffffa0a0a0a0
def g1_v15 : BitVec 64 := 0xffffffff88888888
def g1_v16 : BitVec 64 := 0xeeeeeeeeeeeeeeee
def g1_v17 : BitVec 64 := 0xcccccccc
def g1_v18 : BitVec 64 := 0xffffaaaaffffaaaa
def g1_v19 : BitVec 64 := 0xffffffffaaaaaaaa
def g1_v20 : BitVec 64 := 0xfafafafafafafafa
def g1_v21 : BitVec 64 := 0xfcfcfcfcfcfcfcfc
def g1_v22 : BitVec 64 := 0xc0c0c0c0c0c0c0c
def g1_v23 : BitVec 64 := 0xfff0fff0fff0fff0
def g1_v24 : BitVec 64 := 0xcc00cc00cc00cc
def g1_v25 : BitVec 64 := 0xc8c8c8c8c8c8c8c8
def g1_v26 : BitVec 64 := 0xfefefefefefefefe
def g1_v27 : BitVec 64 := 0xe0e0e0e0e0e0e0e
def g1_v28 : BitVec 64 := 0x404040404040404
def g1_v29 : BitVec 64 := 0xee00ee00ee00ee00
def g1_v30 : BitVec 64 := 0xee00ee00ee00ee
def g1_v31 : BitVec 64 := 0xeeeeeeee
def g1_v32 : BitVec 64 := 0xcececececececece
def g1_v33 : BitVec 64 := 0xa0a0a0a0a0a0a0a
def g1_v34 : BitVec 64 := 0xc4c4c4c4c4c4c4c4
def g1_v35 : BitVec 64 := 0x2222222222222222
def g1_v36 : BitVec 64 := 0xffffffff22222222
def g1_v37 : BitVec 64 := 0xffffffff0a0a0a0a
def g1_v38 : BitVec 64 := 0x5050505050505050
def g1_v39 : BitVec 64 := 0x4040404040404040
def g1_v40 : BitVec 64 := 0xdcdcdcdcdcdcdcdc
def g1_v41 : BitVec 64 := 0x8c8c8c8c8c8c8c8c
def g1_v42 : BitVec 64 := 0x44444444
def g1_v43 : BitVec 64 := 0xffccffccffccffcc
def g1_v44 : BitVec 64 := 0xfaf0faf0faf0faf0
def g1_v45 : BitVec 64 := 0xaa00aa00aa00aa00
def g1_v46 : BitVec 64 := 0xeecceecceecceecc
def g1_v47 : BitVec 64 := 0x44cc44cc44cc44cc
def g1_v48 : BitVec 64 := 0xffffffffaa00aa00
def g1_v49 : BitVec 64 := 0xffaaffaaffaaffaa
def g1_v50 : BitVec 64 := 0xf000f000f000f00
def g1_v51 : BitVec 64 := 0xcc88cc88cc88cc88
def g1_v52 : BitVec 64 := 0xf0a0f0a0f0a0f0a
def g1_v53 : BitVec 64 := 0xcceecceecceeccee
def g1_v54 : BitVec 64 := 0xaa00aa00aa00aa
def g1_v55 : BitVec 64 := 0xcc44cc44cc44cc44
def g1_v56 : BitVec 64 := 0xffffffff00aa00aa
def g1_v57 : BitVec 64 := 0x5500550055005500
def g1_v58 : BitVec 64 := 0xcc00cc00cc00cc00
def g1_v59 : BitVec 64 := 0xddccddccddccddcc
def g1_v60 : BitVec 64 := 0x88cc88cc88cc88cc
def g1_v61 : BitVec 64 := 0xc0c0c0c0c0c0c0c0
def g1_v62 : BitVec 64 := 0xcccccccc88888888
def g1_v63 : BitVec 64 := 0xf0f0a0a0f0f0a0a
def g1_v64 : BitVec 64 := 0xcccc8888cccc8888
def g1_v65 : BitVec 64 := 0xf0f0f0f0a0a0a0a
def g1_v66 : BitVec 64 := 0xff00aa00ff00aa00
def g1_v67 : BitVec 64 := 0xff00aa00ff00aa
def g1_v68 : BitVec 64 := 0xeaeaeaeaeaeaeaea
def g1_v69 : BitVec 64 := 0x5454545454545454
def g1_v70 : BitVec 64 := 0xfcfcfcfc
def g1_v71 : BitVec 64 := 0xaeaeaeaeaeaeaeae
def g1_v72 : BitVec 64 := 0xff0cff0cff0cff0c
def g1_v73 : BitVec 64 := 0xcf00cf00cf00cf00
def g1_v74 : BitVec 64 := 0x3030303030303030
def g1_v75 : BitVec 64 := 0xf300f300f300f300
def g1_v76 : BitVec 64 := 0xffffffff30303030
def g1_v77 : BitVec 64 := 0xffff0c0cffff0c0c
def g1_v78 : BitVec 64 := 0xeeaaeeaaeeaaeeaa
def g1_v79 : BitVec 64 := 0xfcccfcccfcccfccc
def g1_v80 : BitVec 64 := 0xf000f000f000f000
def g1_v81 : BitVec 64 := 0xccc0ccc0ccc0ccc
def g1_v82 : BitVec 64 := 0xfffffffff000f000
def g1_v83 : BitVec 64 := 0x5544554455445544
def g1_v84 : BitVec 64 := 0xccc0ccc0ccc0ccc0
def g1_v85 : BitVec 64 := 0xf0c0f0c0f0c0f0c
def g1_v86 : BitVec 64 := 0xffccffcc
def g1_v87 : BitVec 64 := 0xaaeeaaeeaaeeaaee
def g1_v88 : BitVec 64 := 0xccfcccfcccfcccfc
def g1_v89 : BitVec 64 := 0xf000f000f000f0
def g1_v90 : BitVec 64 := 0xcc0ccc0ccc0ccc0c
def g1_v91 : BitVec 64 := 0x3300330033003300
def g1_v92 : BitVec 64 := 0xafaaafaaafaaafaa
def g1_v93 : BitVec 64 := 0xcfcccfcccfcccfcc
def g1_v94 : BitVec 64 := 0xc0ccc0ccc0ccc0cc
def g1_v95 : BitVec 64 := 0xffffffff33003300
def g1_v96 : BitVec 64 := 0xaaaaaaaaeeeeeeee
def g1_v97 : BitVec 64 := 0xaaaaaaaa22222222
def g1_v98 : BitVec 64 := 0xf0f0f0f0fcfcfcfc
def g1_v99 : BitVec 64 := 0xf0f0f0f030303030
def g1_v100 : BitVec 64 := 0xff00ff00ffccffcc
def g1_v101 : BitVec 64 := 0xff00ff0033003300
def g1_v102 : BitVec 64 := 0xf0f00000f0f0
def g1_v103 : BitVec 64 := 0xecececec
def g1_v104 : BitVec 64 := 0x4c4c4c4c
def g1_v105 : BitVec 64 := 0x7070707070707070
def g1_v106 : BitVec 64 := 0xffa0ffa0ffa0ffa0
def g1_v107 : BitVec 64 := 0x7700770077007700
def g1_v108 : BitVec 64 := 0xcccccccc80808080
def g1_v109 : BitVec 64 := 0xffff8888ffff8888
def g1_v110 : BitVec 64 := 0xffffa0a0ffffa0a0
def g1_v111 : BitVec 64 := 0x5a5a5a5a5a5a5a5a
def g1_v112 : BitVec 64 := 0x8888f8f88888f8f8
def g1_v113 : BitVec 64 := 0xff30ff30ff30ff30
def g1_v114 : BitVec 64 := 0xeeeeeeee22222222
def g1_v115 : BitVec 64 := 0xfa00fa00fa00fa00
def g1_v116 : BitVec 64 := 0xfa00fa00fa00fa
def g1_v117 : BitVec 64 := 0xfafa0000fafa
def g1_v118 : BitVec 64 := 0xffff0a0affff0a0a
def g1_v119 : BitVec 64 := 0xcccccccc08080808
def g1_v120 : BitVec 64 := 0xffff2222ffff2222
def g1_v121 : BitVec 64 := 0x6666666666666666
def g1_v122 : BitVec 64 := 0xdddddddd88888888
def g1_v123 : BitVec 64 := 0xf0f0a0a0f0f0a0a0
def g1_v124 : BitVec 64 := 0xa0a0a0acececece
def g1_v125 : BitVec 64 := 0xa0afafa0a0afafa
def g1_v126 : BitVec 64 := 0xb0b0b0b0b0b0b0b0
def g1_v127 : BitVec 64 := 0xeecceecc
def g1_v128 : BitVec 64 := 0x44cc44cc
def g1_v129 : BitVec 64 := 0x50f050f050f050f0
def g1_v130 : BitVec 64 := 0xcccccccc88008800
def g1_v131 : BitVec 64 := 0xffffaa00ffffaa00
def g1_v132 : BitVec 64 := 0x55aa55aa55aa55aa
def g1_v133 : BitVec 64 := 0xaaccaaccaaccaacc
def g1_v134 : BitVec 64 := 0xaa00aa00eecceecc
def g1_v135 : BitVec 64 := 0xccaaccaaccaaccaa
def g1_v136 : BitVec 64 := 0xcccccccc00880088
def g1_v137 : BitVec 64 := 0xffff00aaffff00aa
def g1_v138 : BitVec 64 := 0xaa00aacceeccee
def g1_v139 : BitVec 64 := 0xfcfca8a8fcfca8a8
def g1_v140 : BitVec 64 := 0xcfcfcfcf8a8a8a8a
def g1_v141 : BitVec 64 := 0xffccffccaa88aa88
def g1_v142 : BitVec 64 := 0xccffccff88aa88aa
def g1_v143 : BitVec 64 := 0xfcfcfcfcf8f8f8f8
def g1_v144 : BitVec 64 := 0xc0c4c4c0c0c4c4c
def g1_v145 : BitVec 64 := 0xffccffccff88ff88
def g1_v146 : BitVec 64 := 0xf005f000f005f00
def g1_v147 : BitVec 64 := 0xffffccccffff8888
def g1_v148 : BitVec 64 := 0xfffffffff0f0a0a0
def g1_v149 : BitVec 64 := 0xfff0fff0aaa0aaa
def g1_v150 : BitVec 64 := 0xffff0f00ffff0f00
def g1_v151 : BitVec 64 := 0xffccff88ffccff88
def g1_v152 : BitVec 64 := 0xf000f005f005f00
def g1_v153 : BitVec 64 := 0xf0f0f0f0a0a0a0a0
def g1_v154 : BitVec 64 := 0xffff0f0fffff0a0a
def g1_v155 : BitVec 64 := 0x3c3c3c3c3c3c3c3c
def g1_v156 : BitVec 64 := 0xfcfc0c0cfcfc0c0c
def g1_v157 : BitVec 64 := 0xfcfc0000fcfc
def g1_v158 : BitVec 64 := 0xaaaaaaaafefefefe
def g1_v159 : BitVec 64 := 0x5555040455550404
def g1_v160 : BitVec 64 := 0xc0cfcfc0c0cfcfc
def g1_v161 : BitVec 64 := 0xfaaafaaafaaafaaa
def g1_v162 : BitVec 64 := 0x5555440055554400
def g1_v163 : BitVec 64 := 0xffffcc00ffffcc00
def g1_v164 : BitVec 64 := 0xccccccccc000c000
def g1_v165 : BitVec 64 := 0xff00ff00ff00ff0
def g1_v166 : BitVec 64 := 0xfcc0fcc0fcc0fcc
def g1_v167 : BitVec 64 := 0xcc00fcf0cc00fcf0
def g1_v168 : BitVec 64 := 0xffccffcc33003300
def g1_v169 : BitVec 64 := 0xfff00000fff0
def g1_v170 : BitVec 64 := 0xaaaaaaaaffeeffee
def g1_v171 : BitVec 64 := 0x5555050055550500
def g1_v172 : BitVec 64 := 0xf00fff00f00fff0
def g1_v173 : BitVec 64 := 0xaa00aa00ee00ee00
def g1_v174 : BitVec 64 := 0xaa00aa00ee00ee
def g1_v175 : BitVec 64 := 0xaaaafafaaaaafafa
def g1_v176 : BitVec 64 := 0xffffaaaaffff2222
def g1_v177 : BitVec 64 := 0xf0f00000fcfc
def g1_v178 : BitVec 64 := 0xfff0fff0ff30ff30
def g1_v179 : BitVec 64 := 0xf000f00cf00cf00
def g1_v180 : BitVec 64 := 0xa0a5a5a0a0a5a5a
def g1_v181 : BitVec 64 := 0xfff0aaa0fff0aaa0
def g1_v182 : BitVec 64 := 0xfff0ffa0fff0ffa0
def g1_v183 : BitVec 64 := 0x3333333322222222
def g1_v184 : BitVec 64 := 0x5a005a005a005a00
def g1_v185 : BitVec 64 := 0x5a005a005a005a
def g1_v186 : BitVec 64 := 0x66666666
def g1_v187 : BitVec 64 := 0x505000005050
def g1_v188 : BitVec 64 := 0xeeeeeeeeeaaaeaaa
def g1_v189 : BitVec 64 := 0x33cc33cc33cc33cc
def g1_v190 : BitVec 64 := 0xfafaeaaafafaeaaa
def g1_v191 : BitVec 64 := 0xf0f0c000f0f0c000
def g1_L3 : Array W6Node := Array.mk [
([g1_v2,g1_v161,g1_v181,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v80,g1_v3,g1_v4),(g1_v23,g1_v3,g1_v4),(g1_v181,g1_v23,g1_v18),(g1_v161,g1_v1,g1_v80)],[],[]),
([g1_v2,g1_v190,g1_v23,g1_v6],[(g1_v58,g1_v2,g1_v4),(g1_v163,g1_v58,g1_v5),(g1_v23,g1_v3,g1_v4),(g1_v191,g1_v3,g1_v163),(g1_v190,g1_v1,g1_v191)],[],[])
]
def g1_L4 : Array W6Node := Array.mk [
([g1_v17,g1_v121,g1_v3,g1_v4,g1_v5],[(g1_v7,g1_v1,g1_v2),(g1_v16,g1_v1,g1_v2),(g1_v121,g1_v7,g1_v16),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v180,g1_v2,g1_v3,g1_v4,g1_v6],[(g1_v10,g1_v1,g1_v3),(g1_v102,g1_v3,g1_v5),(g1_v175,g1_v102,g1_v1),(g1_v180,g1_v10,g1_v175)],[],[]),
([g1_v17,g1_v111,g1_v2,g1_v4,g1_v5],[(g1_v10,g1_v1,g1_v3),(g1_v17,g1_v2,g1_v6),(g1_v20,g1_v1,g1_v3),(g1_v111,g1_v10,g1_v20)],[],[]),
([g1_v2,g1_v29,g1_v3,g1_v18,g1_v19],[(g1_v16,g1_v1,g1_v2),(g1_v18,g1_v1,g1_v5),(g1_v19,g1_v1,g1_v6),(g1_v29,g1_v16,g1_v4)],[],[]),
([g1_v2,g1_v20,g1_v139,g1_v4,g1_v6],[(g1_v20,g1_v1,g1_v3),(g1_v18,g1_v1,g1_v5),(g1_v21,g1_v3,g1_v2),(g1_v139,g1_v21,g1_v18)],[],[]),
([g1_v2,g1_v20,g1_v113,g1_v18,g1_v6],[(g1_v20,g1_v1,g1_v3),(g1_v18,g1_v1,g1_v5),(g1_v74,g1_v3,g1_v2),(g1_v113,g1_v74,g1_v4)],[],[]),
([g1_v2,g1_v20,g1_v4,g1_v181,g1_v6],[(g1_v20,g1_v1,g1_v3),(g1_v18,g1_v1,g1_v5),(g1_v23,g1_v3,g1_v4),(g1_v181,g1_v23,g1_v18)],[],[]),
([g1_v16,g1_v143,g1_v4,g1_v5,g1_v19],[(g1_v16,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6),(g1_v62,g1_v2,g1_v19),(g1_v143,g1_v62,g1_v3)],[],[]),
([g1_v2,g1_v20,g1_v182,g1_v18,g1_v6],[(g1_v20,g1_v1,g1_v3),(g1_v18,g1_v1,g1_v5),(g1_v123,g1_v3,g1_v18),(g1_v182,g1_v123,g1_v4)],[],[]),
([g1_v62,g1_v16,g1_v3,g1_v4,g1_v5],[(g1_v16,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6),(g1_v183,g1_v2,g1_v19),(g1_v62,g1_v183,g1_v19)],[],[]),
([g1_v17,g1_v2,g1_v123,g1_v20,g1_v4],[(g1_v20,g1_v1,g1_v3),(g1_v18,g1_v1,g1_v5),(g1_v17,g1_v2,g1_v6),(g1_v123,g1_v3,g1_v18)],[],[]),
([g1_v1,g1_v62,g1_v29,g1_v3,g1_v5],[(g1_v16,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6),(g1_v62,g1_v2,g1_v19),(g1_v29,g1_v16,g1_v4)],[],[]),
([g1_v184,g1_v111,g1_v2,g1_v5,g1_v6],[(g1_v33,g1_v1,g1_v3),(g1_v38,g1_v1,g1_v3),(g1_v111,g1_v33,g1_v38),(g1_v184,g1_v111,g1_v4)],[],[]),
([g1_v185,g1_v111,g1_v2,g1_v5,g1_v6],[(g1_v33,g1_v1,g1_v3),(g1_v38,g1_v1,g1_v3),(g1_v111,g1_v33,g1_v38),(g1_v185,g1_v111,g1_v4)],[],[]),
([g1_v186,g1_v121,g1_v3,g1_v4,g1_v5],[(g1_v35,g1_v1,g1_v2),(g1_v0,g1_v1,g1_v2),(g1_v121,g1_v35,g1_v0),(g1_v186,g1_v121,g1_v6)],[],[]),
([g1_v180,g1_v38,g1_v2,g1_v4,g1_v6],[(g1_v33,g1_v1,g1_v3),(g1_v38,g1_v1,g1_v3),(g1_v187,g1_v38,g1_v5),(g1_v180,g1_v187,g1_v33)],[],[]),
([g1_v17,g1_v132,g1_v2,g1_v3,g1_v5],[(g1_v45,g1_v1,g1_v4),(g1_v49,g1_v1,g1_v4),(g1_v132,g1_v45,g1_v49),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v1,g1_v62,g1_v73,g1_v3,g1_v5],[(g1_v19,g1_v1,g1_v6),(g1_v74,g1_v2,g1_v3),(g1_v73,g1_v74,g1_v4),(g1_v62,g1_v2,g1_v19)],[],[]),
([g1_v2,g1_v161,g1_v23,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v80,g1_v3,g1_v4),(g1_v161,g1_v1,g1_v80),(g1_v23,g1_v3,g1_v4)],[],[]),
([g1_v1,g1_v62,g1_v3,g1_v4,g1_v163],[(g1_v19,g1_v1,g1_v6),(g1_v58,g1_v2,g1_v4),(g1_v163,g1_v58,g1_v5),(g1_v62,g1_v2,g1_v19)],[],[]),
([g1_v165,g1_v1,g1_v2,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v80,g1_v3,g1_v4),(g1_v23,g1_v3,g1_v4),(g1_v165,g1_v80,g1_v23)],[],[]),
([g1_v1,g1_v58,g1_v3,g1_v141,g1_v5],[(g1_v19,g1_v1,g1_v6),(g1_v58,g1_v2,g1_v4),(g1_v43,g1_v2,g1_v4),(g1_v141,g1_v43,g1_v19)],[],[(1,0)]),
([g1_v1,g1_v2,g1_v143,g1_v145,g1_v5],[(g1_v19,g1_v1,g1_v6),(g1_v62,g1_v2,g1_v19),(g1_v143,g1_v62,g1_v3),(g1_v145,g1_v62,g1_v4)],[],[]),
([g1_v1,g1_v2,g1_v143,g1_v4,g1_v147],[(g1_v19,g1_v1,g1_v6),(g1_v62,g1_v2,g1_v19),(g1_v143,g1_v62,g1_v3),(g1_v147,g1_v62,g1_v5)],[],[]),
([g1_v144,g1_v123,g1_v20,g1_v4,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v123,g1_v3,g1_v18),(g1_v144,g1_v123,g1_v2),(g1_v20,g1_v1,g1_v3)],[],[]),
([g1_v146,g1_v2,g1_v123,g1_v20,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v123,g1_v3,g1_v18),(g1_v146,g1_v123,g1_v4),(g1_v20,g1_v1,g1_v3)],[],[]),
([g1_v165,g1_v1,g1_v2,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v80,g1_v3,g1_v4),(g1_v23,g1_v3,g1_v4),(g1_v165,g1_v80,g1_v23)],[],[]),
([g1_v1,g1_v164,g1_v3,g1_v43,g1_v5],[(g1_v80,g1_v3,g1_v4),(g1_v82,g1_v80,g1_v6),(g1_v43,g1_v2,g1_v4),(g1_v164,g1_v2,g1_v82)],[],[(1,1)]),
([g1_v2,g1_v188,g1_v3,g1_v4,g1_v5],[(g1_v80,g1_v3,g1_v4),(g1_v82,g1_v80,g1_v6),(g1_v164,g1_v2,g1_v82),(g1_v188,g1_v1,g1_v164)],[],[(1,1)]),
([g1_v17,g1_v189,g1_v1,g1_v3,g1_v5],[(g1_v58,g1_v2,g1_v4),(g1_v43,g1_v2,g1_v4),(g1_v17,g1_v2,g1_v6),(g1_v189,g1_v58,g1_v43)],[],[])
]
def g1_L5 : Array W6Node := Array.mk [
([g1_v17,g1_v1,g1_v2,g1_v8,g1_v4,g1_v5],[(g1_v7,g1_v1,g1_v2),(g1_v8,g1_v7,g1_v3),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v103,g1_v1,g1_v9,g1_v3,g1_v4,g1_v5],[(g1_v10,g1_v1,g1_v3),(g1_v9,g1_v10,g1_v2),(g1_v103,g1_v9,g1_v6)],[],[]),
([g1_v17,g1_v1,g1_v9,g1_v3,g1_v4,g1_v5],[(g1_v10,g1_v1,g1_v3),(g1_v9,g1_v10,g1_v2),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v104,g1_v11,g1_v1,g1_v3,g1_v4,g1_v5],[(g1_v10,g1_v1,g1_v3),(g1_v11,g1_v10,g1_v2),(g1_v104,g1_v11,g1_v6)],[],[]),
([g1_v17,g1_v105,g1_v1,g1_v2,g1_v4,g1_v5],[(g1_v7,g1_v1,g1_v2),(g1_v105,g1_v7,g1_v3),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v17,g1_v11,g1_v1,g1_v3,g1_v4,g1_v5],[(g1_v10,g1_v1,g1_v3),(g1_v11,g1_v10,g1_v2),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v12,g1_v5],[(g1_v7,g1_v1,g1_v2),(g1_v12,g1_v7,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v106,g1_v5],[(g1_v10,g1_v1,g1_v3),(g1_v106,g1_v10,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v17,g1_v13,g1_v1,g1_v2,g1_v3,g1_v5],[(g1_v10,g1_v1,g1_v3),(g1_v13,g1_v10,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v17,g1_v107,g1_v1,g1_v2,g1_v3,g1_v5],[(g1_v7,g1_v1,g1_v2),(g1_v107,g1_v7,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v1,g1_v108,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v10,g1_v1,g1_v3),(g1_v14,g1_v10,g1_v6),(g1_v108,g1_v2,g1_v14)],[5],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v109],[(g1_v7,g1_v1,g1_v2),(g1_v109,g1_v7,g1_v5),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v2,g1_v16,g1_v3,g1_v4,g1_v5,g1_v15],[(g1_v7,g1_v1,g1_v2),(g1_v15,g1_v7,g1_v6),(g1_v16,g1_v1,g1_v2)],[],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v110],[(g1_v10,g1_v1,g1_v3),(g1_v110,g1_v10,g1_v5),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v111,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v10,g1_v1,g1_v3),(g1_v20,g1_v1,g1_v3),(g1_v111,g1_v10,g1_v20)],[3],[(1,0)]),
([g1_v7,g1_v96,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v7,g1_v1,g1_v2),(g1_v17,g1_v2,g1_v6),(g1_v96,g1_v17,g1_v1)],[],[(1,1)]),
([g1_v112,g1_v1,g1_v2,g1_v3,g1_v4,g1_v6],[(g1_v7,g1_v1,g1_v2),(g1_v102,g1_v3,g1_v5),(g1_v112,g1_v102,g1_v7)],[],[]),
([g1_v17,g1_v10,g1_v2,g1_v20,g1_v4,g1_v5],[(g1_v10,g1_v1,g1_v3),(g1_v17,g1_v2,g1_v6),(g1_v20,g1_v1,g1_v3)],[],[(0,2)]),
([g1_v42,g1_v2,g1_v16,g1_v3,g1_v4,g1_v5],[(g1_v16,g1_v1,g1_v2),(g1_v0,g1_v1,g1_v2),(g1_v42,g1_v0,g1_v6)],[5],[]),
([g1_v2,g1_v16,g1_v3,g1_v4,g1_v18,g1_v19],[(g1_v16,g1_v1,g1_v2),(g1_v18,g1_v1,g1_v5),(g1_v19,g1_v1,g1_v6)],[5],[(0,3)]),
([g1_v1,g1_v2,g1_v29,g1_v3,g1_v18,g1_v6],[(g1_v16,g1_v1,g1_v2),(g1_v18,g1_v1,g1_v5),(g1_v29,g1_v16,g1_v4)],[],[(0,3)]),
([g1_v30,g1_v1,g1_v2,g1_v3,g1_v18,g1_v6],[(g1_v16,g1_v1,g1_v2),(g1_v18,g1_v1,g1_v5),(g1_v30,g1_v16,g1_v4)],[],[]),
([g1_v31,g1_v1,g1_v2,g1_v3,g1_v4,g1_v18],[(g1_v16,g1_v1,g1_v2),(g1_v18,g1_v1,g1_v5),(g1_v31,g1_v16,g1_v6)],[],[]),
([g1_v2,g1_v20,g1_v21,g1_v4,g1_v18,g1_v6],[(g1_v20,g1_v1,g1_v3),(g1_v18,g1_v1,g1_v5),(g1_v21,g1_v3,g1_v2)],[],[(0,4)]),
([g1_v22,g1_v16,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v16,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6),(g1_v22,g1_v2,g1_v3)],[],[(1,5)]),
([g1_v2,g1_v20,g1_v4,g1_v23,g1_v18,g1_v6],[(g1_v20,g1_v1,g1_v3),(g1_v18,g1_v1,g1_v5),(g1_v23,g1_v3,g1_v4)],[],[(0,6)]),
([g1_v24,g1_v16,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v16,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6),(g1_v24,g1_v2,g1_v4)],[],[]),
([g1_v62,g1_v2,g1_v16,g1_v3,g1_v4,g1_v5],[(g1_v16,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6),(g1_v62,g1_v2,g1_v19)],[],[(1,1)]),
([g1_v62,g1_v16,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v16,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6),(g1_v62,g1_v2,g1_v19)],[],[(0,7),(1,8)]),
([g1_v63,g1_v2,g1_v20,g1_v4,g1_v18,g1_v6],[(g1_v20,g1_v1,g1_v3),(g1_v18,g1_v1,g1_v5),(g1_v63,g1_v3,g1_v18)],[],[(1,9)]),
([g1_v2,g1_v29,g1_v16,g1_v3,g1_v5,g1_v19],[(g1_v16,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6),(g1_v29,g1_v16,g1_v4)],[5],[]),
([g1_v30,g1_v2,g1_v16,g1_v3,g1_v5,g1_v19],[(g1_v16,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6),(g1_v30,g1_v16,g1_v4)],[5],[]),
([g1_v17,g1_v2,g1_v3,g1_v20,g1_v4,g1_v18],[(g1_v20,g1_v1,g1_v3),(g1_v18,g1_v1,g1_v5),(g1_v17,g1_v2,g1_v6)],[3],[(0,10)]),
([g1_v1,g1_v62,g1_v16,g1_v3,g1_v4,g1_v5],[(g1_v16,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6),(g1_v62,g1_v2,g1_v19)],[],[(0,11)]),
([g1_v1,g1_v2,g1_v29,g1_v3,g1_v5,g1_v19],[(g1_v16,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6),(g1_v29,g1_v16,g1_v4)],[],[(0,3),(0,11)]),
([g1_v30,g1_v1,g1_v2,g1_v3,g1_v5,g1_v19],[(g1_v16,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6),(g1_v30,g1_v16,g1_v4)],[],[]),
([g1_v1,g1_v2,g1_v20,g1_v113,g1_v5,g1_v6],[(g1_v20,g1_v1,g1_v3),(g1_v74,g1_v3,g1_v2),(g1_v113,g1_v74,g1_v4)],[],[(0,5)]),
([g1_v1,g1_v2,g1_v114,g1_v3,g1_v4,g1_v5],[(g1_v16,g1_v1,g1_v2),(g1_v17,g1_v2,g1_v6),(g1_v114,g1_v17,g1_v16)],[5],[]),
([g1_v17,g1_v1,g1_v2,g1_v29,g1_v3,g1_v5],[(g1_v16,g1_v1,g1_v2),(g1_v17,g1_v2,g1_v6),(g1_v29,g1_v16,g1_v4)],[],[]),
([g1_v17,g1_v30,g1_v1,g1_v2,g1_v3,g1_v5],[(g1_v16,g1_v1,g1_v2),(g1_v17,g1_v2,g1_v6),(g1_v30,g1_v16,g1_v4)],[],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v115,g1_v5],[(g1_v20,g1_v1,g1_v3),(g1_v115,g1_v20,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v31,g1_v1,g1_v2,g1_v29,g1_v3,g1_v5],[(g1_v16,g1_v1,g1_v2),(g1_v29,g1_v16,g1_v4),(g1_v31,g1_v16,g1_v6)],[],[]),
([g1_v17,g1_v116,g1_v1,g1_v2,g1_v3,g1_v5],[(g1_v20,g1_v1,g1_v3),(g1_v116,g1_v20,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v31,g1_v30,g1_v1,g1_v2,g1_v3,g1_v5],[(g1_v16,g1_v1,g1_v2),(g1_v30,g1_v16,g1_v4),(g1_v31,g1_v16,g1_v6)],[],[]),
([g1_v17,g1_v117,g1_v1,g1_v2,g1_v3,g1_v4],[(g1_v20,g1_v1,g1_v3),(g1_v117,g1_v20,g1_v5),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v2,g1_v16,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v35,g1_v1,g1_v2),(g1_v16,g1_v35,g1_v2),(g1_v19,g1_v1,g1_v6)],[5],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v118],[(g1_v33,g1_v1,g1_v3),(g1_v118,g1_v33,g1_v5),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v1,g1_v119,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v33,g1_v1,g1_v3),(g1_v37,g1_v33,g1_v6),(g1_v119,g1_v2,g1_v37)],[5],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v120],[(g1_v35,g1_v1,g1_v2),(g1_v120,g1_v35,g1_v5),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v111,g1_v2,g1_v4,g1_v5,g1_v6],[(g1_v33,g1_v1,g1_v3),(g1_v38,g1_v1,g1_v3),(g1_v111,g1_v33,g1_v38)],[3,5],[(0,12),(0,13),(1,14),(0,2)]),
([g1_v0,g1_v121,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v35,g1_v1,g1_v2),(g1_v0,g1_v1,g1_v2),(g1_v121,g1_v35,g1_v0)],[],[]),
([g1_v42,g1_v35,g1_v0,g1_v3,g1_v4,g1_v5],[(g1_v35,g1_v1,g1_v2),(g1_v0,g1_v1,g1_v2),(g1_v42,g1_v0,g1_v6)],[],[(1,15)]),
([g1_v17,g1_v33,g1_v38,g1_v2,g1_v4,g1_v5],[(g1_v33,g1_v1,g1_v3),(g1_v38,g1_v1,g1_v3),(g1_v17,g1_v2,g1_v6)],[],[(0,2)]),
([g1_v42,g1_v35,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v35,g1_v1,g1_v2),(g1_v0,g1_v1,g1_v2),(g1_v42,g1_v0,g1_v6)],[],[(1,1)]),
([g1_v17,g1_v35,g1_v0,g1_v3,g1_v4,g1_v5],[(g1_v35,g1_v1,g1_v2),(g1_v0,g1_v1,g1_v2),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v2,g1_v122,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v35,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6),(g1_v122,g1_v35,g1_v19)],[],[]),
([g1_v17,g1_v33,g1_v2,g1_v3,g1_v4,g1_v18],[(g1_v33,g1_v1,g1_v3),(g1_v18,g1_v1,g1_v5),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v33,g1_v2,g1_v123,g1_v3,g1_v4,g1_v6],[(g1_v33,g1_v1,g1_v3),(g1_v18,g1_v1,g1_v5),(g1_v123,g1_v3,g1_v18)],[3],[(1,9)]),
([g1_v124,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v33,g1_v1,g1_v3),(g1_v17,g1_v2,g1_v6),(g1_v124,g1_v17,g1_v33)],[],[]),
([g1_v125,g1_v1,g1_v2,g1_v3,g1_v4,g1_v6],[(g1_v33,g1_v1,g1_v3),(g1_v102,g1_v3,g1_v5),(g1_v125,g1_v102,g1_v33)],[],[]),
([g1_v22,g1_v1,g1_v126,g1_v4,g1_v5,g1_v6],[(g1_v0,g1_v1,g1_v2),(g1_v126,g1_v0,g1_v3),(g1_v22,g1_v3,g1_v2)],[],[]),
([g1_v1,g1_v96,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v0,g1_v1,g1_v2),(g1_v42,g1_v0,g1_v6),(g1_v96,g1_v42,g1_v1)],[],[]),
([g1_v1,g1_v62,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v0,g1_v1,g1_v2),(g1_v42,g1_v0,g1_v6),(g1_v62,g1_v42,g1_v2)],[5],[]),
([g1_v42,g1_v1,g1_v2,g1_v3,g1_v4,g1_v18],[(g1_v0,g1_v1,g1_v2),(g1_v42,g1_v0,g1_v6),(g1_v18,g1_v1,g1_v5)],[],[]),
([g1_v42,g1_v102,g1_v1,g1_v2,g1_v3,g1_v4],[(g1_v0,g1_v1,g1_v2),(g1_v42,g1_v0,g1_v6),(g1_v102,g1_v3,g1_v5)],[],[]),
([g1_v0,g1_v96,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v0,g1_v1,g1_v2),(g1_v42,g1_v0,g1_v6),(g1_v96,g1_v42,g1_v1)],[],[]),
([g1_v0,g1_v1,g1_v62,g1_v3,g1_v4,g1_v5],[(g1_v0,g1_v1,g1_v2),(g1_v42,g1_v0,g1_v6),(g1_v62,g1_v42,g1_v2)],[],[]),
([g1_v0,g1_v1,g1_v3,g1_v72,g1_v5,g1_v6],[(g1_v0,g1_v1,g1_v2),(g1_v22,g1_v2,g1_v3),(g1_v72,g1_v22,g1_v4)],[],[]),
([g1_v24,g1_v1,g1_v2,g1_v44,g1_v5,g1_v6],[(g1_v45,g1_v1,g1_v4),(g1_v44,g1_v45,g1_v3),(g1_v24,g1_v2,g1_v4)],[],[]),
([g1_v17,g1_v1,g1_v2,g1_v44,g1_v4,g1_v5],[(g1_v45,g1_v1,g1_v4),(g1_v44,g1_v45,g1_v3),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v24,g1_v1,g1_v46,g1_v3,g1_v5,g1_v6],[(g1_v45,g1_v1,g1_v4),(g1_v46,g1_v45,g1_v2),(g1_v24,g1_v46,g1_v4)],[],[]),
([g1_v127,g1_v1,g1_v46,g1_v3,g1_v4,g1_v5],[(g1_v45,g1_v1,g1_v4),(g1_v46,g1_v45,g1_v2),(g1_v127,g1_v46,g1_v6)],[],[]),
([g1_v17,g1_v1,g1_v46,g1_v3,g1_v4,g1_v5],[(g1_v45,g1_v1,g1_v4),(g1_v46,g1_v45,g1_v2),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v128,g1_v47,g1_v1,g1_v3,g1_v4,g1_v5],[(g1_v45,g1_v1,g1_v4),(g1_v47,g1_v45,g1_v2),(g1_v128,g1_v47,g1_v6)],[],[]),
([g1_v17,g1_v129,g1_v1,g1_v2,g1_v4,g1_v5],[(g1_v45,g1_v1,g1_v4),(g1_v129,g1_v45,g1_v3),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v17,g1_v47,g1_v1,g1_v3,g1_v4,g1_v5],[(g1_v45,g1_v1,g1_v4),(g1_v47,g1_v45,g1_v2),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v1,g1_v130,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v45,g1_v1,g1_v4),(g1_v48,g1_v45,g1_v6),(g1_v130,g1_v2,g1_v48)],[5],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v131],[(g1_v45,g1_v1,g1_v4),(g1_v131,g1_v45,g1_v5),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v132,g1_v2,g1_v3,g1_v5,g1_v6],[(g1_v45,g1_v1,g1_v4),(g1_v49,g1_v1,g1_v4),(g1_v132,g1_v45,g1_v49)],[3,5],[(0,16),(1,16)]),
([g1_v17,g1_v45,g1_v2,g1_v3,g1_v49,g1_v5],[(g1_v45,g1_v1,g1_v4),(g1_v49,g1_v1,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[(0,16)]),
([g1_v1,g1_v133,g1_v2,g1_v3,g1_v5,g1_v6],[(g1_v45,g1_v1,g1_v4),(g1_v24,g1_v2,g1_v4),(g1_v133,g1_v24,g1_v45)],[],[]),
([g1_v134,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v45,g1_v1,g1_v4),(g1_v17,g1_v2,g1_v6),(g1_v134,g1_v17,g1_v45)],[],[]),
([g1_v1,g1_v135,g1_v2,g1_v3,g1_v5,g1_v6],[(g1_v49,g1_v1,g1_v4),(g1_v91,g1_v2,g1_v4),(g1_v135,g1_v91,g1_v49)],[],[]),
([g1_v1,g1_v136,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v54,g1_v1,g1_v4),(g1_v56,g1_v54,g1_v6),(g1_v136,g1_v2,g1_v56)],[5],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v137],[(g1_v54,g1_v1,g1_v4),(g1_v137,g1_v54,g1_v5),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v17,g1_v54,g1_v57,g1_v2,g1_v3,g1_v5],[(g1_v54,g1_v1,g1_v4),(g1_v57,g1_v1,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[(0,16)]),
([g1_v54,g1_v1,g1_v2,g1_v3,g1_v5,g1_v82],[(g1_v54,g1_v1,g1_v4),(g1_v80,g1_v3,g1_v4),(g1_v82,g1_v80,g1_v6)],[],[]),
([g1_v138,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v54,g1_v1,g1_v4),(g1_v17,g1_v2,g1_v6),(g1_v138,g1_v17,g1_v54)],[],[]),
([g1_v57,g1_v2,g1_v3,g1_v4,g1_v18,g1_v19],[(g1_v57,g1_v1,g1_v4),(g1_v19,g1_v1,g1_v6),(g1_v18,g1_v1,g1_v5)],[],[]),
([g1_v1,g1_v62,g1_v2,g1_v3,g1_v4,g1_v18],[(g1_v19,g1_v1,g1_v6),(g1_v18,g1_v1,g1_v5),(g1_v62,g1_v2,g1_v19)],[5],[]),
([g1_v2,g1_v68,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v61,g1_v2,g1_v3),(g1_v68,g1_v1,g1_v61)],[],[]),
([g1_v1,g1_v61,g1_v62,g1_v3,g1_v4,g1_v5],[(g1_v19,g1_v1,g1_v6),(g1_v61,g1_v2,g1_v3),(g1_v62,g1_v2,g1_v19)],[],[]),
([g1_v70,g1_v1,g1_v2,g1_v3,g1_v4,g1_v18],[(g1_v18,g1_v1,g1_v5),(g1_v21,g1_v3,g1_v2),(g1_v70,g1_v21,g1_v6)],[],[]),
([g1_v1,g1_v2,g1_v3,g1_v139,g1_v4,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v21,g1_v3,g1_v2),(g1_v139,g1_v21,g1_v18)],[],[(0,4)]),
([g1_v71,g1_v2,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v22,g1_v2,g1_v3),(g1_v71,g1_v22,g1_v1)],[],[]),
([g1_v1,g1_v2,g1_v3,g1_v72,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v22,g1_v2,g1_v3),(g1_v72,g1_v22,g1_v4)],[],[(1,5)]),
([g1_v1,g1_v2,g1_v73,g1_v3,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v74,g1_v3,g1_v2),(g1_v73,g1_v74,g1_v4)],[],[]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v77,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v22,g1_v2,g1_v3),(g1_v77,g1_v22,g1_v5)],[],[]),
([g1_v22,g1_v74,g1_v1,g1_v4,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v22,g1_v2,g1_v3),(g1_v74,g1_v2,g1_v3)],[],[]),
([g1_v1,g1_v2,g1_v3,g1_v72,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v22,g1_v3,g1_v2),(g1_v72,g1_v22,g1_v4)],[],[]),
([g1_v1,g1_v2,g1_v73,g1_v3,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v74,g1_v2,g1_v3),(g1_v73,g1_v74,g1_v4)],[],[(0,17)]),
([g1_v1,g1_v2,g1_v140,g1_v3,g1_v4,g1_v5],[(g1_v19,g1_v1,g1_v6),(g1_v74,g1_v2,g1_v3),(g1_v140,g1_v74,g1_v19)],[],[]),
([g1_v22,g1_v1,g1_v2,g1_v123,g1_v4,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v22,g1_v3,g1_v2),(g1_v123,g1_v3,g1_v18)],[],[(1,17)]),
([g1_v2,g1_v78,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v58,g1_v2,g1_v4),(g1_v78,g1_v1,g1_v58)],[],[(1,18)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v18,g1_v82],[(g1_v18,g1_v1,g1_v5),(g1_v80,g1_v3,g1_v4),(g1_v82,g1_v80,g1_v6)],[],[(1,19)]),
([g1_v1,g1_v58,g1_v3,g1_v43,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v58,g1_v2,g1_v4),(g1_v43,g1_v2,g1_v4)],[],[(1,18),(1,20),(0,21)]),
([g1_v1,g1_v58,g1_v62,g1_v3,g1_v4,g1_v5],[(g1_v19,g1_v1,g1_v6),(g1_v58,g1_v2,g1_v4),(g1_v62,g1_v2,g1_v19)],[],[(0,19)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v141,g1_v5],[(g1_v19,g1_v1,g1_v6),(g1_v43,g1_v2,g1_v4),(g1_v141,g1_v43,g1_v19)],[],[(0,21)]),
([g1_v87,g1_v2,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v24,g1_v2,g1_v4),(g1_v87,g1_v24,g1_v1)],[],[]),
([g1_v24,g1_v91,g1_v1,g1_v3,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v24,g1_v2,g1_v4),(g1_v91,g1_v2,g1_v4)],[],[(1,20)]),
([g1_v1,g1_v2,g1_v142,g1_v3,g1_v4,g1_v5],[(g1_v19,g1_v1,g1_v6),(g1_v91,g1_v2,g1_v4),(g1_v142,g1_v91,g1_v19)],[],[]),
([g1_v50,g1_v1,g1_v2,g1_v123,g1_v4,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v50,g1_v3,g1_v4),(g1_v123,g1_v3,g1_v18)],[],[]),
([g1_v1,g1_v62,g1_v2,g1_v143,g1_v4,g1_v5],[(g1_v19,g1_v1,g1_v6),(g1_v62,g1_v2,g1_v19),(g1_v143,g1_v62,g1_v3)],[5],[(0,22),(0,23)]),
([g1_v144,g1_v1,g1_v123,g1_v3,g1_v4,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v123,g1_v3,g1_v18),(g1_v144,g1_v123,g1_v2)],[3],[(0,24)]),
([g1_v1,g1_v62,g1_v2,g1_v3,g1_v145,g1_v5],[(g1_v19,g1_v1,g1_v6),(g1_v62,g1_v2,g1_v19),(g1_v145,g1_v62,g1_v4)],[5],[(0,22)]),
([g1_v146,g1_v1,g1_v2,g1_v123,g1_v3,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v123,g1_v3,g1_v18),(g1_v146,g1_v123,g1_v4)],[3],[(0,25)]),
([g1_v1,g1_v62,g1_v2,g1_v3,g1_v4,g1_v147],[(g1_v19,g1_v1,g1_v6),(g1_v62,g1_v2,g1_v19),(g1_v147,g1_v62,g1_v5)],[5],[(0,23)]),
([g1_v17,g1_v1,g1_v2,g1_v123,g1_v3,g1_v4],[(g1_v18,g1_v1,g1_v5),(g1_v123,g1_v3,g1_v18),(g1_v17,g1_v2,g1_v6)],[3],[(0,10)]),
([g1_v1,g1_v2,g1_v143,g1_v4,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v62,g1_v2,g1_v19),(g1_v143,g1_v62,g1_v3)],[],[(0,7)]),
([g1_v144,g1_v1,g1_v3,g1_v4,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v123,g1_v3,g1_v18),(g1_v144,g1_v123,g1_v2)],[],[]),
([g1_v1,g1_v2,g1_v3,g1_v145,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v62,g1_v2,g1_v19),(g1_v145,g1_v62,g1_v4)],[],[(1,8)]),
([g1_v146,g1_v1,g1_v2,g1_v3,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v123,g1_v3,g1_v18),(g1_v146,g1_v123,g1_v4)],[],[]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v18,g1_v148],[(g1_v18,g1_v1,g1_v5),(g1_v123,g1_v3,g1_v18),(g1_v148,g1_v123,g1_v6)],[],[]),
([g1_v149,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v19,g1_v1,g1_v6),(g1_v80,g1_v3,g1_v4),(g1_v149,g1_v80,g1_v19)],[],[]),
([g1_v1,g1_v58,g1_v3,g1_v43,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v58,g1_v2,g1_v4),(g1_v43,g1_v2,g1_v4)],[],[(1,26)]),
([g1_v83,g1_v2,g1_v3,g1_v4,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v43,g1_v2,g1_v4),(g1_v83,g1_v1,g1_v43)],[],[]),
([g1_v86,g1_v1,g1_v2,g1_v3,g1_v4,g1_v18],[(g1_v18,g1_v1,g1_v5),(g1_v43,g1_v2,g1_v4),(g1_v86,g1_v43,g1_v6)],[],[]),
([g1_v24,g1_v91,g1_v1,g1_v3,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v24,g1_v2,g1_v4),(g1_v91,g1_v2,g1_v4)],[],[(1,26)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v150,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v50,g1_v3,g1_v4),(g1_v150,g1_v50,g1_v5)],[],[]),
([g1_v1,g1_v96,g1_v2,g1_v3,g1_v4,g1_v18],[(g1_v18,g1_v1,g1_v5),(g1_v17,g1_v2,g1_v6),(g1_v96,g1_v17,g1_v1)],[],[]),
([g1_v1,g1_v2,g1_v3,g1_v151,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v64,g1_v2,g1_v18),(g1_v151,g1_v64,g1_v4)],[],[]),
([g1_v152,g1_v1,g1_v2,g1_v3,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v153,g1_v3,g1_v19),(g1_v152,g1_v153,g1_v4)],[],[]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v154,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v65,g1_v3,g1_v19),(g1_v154,g1_v65,g1_v5)],[],[]),
([g1_v22,g1_v74,g1_v1,g1_v4,g1_v5,g1_v6],[(g1_v61,g1_v2,g1_v3),(g1_v22,g1_v61,g1_v2),(g1_v74,g1_v61,g1_v3)],[],[]),
([g1_v155,g1_v1,g1_v2,g1_v4,g1_v5,g1_v6],[(g1_v61,g1_v2,g1_v3),(g1_v21,g1_v2,g1_v3),(g1_v155,g1_v61,g1_v21)],[],[]),
([g1_v1,g1_v2,g1_v3,g1_v156,g1_v4,g1_v6],[(g1_v21,g1_v3,g1_v2),(g1_v102,g1_v3,g1_v5),(g1_v156,g1_v102,g1_v21)],[],[]),
([g1_v17,g1_v157,g1_v1,g1_v2,g1_v3,g1_v4],[(g1_v21,g1_v2,g1_v3),(g1_v17,g1_v2,g1_v6),(g1_v157,g1_v21,g1_v5)],[],[]),
([g1_v1,g1_v158,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v21,g1_v3,g1_v2),(g1_v70,g1_v21,g1_v6),(g1_v158,g1_v70,g1_v1)],[],[]),
([g1_v70,g1_v157,g1_v1,g1_v2,g1_v3,g1_v4],[(g1_v21,g1_v3,g1_v2),(g1_v70,g1_v21,g1_v6),(g1_v157,g1_v21,g1_v5)],[],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v72,g1_v5],[(g1_v22,g1_v2,g1_v3),(g1_v72,g1_v22,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v113,g1_v5],[(g1_v74,g1_v3,g1_v2),(g1_v113,g1_v74,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v1,g1_v2,g1_v3,g1_v72,g1_v77,g1_v6],[(g1_v22,g1_v2,g1_v3),(g1_v72,g1_v22,g1_v4),(g1_v77,g1_v22,g1_v5)],[],[]),
([g1_v22,g1_v74,g1_v1,g1_v72,g1_v5,g1_v6],[(g1_v22,g1_v2,g1_v3),(g1_v72,g1_v22,g1_v4),(g1_v74,g1_v2,g1_v3)],[],[]),
([g1_v17,g1_v1,g1_v2,g1_v73,g1_v3,g1_v5],[(g1_v74,g1_v3,g1_v2),(g1_v73,g1_v74,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v75,g1_v5],[(g1_v22,g1_v2,g1_v3),(g1_v75,g1_v22,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v1,g1_v2,g1_v73,g1_v3,g1_v5,g1_v76],[(g1_v74,g1_v3,g1_v2),(g1_v73,g1_v74,g1_v4),(g1_v76,g1_v74,g1_v6)],[],[]),
([g1_v22,g1_v74,g1_v1,g1_v73,g1_v5,g1_v6],[(g1_v74,g1_v3,g1_v2),(g1_v73,g1_v74,g1_v4),(g1_v22,g1_v3,g1_v2)],[],[]),
([g1_v159,g1_v1,g1_v2,g1_v3,g1_v4,g1_v6],[(g1_v22,g1_v2,g1_v3),(g1_v77,g1_v22,g1_v5),(g1_v159,g1_v1,g1_v77)],[],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v77],[(g1_v22,g1_v2,g1_v3),(g1_v77,g1_v22,g1_v5),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v22,g1_v74,g1_v1,g1_v4,g1_v5,g1_v76],[(g1_v74,g1_v3,g1_v2),(g1_v76,g1_v74,g1_v6),(g1_v22,g1_v3,g1_v2)],[],[]),
([g1_v22,g1_v155,g1_v1,g1_v4,g1_v5,g1_v6],[(g1_v22,g1_v2,g1_v3),(g1_v74,g1_v2,g1_v3),(g1_v155,g1_v22,g1_v74)],[],[]),
([g1_v17,g1_v22,g1_v74,g1_v1,g1_v4,g1_v5],[(g1_v22,g1_v2,g1_v3),(g1_v74,g1_v2,g1_v3),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v160,g1_v1,g1_v2,g1_v3,g1_v4,g1_v6],[(g1_v22,g1_v2,g1_v3),(g1_v102,g1_v3,g1_v5),(g1_v160,g1_v102,g1_v22)],[],[]),
([g1_v1,g1_v2,g1_v161,g1_v23,g1_v5,g1_v6],[(g1_v80,g1_v3,g1_v4),(g1_v161,g1_v1,g1_v80),(g1_v23,g1_v3,g1_v4)],[],[]),
([g1_v162,g1_v1,g1_v2,g1_v3,g1_v4,g1_v6],[(g1_v58,g1_v2,g1_v4),(g1_v163,g1_v58,g1_v5),(g1_v162,g1_v1,g1_v163)],[],[]),
([g1_v1,g1_v2,g1_v3,g1_v43,g1_v5,g1_v82],[(g1_v80,g1_v3,g1_v4),(g1_v82,g1_v80,g1_v6),(g1_v43,g1_v2,g1_v4)],[],[(0,27)]),
([g1_v1,g1_v164,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v80,g1_v3,g1_v4),(g1_v82,g1_v80,g1_v6),(g1_v164,g1_v2,g1_v82)],[],[(0,28),(0,27)]),
([g1_v1,g1_v2,g1_v3,g1_v43,g1_v163,g1_v6],[(g1_v58,g1_v2,g1_v4),(g1_v163,g1_v58,g1_v5),(g1_v43,g1_v2,g1_v4)],[5],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v163],[(g1_v58,g1_v2,g1_v4),(g1_v163,g1_v58,g1_v5),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v165,g1_v1,g1_v2,g1_v5,g1_v6],[(g1_v80,g1_v3,g1_v4),(g1_v23,g1_v3,g1_v4),(g1_v165,g1_v80,g1_v23)],[],[]),
([g1_v17,g1_v1,g1_v2,g1_v80,g1_v23,g1_v5],[(g1_v80,g1_v3,g1_v4),(g1_v23,g1_v3,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v165,g1_v1,g1_v2,g1_v3,g1_v5,g1_v6],[(g1_v80,g1_v3,g1_v4),(g1_v23,g1_v3,g1_v4),(g1_v165,g1_v80,g1_v23)],[],[]),
([g1_v17,g1_v1,g1_v58,g1_v3,g1_v43,g1_v5],[(g1_v58,g1_v2,g1_v4),(g1_v43,g1_v2,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[(0,29)]),
([g1_v166,g1_v1,g1_v2,g1_v3,g1_v5,g1_v6],[(g1_v80,g1_v3,g1_v4),(g1_v43,g1_v2,g1_v4),(g1_v166,g1_v80,g1_v43)],[],[]),
([g1_v1,g1_v167,g1_v2,g1_v3,g1_v4,g1_v6],[(g1_v58,g1_v2,g1_v4),(g1_v102,g1_v3,g1_v5),(g1_v167,g1_v102,g1_v58)],[],[]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v168,g1_v5],[(g1_v43,g1_v2,g1_v4),(g1_v17,g1_v2,g1_v6),(g1_v168,g1_v17,g1_v43)],[],[]),
([g1_v17,g1_v169,g1_v1,g1_v2,g1_v3,g1_v4],[(g1_v23,g1_v3,g1_v4),(g1_v17,g1_v2,g1_v6),(g1_v169,g1_v23,g1_v5)],[],[]),
([g1_v1,g1_v170,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v43,g1_v2,g1_v4),(g1_v86,g1_v43,g1_v6),(g1_v170,g1_v86,g1_v1)],[],[]),
([g1_v17,g1_v89,g1_v50,g1_v1,g1_v2,g1_v5],[(g1_v89,g1_v3,g1_v4),(g1_v50,g1_v3,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v17,g1_v24,g1_v91,g1_v1,g1_v3,g1_v5],[(g1_v24,g1_v2,g1_v4),(g1_v91,g1_v2,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[(0,29)]),
([g1_v171,g1_v1,g1_v2,g1_v3,g1_v4,g1_v6],[(g1_v50,g1_v3,g1_v4),(g1_v150,g1_v50,g1_v5),(g1_v171,g1_v1,g1_v150)],[],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v150],[(g1_v50,g1_v3,g1_v4),(g1_v150,g1_v50,g1_v5),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v172,g1_v1,g1_v2,g1_v3,g1_v4,g1_v6],[(g1_v50,g1_v3,g1_v4),(g1_v102,g1_v3,g1_v5),(g1_v172,g1_v102,g1_v50)],[],[]),
([g1_v173,g1_v1,g1_v96,g1_v2,g1_v3,g1_v5],[(g1_v17,g1_v2,g1_v6),(g1_v96,g1_v17,g1_v1),(g1_v173,g1_v96,g1_v4)],[],[]),
([g1_v174,g1_v1,g1_v96,g1_v2,g1_v3,g1_v5],[(g1_v17,g1_v2,g1_v6),(g1_v96,g1_v17,g1_v1),(g1_v174,g1_v96,g1_v4)],[],[]),
([g1_v17,g1_v1,g1_v175,g1_v2,g1_v3,g1_v4],[(g1_v102,g1_v3,g1_v5),(g1_v175,g1_v102,g1_v1),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v17,g1_v173,g1_v1,g1_v2,g1_v3,g1_v5],[(g1_v17,g1_v2,g1_v6),(g1_v96,g1_v17,g1_v1),(g1_v173,g1_v96,g1_v4)],[],[]),
([g1_v17,g1_v174,g1_v1,g1_v2,g1_v3,g1_v5],[(g1_v17,g1_v2,g1_v6),(g1_v96,g1_v17,g1_v1),(g1_v174,g1_v96,g1_v4)],[],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v176],[(g1_v17,g1_v2,g1_v6),(g1_v97,g1_v17,g1_v1),(g1_v176,g1_v97,g1_v5)],[],[]),
([g1_v17,g1_v177,g1_v1,g1_v2,g1_v3,g1_v4],[(g1_v17,g1_v2,g1_v6),(g1_v98,g1_v17,g1_v3),(g1_v177,g1_v98,g1_v5)],[],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v178,g1_v5],[(g1_v17,g1_v2,g1_v6),(g1_v99,g1_v17,g1_v3),(g1_v178,g1_v99,g1_v4)],[],[]),
([g1_v17,g1_v179,g1_v1,g1_v2,g1_v3,g1_v5],[(g1_v17,g1_v2,g1_v6),(g1_v99,g1_v17,g1_v3),(g1_v179,g1_v99,g1_v4)],[],[])
]
def g1_L6 : Array W6Node := Array.mk [
([g1_v0,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v7,g1_v1,g1_v2),(g1_v0,g1_v7,g1_v2)],[0,5,6],[]),
([g1_v1,g1_v2,g1_v8,g1_v4,g1_v5,g1_v6],[(g1_v7,g1_v1,g1_v2),(g1_v8,g1_v7,g1_v3)],[0,3,5],[(0,0),(1,1)]),
([g1_v1,g1_v2,g1_v9,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v10,g1_v1,g1_v3),(g1_v9,g1_v10,g1_v2)],[5,6],[(0,2)]),
([g1_v11,g1_v1,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v10,g1_v1,g1_v3),(g1_v11,g1_v10,g1_v2)],[0,3,5],[(0,3),(1,4)]),
([g1_v11,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v10,g1_v1,g1_v3),(g1_v11,g1_v10,g1_v2)],[5,6],[(0,5)]),
([g1_v1,g1_v2,g1_v3,g1_v12,g1_v5,g1_v6],[(g1_v7,g1_v1,g1_v2),(g1_v12,g1_v7,g1_v4)],[0,3,5],[(0,6),(1,7)]),
([g1_v13,g1_v1,g1_v2,g1_v3,g1_v5,g1_v6],[(g1_v10,g1_v1,g1_v3),(g1_v13,g1_v10,g1_v4)],[0,3,5],[(0,8),(1,9)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v14],[(g1_v10,g1_v1,g1_v3),(g1_v14,g1_v10,g1_v6)],[0,3,6],[(0,10),(1,11)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v15],[(g1_v7,g1_v1,g1_v2),(g1_v15,g1_v7,g1_v6)],[0,3,5,6],[(0,12),(1,13)]),
([g1_v7,g1_v2,g1_v16,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v7,g1_v1,g1_v2),(g1_v16,g1_v1,g1_v2)],[],[(1,14),(0,12)]),
([g1_v17,g1_v7,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v7,g1_v1,g1_v2),(g1_v17,g1_v2,g1_v6)],[3,5,6],[(0,15),(0,0),(0,4),(0,6),(0,9),(0,11)]),
([g1_v17,g1_v10,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v10,g1_v1,g1_v3),(g1_v17,g1_v2,g1_v6)],[3,6],[(1,16),(0,2),(0,5),(0,7),(0,8),(0,13),(0,17)]),
([g1_v0,g1_v2,g1_v16,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v16,g1_v1,g1_v2),(g1_v0,g1_v1,g1_v2)],[0],[(0,18)]),
([g1_v1,g1_v2,g1_v16,g1_v3,g1_v4,g1_v18,g1_v6],[(g1_v16,g1_v1,g1_v2),(g1_v18,g1_v1,g1_v5)],[5],[(0,19),(0,20),(0,21),(0,22)]),
([g1_v2,g1_v16,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v16,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6)],[0,3,5],[(1,23),(0,24),(1,25),(0,26),(0,27),(0,28),(0,18),(1,29),(0,30),(0,31),(1,32)]),
([g1_v1,g1_v2,g1_v16,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v16,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6)],[0,3,5,6],[(0,19),(0,33),(0,34),(0,35)]),
([g1_v1,g1_v2,g1_v20,g1_v21,g1_v4,g1_v5,g1_v6],[(g1_v20,g1_v1,g1_v3),(g1_v21,g1_v3,g1_v2)],[0],[(0,23)]),
([g1_v22,g1_v1,g1_v16,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v16,g1_v1,g1_v2),(g1_v22,g1_v2,g1_v3)],[],[(1,36),(0,24)]),
([g1_v1,g1_v2,g1_v20,g1_v4,g1_v23,g1_v5,g1_v6],[(g1_v20,g1_v1,g1_v3),(g1_v23,g1_v3,g1_v4)],[0],[(0,25)]),
([g1_v24,g1_v1,g1_v16,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v16,g1_v1,g1_v2),(g1_v24,g1_v2,g1_v4)],[1],[(0,26)]),
([g1_v17,g1_v1,g1_v2,g1_v16,g1_v3,g1_v4,g1_v5],[(g1_v16,g1_v1,g1_v2),(g1_v17,g1_v2,g1_v6)],[],[(0,18),(0,37),(0,38),(0,39)]),
([g1_v1,g1_v25,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v20,g1_v1,g1_v3),(g1_v25,g1_v20,g1_v2)],[0,5],[]),
([g1_v1,g1_v2,g1_v3,g1_v26,g1_v4,g1_v5,g1_v6],[(g1_v16,g1_v1,g1_v2),(g1_v26,g1_v16,g1_v3)],[1,2,3,4,5,6],[]),
([g1_v27,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v16,g1_v1,g1_v2),(g1_v27,g1_v16,g1_v3)],[3,4],[]),
([g1_v28,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v20,g1_v1,g1_v3),(g1_v28,g1_v20,g1_v2)],[1,2,3,4],[]),
([g1_v1,g1_v2,g1_v29,g1_v3,g1_v5,g1_v6],[(g1_v16,g1_v1,g1_v2),(g1_v29,g1_v16,g1_v4)],[1,3,5],[(0,20),(0,34),(0,38),(1,40)]),
([g1_v1,g1_v2,g1_v29,g1_v16,g1_v3,g1_v5,g1_v6],[(g1_v16,g1_v1,g1_v2),(g1_v29,g1_v16,g1_v4)],[2,5],[(0,30),(0,41)]),
([g1_v30,g1_v1,g1_v2,g1_v3,g1_v5,g1_v6],[(g1_v16,g1_v1,g1_v2),(g1_v30,g1_v16,g1_v4)],[3,5],[(0,21),(0,35),(0,39),(1,42)]),
([g1_v30,g1_v1,g1_v2,g1_v16,g1_v3,g1_v5,g1_v6],[(g1_v16,g1_v1,g1_v2),(g1_v30,g1_v16,g1_v4)],[1,5],[(0,31),(0,43)]),
([g1_v31,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v16,g1_v1,g1_v2),(g1_v31,g1_v16,g1_v6)],[3,5,6],[(0,22),(1,44)]),
([g1_v31,g1_v1,g1_v2,g1_v16,g1_v3,g1_v4,g1_v5],[(g1_v16,g1_v1,g1_v2),(g1_v31,g1_v16,g1_v6)],[5],[(0,18),(0,41),(0,43)]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v20,g1_v4,g1_v5],[(g1_v20,g1_v1,g1_v3),(g1_v17,g1_v2,g1_v6)],[3],[(0,17),(0,32),(0,40),(0,42),(0,44)]),
([g1_v1,g1_v2,g1_v32,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v33,g1_v1,g1_v3),(g1_v32,g1_v33,g1_v2)],[1,2,5,6],[]),
([g1_v1,g1_v34,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v33,g1_v1,g1_v3),(g1_v34,g1_v33,g1_v2)],[5,6],[]),
([g1_v1,g1_v2,g1_v16,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v35,g1_v1,g1_v2),(g1_v16,g1_v35,g1_v2)],[1,2,5,6],[(0,45)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v36],[(g1_v35,g1_v1,g1_v2),(g1_v36,g1_v35,g1_v6)],[0,3,5],[(1,46)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v37],[(g1_v33,g1_v1,g1_v3),(g1_v37,g1_v33,g1_v6)],[0,3,6],[(0,47),(1,48)]),
([g1_v33,g1_v38,g1_v2,g1_v4,g1_v5,g1_v6],[(g1_v33,g1_v1,g1_v3),(g1_v38,g1_v1,g1_v3)],[0,3,5],[(0,49),(1,50),(1,51),(0,52)]),
([g1_v33,g1_v38,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v33,g1_v1,g1_v3),(g1_v38,g1_v1,g1_v3)],[3],[(0,14),(1,53),(1,54)]),
([g1_v33,g1_v2,g1_v3,g1_v4,g1_v18,g1_v6],[(g1_v33,g1_v1,g1_v3),(g1_v18,g1_v1,g1_v5)],[0,5],[(1,45),(1,55),(0,56),(0,57),(1,53)]),
([g1_v17,g1_v33,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v33,g1_v1,g1_v3),(g1_v17,g1_v2,g1_v6)],[3,6],[(0,58),(0,46),(0,52),(0,56)]),
([g1_v17,g1_v35,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v35,g1_v1,g1_v2),(g1_v17,g1_v2,g1_v6)],[3],[(1,59),(0,53),(0,48),(0,54)]),
([g1_v39,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v0,g1_v1,g1_v2),(g1_v39,g1_v0,g1_v3)],[],[]),
([g1_v1,g1_v2,g1_v40,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v38,g1_v1,g1_v3),(g1_v40,g1_v38,g1_v2)],[3,4,5,6],[]),
([g1_v41,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v38,g1_v1,g1_v3),(g1_v41,g1_v38,g1_v2)],[0,1,2,3,4],[(1,60)]),
([g1_v42,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v0,g1_v1,g1_v2),(g1_v42,g1_v0,g1_v6)],[3,6],[(0,61),(0,62),(0,18),(0,53),(0,63),(0,64)]),
([g1_v42,g1_v0,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v0,g1_v1,g1_v2),(g1_v42,g1_v0,g1_v6)],[5],[(0,65),(0,66),(0,18),(0,51)]),
([g1_v0,g1_v1,g1_v2,g1_v3,g1_v4,g1_v18,g1_v6],[(g1_v0,g1_v1,g1_v2),(g1_v18,g1_v1,g1_v5)],[0,5],[(0,63)]),
([g1_v0,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v0,g1_v1,g1_v2),(g1_v19,g1_v1,g1_v6)],[0,5],[(0,45),(0,66)]),
([g1_v0,g1_v1,g1_v3,g1_v21,g1_v4,g1_v5,g1_v6],[(g1_v0,g1_v1,g1_v2),(g1_v21,g1_v2,g1_v3)],[],[]),
([g1_v22,g1_v0,g1_v1,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v0,g1_v1,g1_v2),(g1_v22,g1_v2,g1_v3)],[0],[(0,67),(0,60)]),
([g1_v0,g1_v1,g1_v3,g1_v4,g1_v43,g1_v5,g1_v6],[(g1_v0,g1_v1,g1_v2),(g1_v43,g1_v2,g1_v4)],[1],[]),
([g1_v24,g1_v0,g1_v1,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v0,g1_v1,g1_v2),(g1_v24,g1_v2,g1_v4)],[0,1],[]),
([g1_v17,g1_v0,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v0,g1_v1,g1_v2),(g1_v17,g1_v2,g1_v6)],[5],[(0,65),(0,54)]),
([g1_v17,g1_v38,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v38,g1_v1,g1_v3),(g1_v17,g1_v2,g1_v6)],[3],[(1,64),(0,52)]),
([g1_v1,g1_v2,g1_v44,g1_v4,g1_v5,g1_v6],[(g1_v45,g1_v1,g1_v4),(g1_v44,g1_v45,g1_v3)],[0,1,3,5],[(0,68),(0,69),(1,70),(1,71)]),
([g1_v1,g1_v2,g1_v46,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v45,g1_v1,g1_v4),(g1_v46,g1_v45,g1_v2)],[1,5,6],[(0,70),(0,72)]),
([g1_v47,g1_v1,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v45,g1_v1,g1_v4),(g1_v47,g1_v45,g1_v2)],[0,3,5],[(0,73),(1,74)]),
([g1_v47,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v45,g1_v1,g1_v4),(g1_v47,g1_v45,g1_v2)],[5,6],[(0,75)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v48],[(g1_v45,g1_v1,g1_v4),(g1_v48,g1_v45,g1_v6)],[0,3,6],[(0,76),(1,77)]),
([g1_v45,g1_v2,g1_v3,g1_v49,g1_v5,g1_v6],[(g1_v45,g1_v1,g1_v4),(g1_v49,g1_v1,g1_v4)],[0,2,3,5],[(0,78),(0,79),(1,79)]),
([g1_v24,g1_v45,g1_v1,g1_v2,g1_v3,g1_v5,g1_v6],[(g1_v45,g1_v1,g1_v4),(g1_v24,g1_v2,g1_v4)],[],[(0,80),(0,70),(0,68)]),
([g1_v17,g1_v45,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v45,g1_v1,g1_v4),(g1_v17,g1_v2,g1_v6)],[3,6],[(0,81),(0,72),(0,75),(0,69),(0,74),(0,77),(0,79)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v49,g1_v5,g1_v19],[(g1_v49,g1_v1,g1_v4),(g1_v19,g1_v1,g1_v6)],[0],[]),
([g1_v50,g1_v1,g1_v2,g1_v3,g1_v49,g1_v5,g1_v6],[(g1_v49,g1_v1,g1_v4),(g1_v50,g1_v3,g1_v4)],[],[(1,82)]),
([g1_v1,g1_v51,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v49,g1_v1,g1_v4),(g1_v51,g1_v2,g1_v49)],[0,2,3,4,5],[]),
([g1_v52,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v49,g1_v1,g1_v4),(g1_v52,g1_v3,g1_v49)],[3,4],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v49,g1_v5],[(g1_v49,g1_v1,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[(0,79)]),
([g1_v1,g1_v2,g1_v53,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v54,g1_v1,g1_v4),(g1_v53,g1_v54,g1_v2)],[2,5,6],[]),
([g1_v1,g1_v55,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v54,g1_v1,g1_v4),(g1_v55,g1_v54,g1_v2)],[5,6],[]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v56],[(g1_v54,g1_v1,g1_v4),(g1_v56,g1_v54,g1_v6)],[0,3,6],[(0,83),(1,84)]),
([g1_v54,g1_v57,g1_v2,g1_v3,g1_v5,g1_v6],[(g1_v54,g1_v1,g1_v4),(g1_v57,g1_v1,g1_v4)],[0,1,3,5],[(0,78),(0,85),(1,85)]),
([g1_v54,g1_v1,g1_v58,g1_v2,g1_v3,g1_v5,g1_v6],[(g1_v54,g1_v1,g1_v4),(g1_v58,g1_v2,g1_v4)],[],[(0,82),(1,86)]),
([g1_v17,g1_v54,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v54,g1_v1,g1_v4),(g1_v17,g1_v2,g1_v6)],[3,6],[(0,87),(0,84),(0,85)]),
([g1_v1,g1_v2,g1_v59,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v57,g1_v1,g1_v4),(g1_v59,g1_v57,g1_v2)],[5,6],[]),
([g1_v60,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v57,g1_v1,g1_v4),(g1_v60,g1_v57,g1_v2)],[0,1],[]),
([g1_v57,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v57,g1_v1,g1_v4),(g1_v19,g1_v1,g1_v6)],[0],[(0,88)]),
([g1_v57,g1_v1,g1_v2,g1_v3,g1_v43,g1_v5,g1_v6],[(g1_v57,g1_v1,g1_v4),(g1_v43,g1_v2,g1_v4)],[1],[(0,80)]),
([g1_v17,g1_v57,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v57,g1_v1,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[(0,85)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v18,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v18,g1_v1,g1_v5)],[0,3,5],[(0,19),(1,19),(0,88),(0,89),(0,63),(1,89),(1,63)]),
([g1_v1,g1_v61,g1_v2,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v61,g1_v2,g1_v3)],[0],[(0,90),(0,91)]),
([g1_v1,g1_v2,g1_v3,g1_v21,g1_v4,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v21,g1_v2,g1_v3)],[3,6],[(1,23),(1,92),(1,93)]),
([g1_v22,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v22,g1_v2,g1_v3)],[0,3],[(0,94),(0,95),(1,96),(0,97),(0,24),(0,98)]),
([g1_v22,g1_v1,g1_v2,g1_v3,g1_v4,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v22,g1_v3,g1_v2)],[4],[(0,99),(1,100),(1,101),(1,98),(0,102)]),
([g1_v1,g1_v58,g1_v2,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v58,g1_v2,g1_v4)],[0,3],[(0,103),(1,104),(0,105),(0,106)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v43,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v43,g1_v2,g1_v4)],[6],[(1,25),(0,105),(0,107)]),
([g1_v24,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v24,g1_v2,g1_v4)],[0],[(0,108),(0,26),(0,109)]),
([g1_v50,g1_v1,g1_v2,g1_v3,g1_v4,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v50,g1_v3,g1_v4)],[4],[(1,110),(0,111)]),
([g1_v1,g1_v62,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v19,g1_v1,g1_v6),(g1_v62,g1_v2,g1_v19)],[3,5,6],[(1,57),(0,33),(0,27),(0,66),(0,89),(0,112),(1,113),(0,114),(1,115),(0,116),(0,91),(1,102),(0,106),(1,111),(1,117)]),
([g1_v1,g1_v62,g1_v2,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v62,g1_v2,g1_v19)],[0,3,5,6],[(0,28),(0,118),(1,119),(0,120),(1,121),(1,122)]),
([g1_v63,g1_v1,g1_v2,g1_v3,g1_v4,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v63,g1_v3,g1_v18)],[0,3,4],[(1,62),(0,29)]),
([g1_v1,g1_v58,g1_v2,g1_v3,g1_v4,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v58,g1_v2,g1_v4)],[4],[(1,123),(0,124)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v43,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v43,g1_v2,g1_v4)],[0,5],[(0,125),(0,124),(0,126)]),
([g1_v24,g1_v1,g1_v2,g1_v3,g1_v4,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v24,g1_v2,g1_v4)],[],[(0,127)]),
([g1_v50,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v50,g1_v3,g1_v4)],[3],[(0,128),(1,127)]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v18],[(g1_v18,g1_v1,g1_v5),(g1_v17,g1_v2,g1_v6)],[3,5],[(0,129),(0,63),(0,32),(0,56),(0,117),(1,64)]),
([g1_v1,g1_v64,g1_v2,g1_v3,g1_v4,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v64,g1_v2,g1_v18)],[4],[(0,130),(1,131)]),
([g1_v65,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6),(g1_v65,g1_v3,g1_v19)],[3,6],[(0,132)]),
([g1_v1,g1_v2,g1_v3,g1_v66,g1_v4,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v66,g1_v4,g1_v18)],[],[]),
([g1_v67,g1_v1,g1_v2,g1_v3,g1_v4,g1_v18,g1_v6],[(g1_v18,g1_v1,g1_v5),(g1_v67,g1_v4,g1_v18)],[4],[]),
([g1_v1,g1_v2,g1_v68,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v61,g1_v2,g1_v3),(g1_v68,g1_v1,g1_v61)],[1,2],[(1,90),(0,90)]),
([g1_v22,g1_v1,g1_v61,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v61,g1_v2,g1_v3),(g1_v22,g1_v61,g1_v2)],[0],[(0,133)]),
([g1_v22,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v61,g1_v2,g1_v3),(g1_v22,g1_v61,g1_v2)],[1,2,3,4],[(0,133)]),
([g1_v1,g1_v61,g1_v2,g1_v21,g1_v4,g1_v5,g1_v6],[(g1_v61,g1_v2,g1_v3),(g1_v21,g1_v2,g1_v3)],[],[(0,134)]),
([g1_v17,g1_v1,g1_v61,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v61,g1_v2,g1_v3),(g1_v17,g1_v2,g1_v6)],[],[]),
([g1_v69,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v21,g1_v2,g1_v3),(g1_v69,g1_v1,g1_v21)],[3,4,5,6],[]),
([g1_v22,g1_v1,g1_v2,g1_v21,g1_v4,g1_v5,g1_v6],[(g1_v21,g1_v2,g1_v3),(g1_v22,g1_v2,g1_v3)],[0],[(0,133)]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v21,g1_v4,g1_v5],[(g1_v21,g1_v2,g1_v3),(g1_v17,g1_v2,g1_v6)],[3],[(1,135),(0,136)]),
([g1_v70,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v21,g1_v3,g1_v2),(g1_v70,g1_v21,g1_v6)],[3,5,6],[(0,137),(0,92),(1,136)]),
([g1_v70,g1_v1,g1_v2,g1_v3,g1_v21,g1_v4,g1_v5],[(g1_v21,g1_v3,g1_v2),(g1_v70,g1_v21,g1_v6)],[3,5],[(0,138)]),
([g1_v1,g1_v71,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v22,g1_v2,g1_v3),(g1_v71,g1_v22,g1_v1)],[3,4],[(0,94)]),
([g1_v1,g1_v61,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v22,g1_v2,g1_v3),(g1_v61,g1_v22,g1_v2)],[],[]),
([g1_v1,g1_v2,g1_v3,g1_v21,g1_v4,g1_v5,g1_v6],[(g1_v22,g1_v2,g1_v3),(g1_v21,g1_v22,g1_v3)],[3,4,5,6],[]),
([g1_v1,g1_v2,g1_v3,g1_v72,g1_v5,g1_v6],[(g1_v22,g1_v2,g1_v3),(g1_v72,g1_v22,g1_v4)],[3,5],[(1,36),(0,67),(0,99),(0,95),(0,139),(1,140)]),
([g1_v22,g1_v1,g1_v2,g1_v3,g1_v72,g1_v5,g1_v6],[(g1_v22,g1_v2,g1_v3),(g1_v72,g1_v22,g1_v4)],[1,3],[(0,141),(0,142)]),
([g1_v1,g1_v2,g1_v73,g1_v3,g1_v5,g1_v6],[(g1_v74,g1_v3,g1_v2),(g1_v73,g1_v74,g1_v4)],[1,3,5],[(0,96),(0,100),(0,143),(1,144)]),
([g1_v22,g1_v1,g1_v2,g1_v3,g1_v75,g1_v5,g1_v6],[(g1_v22,g1_v2,g1_v3),(g1_v75,g1_v22,g1_v4)],[2,3],[(1,145),(1,146)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v76],[(g1_v74,g1_v3,g1_v2),(g1_v76,g1_v74,g1_v6)],[3,5,6],[(1,97),(1,147),(1,148)]),
([g1_v22,g1_v1,g1_v2,g1_v3,g1_v4,g1_v77,g1_v6],[(g1_v22,g1_v2,g1_v3),(g1_v77,g1_v22,g1_v5)],[3],[(0,141),(1,145),(1,149)]),
([g1_v22,g1_v74,g1_v1,g1_v4,g1_v5,g1_v6],[(g1_v22,g1_v2,g1_v3),(g1_v74,g1_v2,g1_v3)],[3,5],[(0,150),(1,150),(0,142),(1,146),(1,149),(1,142),(0,146),(0,149),(1,98),(0,98)]),
([g1_v22,g1_v74,g1_v1,g1_v2,g1_v4,g1_v5,g1_v6],[(g1_v22,g1_v2,g1_v3),(g1_v74,g1_v2,g1_v3)],[5],[(0,134),(0,151)]),
([g1_v17,g1_v22,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v22,g1_v2,g1_v3),(g1_v17,g1_v2,g1_v6)],[3],[(0,139),(0,144),(0,148),(0,151)]),
([g1_v17,g1_v74,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v74,g1_v3,g1_v2),(g1_v17,g1_v2,g1_v6)],[],[(1,152),(0,140),(0,143),(0,151)]),
([g1_v1,g1_v2,g1_v78,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v58,g1_v2,g1_v4),(g1_v78,g1_v1,g1_v58)],[1,3,4],[(0,103),(1,153)]),
([g1_v1,g1_v2,g1_v3,g1_v79,g1_v4,g1_v5,g1_v6],[(g1_v80,g1_v3,g1_v4),(g1_v79,g1_v80,g1_v2)],[5,6],[]),
([g1_v81,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v80,g1_v3,g1_v4),(g1_v81,g1_v80,g1_v2)],[1,5,6],[]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v82],[(g1_v80,g1_v3,g1_v4),(g1_v82,g1_v80,g1_v6)],[1,3,6],[(0,86),(0,104),(1,154),(0,155),(0,156),(1,157),(1,158)]),
([g1_v1,g1_v58,g1_v3,g1_v43,g1_v5,g1_v6],[(g1_v58,g1_v2,g1_v4),(g1_v43,g1_v2,g1_v4)],[1,2,3,5],[(1,153),(0,124),(0,105),(1,159),(1,160)]),
([g1_v1,g1_v58,g1_v2,g1_v3,g1_v43,g1_v5,g1_v6],[(g1_v58,g1_v2,g1_v4),(g1_v43,g1_v2,g1_v4)],[5],[(1,161),(0,157),(0,162)]),
([g1_v17,g1_v1,g1_v58,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v58,g1_v2,g1_v4),(g1_v17,g1_v2,g1_v6)],[3],[(0,158),(0,162)]),
([g1_v1,g1_v58,g1_v2,g1_v3,g1_v23,g1_v5,g1_v6],[(g1_v58,g1_v2,g1_v4),(g1_v23,g1_v3,g1_v4)],[],[(1,163),(1,155)]),
([g1_v17,g1_v1,g1_v2,g1_v80,g1_v3,g1_v4,g1_v5],[(g1_v80,g1_v3,g1_v4),(g1_v17,g1_v2,g1_v6)],[6],[(1,164)]),
([g1_v83,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v43,g1_v2,g1_v4),(g1_v83,g1_v1,g1_v43)],[5,6],[(0,125)]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v43,g1_v5],[(g1_v43,g1_v2,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[(0,165),(0,162)]),
([g1_v1,g1_v84,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v23,g1_v3,g1_v4),(g1_v84,g1_v2,g1_v23)],[],[]),
([g1_v85,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v43,g1_v2,g1_v4),(g1_v85,g1_v3,g1_v43)],[2,3,4],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v23,g1_v5],[(g1_v23,g1_v3,g1_v4),(g1_v17,g1_v2,g1_v6)],[3],[(0,166)]),
([g1_v86,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v43,g1_v2,g1_v4),(g1_v86,g1_v43,g1_v6)],[3,5,6],[(0,167),(0,126),(1,166)]),
([g1_v1,g1_v87,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v24,g1_v2,g1_v4),(g1_v87,g1_v24,g1_v1)],[2],[(0,108)]),
([g1_v1,g1_v2,g1_v88,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v89,g1_v3,g1_v4),(g1_v88,g1_v89,g1_v2)],[5,6],[]),
([g1_v1,g1_v90,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v89,g1_v3,g1_v4),(g1_v90,g1_v89,g1_v2)],[2,3,4,5],[]),
([g1_v24,g1_v91,g1_v1,g1_v3,g1_v5,g1_v6],[(g1_v24,g1_v2,g1_v4),(g1_v91,g1_v2,g1_v4)],[1,2,3,5],[(1,159),(0,127),(0,109),(1,168)]),
([g1_v24,g1_v91,g1_v1,g1_v2,g1_v3,g1_v5,g1_v6],[(g1_v24,g1_v2,g1_v4),(g1_v91,g1_v2,g1_v4)],[5],[(1,161),(0,169)]),
([g1_v17,g1_v24,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v24,g1_v2,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[(0,169)]),
([g1_v24,g1_v50,g1_v1,g1_v2,g1_v3,g1_v5,g1_v6],[(g1_v24,g1_v2,g1_v4),(g1_v50,g1_v3,g1_v4)],[],[(0,163)]),
([g1_v17,g1_v89,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v89,g1_v3,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[(0,168)]),
([g1_v1,g1_v92,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v50,g1_v3,g1_v4),(g1_v92,g1_v50,g1_v1)],[3,4],[]),
([g1_v1,g1_v2,g1_v93,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v50,g1_v3,g1_v4),(g1_v93,g1_v50,g1_v2)],[1,5,6],[]),
([g1_v1,g1_v94,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v50,g1_v3,g1_v4),(g1_v94,g1_v50,g1_v2)],[5],[]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v95],[(g1_v91,g1_v2,g1_v4),(g1_v95,g1_v91,g1_v6)],[3,5,6],[(1,128),(1,170),(1,171)]),
([g1_v17,g1_v50,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v50,g1_v3,g1_v4),(g1_v17,g1_v2,g1_v6)],[3],[(0,171),(0,168)]),
([g1_v17,g1_v91,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v91,g1_v2,g1_v4),(g1_v17,g1_v2,g1_v6)],[],[(1,172),(0,169)]),
([g1_v1,g1_v96,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v17,g1_v2,g1_v6),(g1_v96,g1_v17,g1_v1)],[3,5,6],[(0,15),(0,65),(0,129),(0,173),(0,174),(1,175)]),
([g1_v17,g1_v1,g1_v96,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v17,g1_v2,g1_v6),(g1_v96,g1_v17,g1_v1)],[6],[(0,176),(0,177)]),
([g1_v17,g1_v97,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v17,g1_v2,g1_v6),(g1_v97,g1_v17,g1_v1)],[3,6],[(0,61),(0,178)]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v98,g1_v4,g1_v5],[(g1_v17,g1_v2,g1_v6),(g1_v98,g1_v17,g1_v3)],[3,6],[(0,179)]),
([g1_v17,g1_v1,g1_v2,g1_v99,g1_v3,g1_v4,g1_v5],[(g1_v17,g1_v2,g1_v6),(g1_v99,g1_v17,g1_v3)],[6],[(0,180),(0,181)]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v100,g1_v5],[(g1_v17,g1_v2,g1_v6),(g1_v100,g1_v17,g1_v4)],[6],[]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v101,g1_v4,g1_v5],[(g1_v17,g1_v2,g1_v6),(g1_v101,g1_v17,g1_v4)],[6],[]),
([g1_v17,g1_v102,g1_v1,g1_v2,g1_v3,g1_v4],[(g1_v17,g1_v2,g1_v6),(g1_v102,g1_v3,g1_v5)],[3,5],[(1,175),(0,64),(0,175),(1,64)])
]
def g1_L7 : Array W6Node := Array.mk [
([g1_v7,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v7,g1_v1,g1_v2)],[0,1,2,3,5],[(0,0),(0,1),(1,2),(1,3),(1,4),(0,5),(1,6),(1,7),(0,8),(0,9),(0,10),(1,11)]),
([g1_v1,g1_v2,g1_v16,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v16,g1_v1,g1_v2)],[0,1,2,3,5],[(0,9),(0,12),(0,0),(0,13),(0,14),(0,15),(1,16),(0,17),(1,18),(0,19),(0,20),(1,21),(0,22),(0,23),(1,24),(0,25),(0,26),(0,27),(0,28),(0,29),(0,30),(1,31)]),
([g1_v33,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v33,g1_v1,g1_v3)],[0,1,2,3,5],[(0,32),(0,33),(1,34),(1,35),(0,36),(0,37),(0,38),(0,39),(0,40),(1,41)]),
([g1_v0,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v0,g1_v1,g1_v2)],[0,1,2,3,5],[(0,12),(0,34),(0,42),(1,43),(0,24),(1,44),(0,45),(0,46),(1,37),(1,38),(0,47),(0,48),(0,49),(0,50),(0,51),(0,52),(0,53),(1,54)]),
([g1_v45,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v45,g1_v1,g1_v4)],[0,1,3,5],[(1,55),(0,56),(0,57),(0,58),(0,55),(1,56),(1,57),(1,58),(1,59),(0,59),(0,60),(0,61),(0,62),(1,61),(1,62)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v49,g1_v5,g1_v6],[(g1_v49,g1_v1,g1_v4)],[0,1,2,3,5],[(0,60),(1,63),(0,63),(1,64),(0,65),(1,66),(0,67),(0,64),(1,65),(0,66),(1,67)]),
([g1_v54,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v54,g1_v1,g1_v4)],[0,2,3,5],[(0,68),(0,69),(1,68),(1,69),(1,70),(0,70),(0,71),(0,72),(0,73),(1,72),(1,73)]),
([g1_v57,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v57,g1_v1,g1_v4)],[0,1,2,3,5],[(0,74),(0,75),(1,74),(1,75),(0,71),(1,76),(0,76),(0,77),(0,78),(1,77),(1,78)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v19],[(g1_v19,g1_v1,g1_v6)],[0,3,5,6],[(0,14),(0,15),(1,39),(0,48),(1,13),(1,47),(0,63),(0,76),(0,79),(0,80),(0,81),(0,82),(1,83),(0,84),(0,85),(0,86),(1,87),(0,88),(0,89),(0,45),(1,90),(1,91),(1,92),(1,93),(0,94),(1,95),(1,96),(0,97),(1,98),(1,99)]),
([g1_v1,g1_v61,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v61,g1_v2,g1_v3)],[0,1,2,3,5],[(0,100),(0,42),(1,80),(0,80),(0,101),(0,102),(1,101),(1,102),(0,103),(1,103),(0,104),(1,104)]),
([g1_v1,g1_v2,g1_v3,g1_v21,g1_v4,g1_v5,g1_v6],[(g1_v21,g1_v2,g1_v3)],[0,1,2,3,5],[(1,16),(0,49),(0,16),(1,49),(0,22),(0,105),(1,81),(0,81),(0,103),(1,103),(0,106),(1,106),(1,102),(0,107),(0,102),(1,107),(1,108),(1,109),(0,108),(0,109)]),
([g1_v22,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v22,g1_v2,g1_v3)],[0,1,2,3,5],[(0,110),(0,24),(0,101),(0,111),(0,106),(0,112),(0,113),(0,114),(1,115),(0,116),(1,117),(0,118),(0,17),(0,50),(0,83),(0,82),(0,119),(0,120),(1,120),(0,121),(1,122)]),
([g1_v1,g1_v58,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v58,g1_v2,g1_v4)],[0,1,2,3,5],[(0,123),(0,72),(0,91),(0,84),(1,124),(1,125),(1,126),(0,127),(0,128),(0,129),(0,130),(1,131)]),
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v43,g1_v5,g1_v6],[(g1_v43,g1_v2,g1_v4)],[0,1,2,3,5],[(1,18),(0,51),(0,77),(0,132),(0,92),(0,85),(0,127),(0,128),(0,133),(1,130),(1,134),(0,135),(1,136),(0,137)]),
([g1_v24,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v24,g1_v2,g1_v4)],[0,1,2,3,5],[(0,138),(1,139),(1,140),(0,19),(0,52),(0,61),(0,93),(0,86),(0,141),(0,142),(0,143),(0,144),(1,145)]),
([g1_v50,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[(g1_v50,g1_v3,g1_v4)],[0,1,2,3,5],[(0,146),(0,147),(0,148),(1,149),(0,64),(0,87),(0,94),(0,144),(0,150),(1,141),(1,142),(1,151)]),
([g1_v17,g1_v1,g1_v2,g1_v3,g1_v4,g1_v5],[(g1_v17,g1_v2,g1_v6)],[3,5,6],[(0,152),(0,153),(0,45),(0,154),(0,155),(0,156),(0,157),(0,158),(0,10),(0,20),(0,41),(0,53),(0,11),(0,31),(0,40),(0,54),(0,62),(0,67),(0,73),(0,78),(0,95),(0,104),(0,107),(0,121),(0,122),(0,129),(0,133),(0,143),(0,151),(0,131),(0,136),(0,145),(0,150),(0,159)])
]
def g1_L8 : Array W6Node := Array.mk [
([g1_v1,g1_v2,g1_v3,g1_v4,g1_v5,g1_v6],[],[3,5],[(0,0),(0,1),(1,2),(0,3),(1,0),(1,1),(0,2),(1,3),(0,4),(0,5),(0,6),(0,7),(1,8),(0,8),(0,9),(0,10),(0,11),(1,11),(0,12),(0,13),(0,14),(1,15),(0,16),(1,12),(1,13),(1,14),(0,15),(1,16)])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_3_0 : checkBlockW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 3 g1_L3 (Array.mk [] : Array W6Node) 0 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_3 : ∀ i < g1_L3.size, checkNodeW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 3 g1_L3 (Array.mk [] : Array W6Node) i = true := by
  intro i hi
  have hsz : g1_L3.size = 2 := by decide +kernel
  have hi' : i < 2 := hsz ▸ hi
  exact checkBlockW6_at g1_chk_3_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_4_0 : checkBlockW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 4 g1_L4 g1_L3 0 30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_4 : ∀ i < g1_L4.size, checkNodeW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 4 g1_L4 g1_L3 i = true := by
  intro i hi
  have hsz : g1_L4.size = 30 := by decide +kernel
  have hi' : i < 30 := hsz ▸ hi
  exact checkBlockW6_at g1_chk_4_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_5_0 : checkBlockW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 5 g1_L5 g1_L4 0 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_5_1 : checkBlockW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 5 g1_L5 g1_L4 40 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_5_2 : checkBlockW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 5 g1_L5 g1_L4 80 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_5_3 : checkBlockW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 5 g1_L5 g1_L4 120 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_5_4 : checkBlockW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 5 g1_L5 g1_L4 160 22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_5 : ∀ i < g1_L5.size, checkNodeW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 5 g1_L5 g1_L4 i = true := by
  intro i hi
  have hsz : g1_L5.size = 182 := by decide +kernel
  have hi' : i < 182 := hsz ▸ hi
  by_cases h0 : i < 40
  · exact checkBlockW6_at g1_chk_5_0 i (by omega) (by omega)
  ·
    by_cases h1 : i < 80
    · exact checkBlockW6_at g1_chk_5_1 i (by omega) (by omega)
    ·
      by_cases h2 : i < 120
      · exact checkBlockW6_at g1_chk_5_2 i (by omega) (by omega)
      ·
        by_cases h3 : i < 160
        · exact checkBlockW6_at g1_chk_5_3 i (by omega) (by omega)
        ·
          exact checkBlockW6_at g1_chk_5_4 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_6_0 : checkBlockW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 6 g1_L6 g1_L5 0 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_6_1 : checkBlockW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 6 g1_L6 g1_L5 40 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_6_2 : checkBlockW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 6 g1_L6 g1_L5 80 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_6_3 : checkBlockW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 6 g1_L6 g1_L5 120 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_6 : ∀ i < g1_L6.size, checkNodeW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 6 g1_L6 g1_L5 i = true := by
  intro i hi
  have hsz : g1_L6.size = 160 := by decide +kernel
  have hi' : i < 160 := hsz ▸ hi
  by_cases h0 : i < 40
  · exact checkBlockW6_at g1_chk_6_0 i (by omega) (by omega)
  ·
    by_cases h1 : i < 80
    · exact checkBlockW6_at g1_chk_6_1 i (by omega) (by omega)
    ·
      by_cases h2 : i < 120
      · exact checkBlockW6_at g1_chk_6_2 i (by omega) (by omega)
      ·
        exact checkBlockW6_at g1_chk_6_3 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_7_0 : checkBlockW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 7 g1_L7 g1_L6 0 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_7 : ∀ i < g1_L7.size, checkNodeW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 7 g1_L7 g1_L6 i = true := by
  intro i hi
  have hsz : g1_L7.size = 17 := by decide +kernel
  have hi' : i < 17 := hsz ▸ hi
  exact checkBlockW6_at g1_chk_7_0 i (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_8_0 : checkBlockW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 8 g1_L8 g1_L7 0 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_chk_8 : ∀ i < g1_L8.size, checkNodeW6 g1goal 2 g1_pow 7 g1_cfLBs g1_cfMasks g1_cfB0s g1_cfStocks 8 g1_L8 g1_L7 i = true := by
  intro i hi
  have hsz : g1_L8.size = 1 := by decide +kernel
  have hi' : i < 1 := hsz ▸ hi
  exact checkBlockW6_at g1_chk_8_0 i (by omega) (by omega)
theorem g1_L3_sound : ∀ i < g1_L3.size, ¬ live (basicOps 64) g1goal 3 (g1_L3[i]?.getD ([], [], [], [])).1.toFinset :=
  level_sound_W6 (by decide) g1_G_valid g1_cof_sound (fun j hj => by simp at hj) g1_chk_3
theorem g1_L4_sound : ∀ i < g1_L4.size, ¬ live (basicOps 64) g1goal 4 (g1_L4[i]?.getD ([], [], [], [])).1.toFinset :=
  level_sound_W6 (by decide) g1_G_valid g1_cof_sound g1_L3_sound g1_chk_4
theorem g1_L5_sound : ∀ i < g1_L5.size, ¬ live (basicOps 64) g1goal 5 (g1_L5[i]?.getD ([], [], [], [])).1.toFinset :=
  level_sound_W6 (by decide) g1_G_valid g1_cof_sound g1_L4_sound g1_chk_5
theorem g1_L6_sound : ∀ i < g1_L6.size, ¬ live (basicOps 64) g1goal 6 (g1_L6[i]?.getD ([], [], [], [])).1.toFinset :=
  level_sound_W6 (by decide) g1_G_valid g1_cof_sound g1_L5_sound g1_chk_6
theorem g1_L7_sound : ∀ i < g1_L7.size, ¬ live (basicOps 64) g1goal 7 (g1_L7[i]?.getD ([], [], [], [])).1.toFinset :=
  level_sound_W6 (by decide) g1_G_valid g1_cof_sound g1_L6_sound g1_chk_7
theorem g1_L8_sound : ∀ i < g1_L8.size, ¬ live (basicOps 64) g1goal 8 (g1_L8[i]?.getD ([], [], [], [])).1.toFinset :=
  level_sound_W6 (by decide) g1_G_valid g1_cof_sound g1_L7_sound g1_chk_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g1_sublists : rows6.sublists.filter (fun ws => cover 64 jumps6 g1goal ws) = [rows6] := by decide +kernel
set_option maxHeartbeats 0 in
theorem g1_top_match : sameSet (rows6.map (actB 64 (g1_pow[0]?.getD []))) (g1_L8[0]?.getD ([], [], [], [])).1 = true := by decide +kernel
theorem g1_no_build : ¬ build (basicOps 64) g1goal 8 rows6.toFinset :=
  no_build_of_top g1_G_valid (by decide) g1_sublists g1_top_match (g1_L8_sound 0 (by decide))

def tab7 : BitVec 128 := w128 0x103111305071557 0x1031133050715ff

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev W7 := BitVec 128
abbrev basicOps7 (a b : W7) : Finset W7 := (ops 128 a b).toFinset

def holds (av : Finset W7) (z : W7) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W7} {z a : W7} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | ⟨u, hu, he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u, Finset.mem_insert_of_mem hu, he⟩)

theorem holds_not {av : Finset W7} {z : W7} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl | rfl | ⟨a, ha, he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he | he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W7) (z : W7) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps7 a b, holds (insert w av) z

theorem reachable_not {av : Finset W7} {z : W7} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h | ⟨a, ha, b, hb, ne, w, hop, hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a, ha, b, hb, ne, w, hop, holds_not hw⟩

theorem and_reach {av : Finset W7} {x y : W7} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W7) := .inl rfl
  have oldx := hx
  rcases hx with rfl | rfl | ⟨a, ha, ea⟩
  · rw [show (0 : W7) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 128 &&& y); rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl | rfl | ⟨b, hb, eb⟩
  · rw [show x &&& (0 : W7) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 128); rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea | ea <;> rcases eb with eb | eb <;> rw [ea, eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a, ha, .inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a, ha, .inr rfl⟩))
  have add (w : W7) (hw : w ∈ basicOps7 a b) (z : W7) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a, ha, b, hb, h, w, hw, .inr (.inr ⟨w, Finset.mem_insert_self .., hz⟩)⟩
  rcases ea with ea | ea <;> rcases eb with eb | eb <;> rw [ea, eb]
  · exact add _ (by simp [basicOps7, ops] : a &&& b ∈ basicOps7 a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps7, ops] : a &&& ~~~b ∈ basicOps7 a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps7, ops] : b &&& ~~~a ∈ basicOps7 a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps7, ops] : a ||| b ∈ basicOps7 a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W7} {x y : W7} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit7 (k : Fin 128) (z : W7) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit7 (w : List W7) (i : ℕ) (k : Fin 128) :
    (w.map (bit7 k)).getD i false = bit7 k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt h), bit7]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W7) (g : Gate) : W7 := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem action_spec (w : List W7) (g : Gate) (hg : legal g) (k : Fin 128) :
    step (w.map (bit7 k)) g = (w ++ [action w g]).map (bit7 k) := by
  obtain ⟨op, args⟩ := g; obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop; change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W7)[k.val] = false := by simp
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit7, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq,
      Bool.and_true, Bool.or_false, bit7, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not,
      bit0, Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W7} {w : List W7} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; exact .inl rfl

theorem gate_reach (w : List W7) (av : Finset W7) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op, args⟩ := g; obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop; change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl | rfl <;> simp only [isBinary, Bool.false_eq_true, ite_false, ite_true,
    action, List.head?_nil, List.head?_cons, List.map_nil, List.map_cons, List.foldr_nil, List.foldr_cons,
    Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
    show ∀ x : W7, x ||| (0 : W7) = x from fun x => BitVec.or_zero,
    show ∀ x : W7, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W7) (av : Finset W7) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit7 k))).getD out false = bit7 k tab7) :
    ∃ t, (t = tab7 ∨ t = ~~~tab7) ∧ build basicOps7 t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = tab7 := by
      apply BitVec.eq_of_getElem_eq; intro i hi
      simpa only [List.foldl_nil, read_bit7, bit7] using he ⟨i, hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero | ones | ⟨t, ht, eq | eq⟩
    · exact False.elim ((by decide +kernel : tab7 ≠ 0) zero)
    · exact False.elim ((by decide +kernel : tab7 ≠ ~~~0) ones)
    · exact ⟨t, .inl eq.symm, ht⟩
    · exact ⟨t, .inr (by simpa only [BitVec.not_not] using congrArg (fun w : W7 => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit7 k))).getD out false = bit7 k tab7 := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W7) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg, Bool.false_eq_true, ite_false] at stepClass
      simpa [binaryCost, neg] using cont av hw stepClass
    · simp only [neg, ite_true] at stepClass
      have len : binaryCost (g :: gs) = binaryCost gs + 1 := by simp [binaryCost, neg]
      rw [len]
      rcases stepClass with existing | ⟨a, ha, b, hb, ne, new, op, rep⟩
      · obtain ⟨t, ht, run⟩ := cont av hw existing
        exact ⟨t, ht, Or.inl run⟩
      · obtain ⟨t, ht, run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t, ht, Or.inr ⟨a, ha, b, hb, ne, new, op, run⟩⟩

set_option maxHeartbeats 0 in
theorem projS128_tab : projS 128 (List.range 128) tab7 = goal7 := by decide +kernel

set_option maxHeartbeats 0 in
theorem projS128_rows : rows7.all (fun w => projS 128 (List.range 128) w == 0 ||
    rows7.contains (projS 128 (List.range 128) w)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cut_rows (c : Bool) : rows7.all (fun w => projS 64 (idxOf c) w == 0 ||
    rows6.contains (projS 64 (idxOf c) w)) = true := by cases c <;> decide +kernel

set_option maxHeartbeats 0 in
theorem cut_goal0 : projS 64 (idxOf false) goal7 = g0goal := by decide +kernel
set_option maxHeartbeats 0 in
theorem cut_goal1 : projS 64 (idxOf true) goal7 = g1goal := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows7_sublists : rows7.sublists.filter (fun ws => cover 128 jumps7 goal7 ws) = [rows7] := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem ind0 : Indep x0w := by unfold Indep; decide +kernel
set_option maxHeartbeats 0 in
theorem ind1 : Indep x1w := by unfold Indep; decide +kernel
set_option maxHeartbeats 0 in
theorem ind2 : Indep x2w := by unfold Indep; decide +kernel
set_option maxHeartbeats 0 in
theorem ind3 : Indep x3w := by unfold Indep; decide +kernel
set_option maxHeartbeats 0 in
theorem ind4 : Indep x4w := by unfold Indep; decide +kernel
set_option maxHeartbeats 0 in
theorem ind5 : Indep x5w := by unfold Indep; decide +kernel

theorem rows7_indep : ∀ w ∈ rows7.toFinset, w ≠ xcw → Indep w := by
  intro w hw hne
  have hw' := List.mem_toFinset.mp hw
  simp only [rows7, List.mem_cons, List.not_mem_nil, or_false] at hw'
  rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ind0
  · exact ind1
  · exact ind2
  · exact ind3
  · exact ind4
  · exact ind5
  · exact absurd rfl hne

set_option maxHeartbeats 0 in
theorem x6_mem : xcw ∈ rows7.toFinset :=
  List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))))

theorem range128_len : (List.range 128).length = 128 := by simp
theorem range128_lt : ∀ i ∈ List.range 128, i < 128 := fun i hi => List.mem_range.mp hi

theorem bound (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g) (f : (Fin 7 → Bool) → Bool)
    (hf : ∀ k : Fin 128, f (fun i => (rows7.getD i.val 0)[k.val]) = tab7[k.val])
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x) :
    10 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ rows7, holds rows7.toFinset u := fun u hu =>
    .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 128) :
      (gs.foldl step (rows7.map (bit7 k))).getD o false = bit7 k tab7 := by
    let x (i : Fin 7) : Bool := bit7 k (rows7.getD i.val 0)
    have same : List.ofFn x = rows7.map (bit7 k) := by
      apply List.ext_getElem
      · simp [rows7]
      · intro i hi hj
        have hlt : i < rows7.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs, o⟩ (rows7.map (bit7 k)) = bit7 k tab7
    rw [← same, he]
    exact hf k
  obtain ⟨t, ht, run⟩ := compile gs o hg rows7 rows7.toFinset init evaluate
  obtain ⟨s, hs, hl⟩ := compress (build_mono_k low run)
  have hpt : projS 128 (List.range 128) t = goal7 := by
    rcases ht with rfl | rfl
    · exact projS128_tab
    · rw [projS_not 128 (by decide) (List.range 128) range128_len range128_lt]
      exact projS128_tab
  have hb128 := live_restrict (by decide : 0 < 128) (List.range 128) range128_len range128_lt
    (fun a b z hz => List.mem_toFinset.mp hz) hpt (by decide +kernel : goal7 ≠ 0) hl
  have hsub : nonZeroImg (projS 128 (List.range 128)) s ⊆ rows7.toFinset := by
    intro u hu
    simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image] at hu
    obtain ⟨hne, v, hv, rfl⟩ := hu
    have h1 := List.all_eq_true.mp projS128_rows v (List.mem_toFinset.mp (hs hv))
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h1
    exact List.mem_toFinset.mpr (h1.resolve_left hne)
  have hbuild : build (basicOps 128) goal7 10 rows7.toFinset :=
    build_mono_k (Nat.sub_le _ _) (build_mono_av hsub hb128)
  obtain ⟨s', hs', hl'⟩ := compress hbuild
  let ws := rows7.filter (· ∈ s')
  have hsubl : ws.Sublist rows7 := List.filter_sublist
  have heq : ws.toFinset = s' := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs' hw)
  have hcov : cover 128 jumps7 goal7 ws = true := live_cover (heq.symm ▸ hl')
  have hmem : ws ∈ rows7.sublists.filter (fun zs => cover 128 jumps7 goal7 zs) :=
    List.mem_filter.mpr ⟨List.mem_sublists.mpr hsubl, hcov⟩
  rw [rows7_sublists, List.mem_singleton] at hmem
  have hs_eq : s' = rows7.toFinset := by rw [← heq, hmem]
  rw [hs_eq] at hl'
  obtain ⟨c, j, hj, hbd⟩ := ge_main 10 rows7.toFinset x6_mem rows7_indep hl'
  have hsub6 : nonZeroImg (projS 64 (idxOf c)) rows7.toFinset ⊆ rows6.toFinset := by
    intro u hu
    simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image] at hu
    obtain ⟨hne, v, hv, rfl⟩ := hu
    have h1 := List.all_eq_true.mp (cut_rows c) v (List.mem_toFinset.mp hv)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h1
    exact List.mem_toFinset.mpr (h1.resolve_left hne)
  have h7 := build_mono_k (show j ≤ 8 by omega) (build_mono_av hsub6 hbd)
  cases c
  · rw [cut_goal0] at h7; exact g0_no_build h7
  · rw [cut_goal1] at h7; exact g1_no_build h7

def stepB (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem mono_wires : ∀ (gs : List Gate), (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    ∀ w w' : List Bool, w.length = w'.length →
    (∀ i, w.getD i false = true → w'.getD i false = true) →
    ∀ i, (gs.foldl stepB w).getD i false = true → (gs.foldl stepB w').getD i false = true
  | [], _, _, _, _, h => h
  | g :: gs, hop, w, w', hl, h => by
    have hv : g.op.eval (g.inputs.map fun i => w.getD i false) = true →
        g.op.eval (g.inputs.map fun i => w'.getD i false) = true := by
      rcases hop g (List.mem_cons_self) with hgo | hgo
      · rw [hgo]
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
        intro hall x hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact h a (hall _ ⟨a, ha, rfl⟩)
      · rw [hgo]
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
        rintro ⟨x, ⟨a, ha, rfl⟩, hx⟩
        exact ⟨_, ⟨a, ha, rfl⟩, h a hx⟩
    apply mono_wires gs (fun g' hg' => hop g' (List.mem_cons_of_mem _ hg')) (stepB w g) (stepB w' g)
    · simp [stepB, hl]
    · intro i hi
      unfold stepB at hi ⊢
      by_cases hj : i = w.length
      · subst hj
        rw [getD_snoc_eq] at hi
        rw [hl, getD_snoc_eq]
        exact hv hi
      · rw [getD_snoc_ne _ _ _ _ hj] at hi
        rw [getD_snoc_ne _ _ _ _ (by omega)]
        exact h i hi

theorem ofFn_false_getD (i : ℕ) : (List.ofFn fun _ : Fin 7 => false).getD i false = false := by
  by_cases h : i < 7
  · interval_cases i <;> rfl
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem has_not (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g) (f : (Fin 7 → Bool) → Bool)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x)
    (h0 : f (fun _ => false) = true) (h1 : f (fun _ => true) = false) :
    ∃ g ∈ gs, g.op = GateOp.not := by
  by_contra hno
  push_neg at hno
  have hop : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hgm
    rcases (hg g hgm).1 with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd e (hno g hgm)
  have e0 := he (fun _ => false)
  have e1 := he (fun _ => true)
  rw [h0] at e0
  rw [h1] at e1
  have m := mono_wires gs hop (List.ofFn fun _ : Fin 7 => false) (List.ofFn fun _ : Fin 7 => true)
    (by simp) (fun i hi => by rw [ofFn_false_getD] at hi; exact absurd hi (by decide)) o e0
  change (gs.foldl stepB (List.ofFn fun _ : Fin 7 => true)).getD o false = false at e1
  rw [e1] at m
  exact absurd m (by decide)

def upperCircuit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.not, [17]⟩], 18⟩

end PEqualNP.Outside.V_meta_95209__k12_aux

open PEqualNP.Outside.V_meta_95209__k12_aux PEqualNP.CircuitLowerBounds in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_95209__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1345151194214858509688843282795664895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1345151194214858509688843282795664895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  refine ⟨⟨upperCircuit, ?_, by decide, by decide +kernel⟩, ?_⟩
  · simp [upperCircuit, PEqualNP.MetaComplexity.FanInTwo]
  · rintro t ⟨C, hfan, hsz, hev⟩
    have hleg : ∀ g ∈ C.gates, legal g := fun g hg => by
      have hf := (hfan g hg)
      refine ⟨?_, hf.2⟩
      simpa using hf.1
    have hb := bound C.gates C.output hleg _ (by decide +kernel) hev
    obtain ⟨g, mem, op⟩ := has_not C.gates C.output hleg _ hev (by decide +kernel) (by decide +kernel)
    have short : binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, mem, by simp [isBinary, op]⟩
    have hsz' : C.gates.length ≤ t := hsz
    omega
