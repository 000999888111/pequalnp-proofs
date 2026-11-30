import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85817

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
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

end Live

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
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

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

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

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def insertW (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: insertW x ys

def canon : List W → List W
  | [] => []
  | x :: xs => insertW x (canon xs)

theorem insertW_perm (x : W) : ∀ l : List W, (insertW x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertW
    split
    · exact List.Perm.refl _
    · exact ((insertW_perm x ys).cons y).trans (List.Perm.swap _ _ _)

theorem canon_perm : ∀ l : List W, (canon l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insertW_perm x (canon xs)).trans ((canon_perm xs).cons x)

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (fun e l => optimized k e (canon l)) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (fun e l => optimized k e (canon l)) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        have hcn : (canon (z :: kept)).Perm (z :: kept) := canon_perm _
        apply dispatch_complete (k := k) (extra := extra) (fun e l => optimized k e (canon l)) hop hk (by omega) (by omega) (cuts_full hg hl)
        refine ih _ _ (hcn.nodup_iff.mpr hnd) ?_ (by rw [List.toFinset_eq_of_perm _ _ hcn]; exact hl)
        rw [hcn.length_eq]; simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) (canon ws)

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  have hcn : (canon ws).Perm ws := canon_perm ws
  have hopt : optimized n (n+1-ws.length) (canon ws) = true :=
    optimized_complete hg n (canon ws) _ (hcn.nodup_iff.mpr hnd) (by rw [hcn.length_eq]; omega) (by rw [List.toFinset_eq_of_perm _ _ hcn]; exact hl')
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', hopt]⟩

def kidsOf (extra : ℕ) (a b : W) (r : List W) (w : W) : List (ℕ × List W) :=
  let v := sep w ||| cuts r
  (if v == -1 then [(extra, canon (w :: r))] else []) ++
  (if extra != 0 && (v ||| sep a == -1) then [(extra - 1, canon (w :: a :: r))] else []) ++
  (if extra != 0 && (v ||| sep b == -1) then [(extra - 1, canon (w :: b :: r))] else []) ++
  (if extra ≥ 2 && (v ||| sep a ||| sep b == -1) then [(extra - 2, canon (w :: a :: b :: r))] else [])

def children (c : ℕ × List W) : List (ℕ × List W) :=
  (pairs c.2).flatMap fun p => (ops p.1 p.2.1).flatMap fun w => kidsOf c.1 p.1 p.2.1 p.2.2 w

def goalFree (ws : List W) : Bool := !(ws == [goal] || ws == [~~~goal])

theorem dispatch_false {extra k : ℕ} {a b : W} {r : List W}
    (h : ∀ w ∈ ops a b, ∀ c ∈ kidsOf extra a b r w, optimized k c.1 c.2 = false) :
    dispatch extra (fun e l => optimized k e (canon l)) a b r = false := by
  unfold dispatch
  rw [List.any_eq_false]
  intro w hw hcon
  have h1 := h w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hcon
  rcases hcon with (⟨hv, hn⟩ | ⟨hx, (⟨hv, hn⟩ | ⟨hv, hn⟩)⟩) | ⟨⟨hx, hv⟩, hn⟩
  · have := h1 (extra, canon (w :: r)) (by simp [kidsOf, hv])
    simp_all
  · have := h1 (extra - 1, canon (w :: a :: r)) (by simp [kidsOf, hv, hx])
    simp_all
  · have := h1 (extra - 1, canon (w :: b :: r)) (by simp [kidsOf, hv, hx])
    simp_all
  · have := h1 (extra - 2, canon (w :: a :: b :: r)) (by simp [kidsOf, hv, hx])
    simp_all

theorem opt_false {k e : ℕ} {ws : List W} (hg : goalFree ws = true)
    (h : ∀ c ∈ children (e, ws), optimized k c.1 c.2 = false) :
    optimized (k + 1) e ws = false := by
  unfold optimized
  rw [Bool.or_eq_false_iff]
  refine ⟨by simpa [goalFree] using hg, ?_⟩
  rw [List.any_eq_false]
  rintro ⟨a, b, r⟩ hx hcon
  have key := dispatch_false (extra := e) (k := k) (a := a) (b := b) (r := r)
    (fun w hw c hc => h c (List.mem_flatMap.mpr ⟨(a, b, r), hx, List.mem_flatMap.mpr ⟨w, hw, hc⟩⟩))
  simp_all

def FalseAt (k : ℕ) (L : List (ℕ × List W)) : Prop := ∀ c ∈ L, optimized k c.1 c.2 = false

theorem falseAt_expand {k : ℕ} {L : List (ℕ × List W)}
    (hg : ∀ c ∈ L, goalFree c.2 = true) (h : FalseAt k (L.flatMap children)) : FalseAt (k + 1) L := by
  intro c hc
  exact opt_false (hg c hc) (fun c' hc' => h c' (List.mem_flatMap.mpr ⟨c, hc, hc'⟩))

def expandN : ℕ → List (ℕ × List W) → List (ℕ × List W)
  | 0, L => L
  | d + 1, L => expandN d (L.flatMap children)

def allGoalFree : ℕ → List (ℕ × List W) → Bool
  | 0, _ => true
  | d + 1, L => L.all (fun c => goalFree c.2) && allGoalFree d (L.flatMap children)

theorem falseAt_expandN : ∀ (d : ℕ) {j : ℕ} {L : List (ℕ × List W)},
    allGoalFree d L = true → FalseAt j (expandN d L) → FalseAt (j + d) L
  | 0, _, _, _, h => h
  | d + 1, j, L, hg, h => by
    simp only [allGoalFree, Bool.and_eq_true, List.all_eq_true] at hg
    exact falseAt_expand hg.1 (falseAt_expandN d hg.2 h)

def level0 (n : ℕ) (inputs : List W) : List (ℕ × List W) :=
  (inputs.sublists.filter (fun ws => decide (ws.length ≤ n + 1) && (cuts ws == -1))).map
    (fun ws => (n + 1 - ws.length, canon ws))

theorem search_of_false {n : ℕ} {inputs : List W} (h : FalseAt n (level0 n inputs)) :
    search n inputs = false := by
  unfold search
  rw [List.any_eq_false]
  intro ws hws hcon
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcon
  obtain ⟨⟨hl, hc⟩, ho⟩ := hcon
  have hmem : (n + 1 - ws.length, canon ws) ∈ level0 n inputs := by
    simp only [level0, List.mem_map, List.mem_filter]
    exact ⟨ws, ⟨hws, by simp [hl, hc]⟩, rfl⟩
  have := h _ hmem
  simp_all

theorem search_false_of_chunks {n d j : ℕ} {inputs : List W} (hj : j + d = n)
    (hg : allGoalFree d (level0 n inputs) = true)
    (hl : FalseAt j (expandN d (level0 n inputs))) : search n inputs = false := by
  subst hj
  exact search_of_false (falseAt_expandN d hg hl)

def chunkOK (j : ℕ) (L : List (ℕ × List W)) : Bool := L.all fun c => !optimized j c.1 c.2

theorem falseAt_of_chunkOK {j : ℕ} {L : List (ℕ × List W)} (h : chunkOK j L = true) : FalseAt j L := by
  intro c hc
  have := List.all_eq_true.mp h c hc
  simpa using this

def hashW (acc : ℕ) (w : W) : ℕ := (acc * 31 + w.toNat) % 1000003

def hashS (nb : ℕ) (c : ℕ × List W) : ℕ := (c.2.foldl hashW c.1) % nb

def inB (bk : List (List (ℕ × List W))) (c : ℕ × List W) : Bool :=
  (bk.getD (hashS bk.length c) []).any fun x => decide (x = c)

theorem inB_mem {bk : List (List (ℕ × List W))} {c : ℕ × List W} (h : inB bk c = true) :
    c ∈ bk.flatten := by
  unfold inB at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hxc⟩ := h
  have hxc' : x = c := of_decide_eq_true hxc
  subst hxc'
  rw [List.mem_flatten]
  by_cases hi : hashS bk.length x < bk.length
  · exact ⟨bk.getD (hashS bk.length x) [], by simp [List.getD_eq_getElem?_getD, hi], hx⟩
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)] at hx

def windowsF (j : ℕ) (L : List (List (ℕ × List W))) (a : ℕ) : List ℕ → Bool
  | [] => (L.drop a).isEmpty
  | s :: rest => chunkOK j ((L.drop a).take s).flatten && windowsF j L (a + s) rest

theorem falseAt_of_windowsF {j : ℕ} {L : List (List (ℕ × List W))} :
    ∀ (sizes : List ℕ) (a : ℕ), windowsF j L a sizes = true → FalseAt j (L.drop a).flatten
  | [], a, h => by
    intro c hc
    simp only [windowsF, List.isEmpty_iff] at h
    rw [h] at hc
    simp at hc
  | s :: rest, a, h => by
    simp only [windowsF, Bool.and_eq_true] at h
    have h1 := falseAt_of_chunkOK h.1
    have h2 := falseAt_of_windowsF rest (a + s) h.2
    intro c hc
    have split : L.drop a = (L.drop a).take s ++ L.drop (a + s) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [split, List.flatten_append] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem windowsF_cons {j : ℕ} {L : List (List (ℕ × List W))} {a s : ℕ} {rest : List ℕ}
    (h1 : chunkOK j ((L.drop a).take s).flatten = true)
    (h2 : windowsF j L (a + s) rest = true) : windowsF j L a (s :: rest) = true := by
  simp [windowsF, h1, h2]

theorem windowsF_nil {j : ℕ} {L : List (List (ℕ × List W))} {a : ℕ} (h : (L.drop a).isEmpty = true) :
    windowsF j L a [] = true := h

theorem dispatch_mono {extra : ℕ} {n1 n2 : ℕ → List W → Bool} (a b : W) (r : List W)
    (h : ∀ e l, n2 e l = true → n1 e l = true) :
    dispatch extra n2 a b r = true → dispatch extra n1 a b r = true := by
  unfold dispatch
  simp only [List.any_eq_true]
  rintro ⟨w, hw, hx⟩
  refine ⟨w, hw, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hx ⊢
  rcases hx with (⟨hv, hn⟩ | ⟨hx1, (⟨hv, hn⟩ | ⟨hv, hn⟩)⟩) | ⟨⟨hx1, hv⟩, hn⟩
  · exact Or.inl (Or.inl ⟨hv, h _ _ hn⟩)
  · exact Or.inl (Or.inr ⟨hx1, Or.inl ⟨hv, h _ _ hn⟩⟩)
  · exact Or.inl (Or.inr ⟨hx1, Or.inr ⟨hv, h _ _ hn⟩⟩)
  · exact Or.inr ⟨⟨hx1, hv⟩, h _ _ hn⟩

def optB (S : ℕ × List W → Bool) : ℕ → ℕ → List W → Bool
  | 0, e, ws => S (e, ws)
  | k + 1, e, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch e (fun e' l => optB S k e' (canon l)) a b r)

theorem optB_sound (S : ℕ × List W → Bool) (J : ℕ)
    (hS : ∀ c, S c = false → optimized J c.1 c.2 = false) :
    ∀ (k e : ℕ) (ws : List W), optB S k e ws = false → optimized (J + k) e ws = false
  | 0, e, ws, h => hS (e, ws) h
  | k + 1, e, ws, h => by
    have ih := optB_sound S J hS k
    unfold optB at h
    rw [Bool.or_eq_false_iff] at h
    show optimized ((J + k) + 1) e ws = false
    unfold optimized
    rw [Bool.or_eq_false_iff]
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    rw [List.any_eq_false] at h2 ⊢
    rintro ⟨a, b, r⟩ hp hcon
    apply h2 (a, b, r) hp
    refine dispatch_mono a b r ?_ hcon
    intro e' l hl
    by_contra hne
    have hf : optB S k e' (canon l) = false := by simpa using hne
    have := ih e' (canon l) hf
    simp_all

def chunkB (S : ℕ × List W → Bool) (d : ℕ) (L : List (ℕ × List W)) : Bool :=
  L.all fun c => !optB S d c.1 c.2

def windowsG (f : List (ℕ × List W) → Bool) (L : List (ℕ × List W)) (a : ℕ) : List ℕ → Bool
  | [] => (L.drop a).isEmpty
  | s :: rest => f ((L.drop a).take s) && windowsG f L (a + s) rest

theorem windowsG_sound {f : List (ℕ × List W) → Bool} {P : ℕ × List W → Prop}
    (hf : ∀ X, f X = true → ∀ c ∈ X, P c) {L : List (ℕ × List W)} :
    ∀ (sizes : List ℕ) (a : ℕ), windowsG f L a sizes = true → ∀ c ∈ L.drop a, P c
  | [], a, h => by
    intro c hc
    simp only [windowsG, List.isEmpty_iff] at h
    rw [h] at hc
    simp at hc
  | s :: rest, a, h => by
    simp only [windowsG, Bool.and_eq_true] at h
    have h1 := hf _ h.1
    have h2 := windowsG_sound hf rest (a + s) h.2
    intro c hc
    have split : L.drop a = (L.drop a).take s ++ L.drop (a + s) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [split] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem windowsG_cons {f : List (ℕ × List W) → Bool} {L : List (ℕ × List W)} {a s : ℕ} {rest : List ℕ}
    (h1 : f ((L.drop a).take s) = true) (h2 : windowsG f L (a + s) rest = true) :
    windowsG f L a (s :: rest) = true := by
  simp [windowsG, h1, h2]

theorem windowsG_nil {f : List (ℕ × List W) → Bool} {L : List (ℕ × List W)} {a : ℕ}
    (h : (L.drop a).isEmpty = true) : windowsG f L a [] = true := h

theorem search_false_B {n dp J d : ℕ} {inputs : List W} {bk : List (List (ℕ × List W))} {sa sb : List ℕ}
    (hj : J + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hB : windowsF J bk 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB bk c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hBF : FalseAt J bk.flatten := by
    have := falseAt_of_windowsF sb 0 hB
    simpa using this
  have hS : ∀ c, (fun c => !inB bk c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB bk c = true := by simpa using hc
    exact hBF c (inB_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB bk c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB bk c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ J hS d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + d) (d := dp) hj hg hF

theorem getD_mem_or_nil {α : Type} (l : List (List α)) (i : ℕ) :
    l.getD i [] ∈ l ∨ l.getD i [] = [] := by
  by_cases hi : i < l.length
  · left
    simp [List.getD_eq_getElem?_getD, hi]
  · right
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)]

def inB2 (g nb : ℕ) (bk2 : List (List (List (ℕ × List W)))) (c : ℕ × List W) : Bool :=
  ((bk2.getD (hashS nb c / g) []).getD (hashS nb c % g) []).any fun x => decide (x = c)

theorem inB2_mem {g nb : ℕ} {bk2 : List (List (List (ℕ × List W)))} {c : ℕ × List W}
    (h : inB2 g nb bk2 c = true) : c ∈ bk2.flatten.flatten := by
  unfold inB2 at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hxc⟩ := h
  have hxc' : x = c := of_decide_eq_true hxc
  subst hxc'
  have hG := getD_mem_or_nil bk2 (hashS nb x / g)
  have hB := getD_mem_or_nil (bk2.getD (hashS nb x / g) []) (hashS nb x % g)
  rw [List.mem_flatten]
  rcases hB with hB | hB
  · rcases hG with hG | hG
    · exact ⟨_, List.mem_flatten.mpr ⟨_, hG, hB⟩, hx⟩
    · rw [hG] at hB
      simp at hB
  · rw [hB] at hx
    simp at hx

theorem search_false_B2 {n dp J d g nb : ℕ} {inputs : List W} {bk2 : List (List (List (ℕ × List W)))} {sa sb : List ℕ}
    (hj : J + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hB : windowsF J bk2.flatten 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB2 g nb bk2 c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hBF : FalseAt J bk2.flatten.flatten := by
    have := falseAt_of_windowsF sb 0 hB
    simpa using this
  have hS : ∀ c, (fun c => !inB2 g nb bk2 c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g nb bk2 c = true := by simpa using hc
    exact hBF c (inB2_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB2 g nb bk2 c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB2 g nb bk2 c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ J hS d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + d) (d := dp) hj hg hF

theorem search_false_C2 {n dp J d g1 nb1 g2 nb2 : ℕ} {inputs : List W}
    {bkA bkB : List (List (List (ℕ × List W)))} {sa sb sc : List ℕ}
    (hj : J + 1 + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hC : windowsF J bkB.flatten 0 sc = true)
    (hB : windowsG (chunkB (fun c => !inB2 g2 nb2 bkB c) 1) bkA.flatten.flatten 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB2 g1 nb1 bkA c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hCF : FalseAt J bkB.flatten.flatten := by
    have := falseAt_of_windowsF sc 0 hC
    simpa using this
  have hS2 : ∀ c, (fun c => !inB2 g2 nb2 bkB c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g2 nb2 bkB c = true := by simpa using hc
    exact hCF c (inB2_mem hin)
  have hP2 : ∀ c ∈ bkA.flatten.flatten, optimized (J + 1) c.1 c.2 = false := by
    have h1 : ∀ c ∈ (bkA.flatten.flatten).drop 0, optB (fun c => !inB2 g2 nb2 bkB c) 1 c.1 c.2 = false := by
      refine windowsG_sound (P := fun c => optB (fun c => !inB2 g2 nb2 bkB c) 1 c.1 c.2 = false) ?_ sb 0 hB
      intro X hX c hc
      have := List.all_eq_true.mp hX c hc
      simpa using this
    intro c hc
    exact optB_sound _ J hS2 1 c.1 c.2 (h1 c (by simpa using hc))
  have hS1 : ∀ c, (fun c => !inB2 g1 nb1 bkA c) c = false → optimized (J + 1) c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g1 nb1 bkA c = true := by simpa using hc
    exact hP2 c (inB2_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB2 g1 nb1 bkA c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB2 g1 nb1 bkA c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + 1 + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ (J + 1) hS1 d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + 1 + d) (d := dp) hj hg hF

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4008241384 * 2 ^ 32 + 4001949824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 256,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    8 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 256) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 8 inputs nd (lift low run)))

def rows : List W :=
  [(0x030d143621ac36c0#64 ++ 0x200c3450d886b0db#64 ++ 0x471f3c7e63fc7ffb#64 ++ 0xed1c7cf1f98ff1ff#64 : BitVec 256),
   (0x1862498a8c558b41#64 ++ 0x006189262a31562d#64 ++ 0xb8e3cf8f9c7f8fff#64 ++ 0xfee38f3e3e71fe3f#64 : BitVec 256),
   (0xc0b4a2d1e062d184#64 ++ 0x4f02d28b47818b46#64 ++ 0xc0fcf3f1e063f1dd#64 ++ 0xcf03f3cfc7818fc7#64 : BitVec 256),
   (0xed00fc0156836c02#64 ++ 0x17b403f0055a0db0#64 ++ 0xff00fc01ff83fe2f#64 ++ 0x77fc03f007fe0ff8#64 : BitVec 256),
   (0xf6ff0001fb780008#64 ++ 0xc3dbfc0007ede000#64 ++ 0xffff0001fffc000e#64 ++ 0xf3fffc0007fff000#64 : BitVec 256),
   (0xffdbff6c00000010#64 ++ 0x9bff6ffdb0000000#64 ++ 0xfffffffe0000000f#64 ++ 0x9bfffffff8000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [9, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x020d0036212c12c0 0x20083400d884b04b 0x001f007e007c01d0 0x88007c01f801f007

def z1 : W := mkw 0x1862498a8c558b41 0x006189262a31562d 0xb8e3cf8f9c7f8fff 0xfee38f3e3e71fe3f

def z2 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0xc0fcf3f1e063f1dd 0xcf03f3cfc7818fc7

def z3 : W := mkw 0xec00e80156034802 0x17b003a005580d20 0xb800c0019c038004 0x12e0030006700e00

def z4 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0xff00fc01ff83fe2f 0x77fc03f007fe0ff8

def z5 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0xffff0001fffc000e 0xf3fffc0007fff000

def z6 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0xfffffffe0000000f 0x9bfffffff8000000

def z7 : W := mkw 0x030d143621ac36c0 0x200c3450d886b0db 0x471f3c7e63fc7ffb 0xed1c7cf1f98ff1ff

def z8 : W := mkw 0x12db036c00000010 0x884b6c0db0000000 0x00ff03fe00000000 0x8803fc0ff8000000

def z9 : W := mkw 0xe799b66400000010 0x9b9e66d990000000 0x471c307000000000 0x011c70c1c0000000

def z10 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z11 : W := mkw 0xffdbff6d56836c12 0x9fff6ffdb55a0db0 0xffffffffff83fe2f 0xfffffffffffe0ff8

def z12 : W := mkw 0xfcd2eb4956034812 0x9ff34bad25580d20 0xb8e0c3819c038004 0x12e3830e06700e00

def z13 : W := mkw 0x03091426018c2640 0x200c245098063099 0x07030c0e039c0e22 0x201c0c30380e7038

def z14 : W := mkw 0xc0b0a2c1c042c104 0x4f02c28b07010b04 0x80e0c38180038004 0x0203830e06000e00

def z15 : W := mkw 0xffdbff6d56034812 0x9fff6ffdb5580d20 0xffffffff9c03800f 0x9bfffffffe700e00

def z16 : W := mkw 0x1862490a8c550a41 0x006189242a315429 0xb8e30c0f9c7c0e2e 0xf2e38c303e71f038

def z17 : W := mkw 0x364b00001b180008 0x80d92c00006c6000 0x3f0300001f9c0002 0x30fc0c00007e7000

def z18 : W := mkw 0xfffffffde062d194 0xdffffffff7818b46 0xffffffffe063f1df 0xdfffffffff818fc7

def z19 : W := mkw 0x0b0dfc3625af7ec2 0x342c37f0d896bdfb 0x471ffc7e63fffffb 0xed1c7ff1f98fffff

def z20 : W := mkw 0xffffff6ca9780018 0xdbfffffdb2a5e000 0xfffffffe007c000f 0x9bfffffff801f000

def z21 : W := mkw 0xfcd2eb4800000010 0x9bf34bad20000000 0xf8fcf3f00000000d 0x9be3f3cfc0000000

def z22 : W := mkw 0xe500b40152826402 0x179402d0054a0990 0xc700f001e383f00d 0x471c03c0078e0fc0

def z23 : W := mkw 0x0800480156836c02 0x04200120055a0db0 0xb800cc01ff83fe2f 0x76e0033007fe0ff8

def z24 : W := mkw 0x020d001021281080 0x000834004084a042 0x471f307063fc71db 0xed1c7cc1c18ff1c7

def z25 : W := mkw 0xf4f2a2c1da52c10c 0xcfd3ca8b07694b04 0xb8e0c3819c038004 0x12e3830e06700e00

def z26 : W := mkw 0x00240091e062d184 0x4400900247818b46 0x00000001e063f1d0 0x4400000007818fc7

def z27 : W := mkw 0x3f4b5d2c00000010 0x90fd2d74b0000000 0x3f030c0e00000002 0x10fc0c3038000000

def z28 : W := mkw 0x0000000156836c02 0x04000000055a0db0 0x00000001ff83fe20 0x6400000007fe0ff8

def z29 : W := mkw 0x12ff0000a9780008 0xc04bfc0002a5e000 0x00ff0000007c0000 0x8003fc000001f000

def z30 : W := mkw 0x3f4b5d2c1b180018 0x90fd2d74b06c6000 0x3f030c0e1f9c0002 0x30fc0c30387e7000

def z31 : W := mkw 0x0000000000000000 0x0000000000000000 0x401c307000000009 0x890070c1c0000000

def z32 : W := mkw 0xc399b66400000000 0x0b0e66d990000000 0xc7fffffe0000000f 0x8b1ffffff8000000

def z33 : W := mkw 0xc3bdb6f7e1eef7c4 0x6f0ef6dbdf87bbdf 0xc7ffffffe3ffffff 0xef1fffffff8fffff

def z34 : W := mkw 0xd8f6ebdbec77dbc5 0x4f63dbaf6fb1df6f 0xf8fffffffc7fffff 0xffe3fffffff1ffff

def z35 : W := mkw 0x0800480004010800 0x0020012000100420 0xb800cc019c038e2f 0x76e0033006700e38

def z36 : W := mkw 0xe500b40152826402 0x179402d0054a0990 0x4700300063807000 0x011c00c0018e01c0

def z37 : W := mkw 0x3d625d8a9ed5af43 0x10f589762a7b56bd 0xbfe3cf8f9fff8fff 0xfeff8f3e3e7ffe3f

def z38 : W := mkw 0x0004001020201080 0x0000100040808042 0x00000000606071d0 0x44000000018181c7

def z39 : W := mkw 0xc0b00001c0400000 0x4302c00007010000 0x80e0000180000004 0x0203800006000000

def z40 : W := mkw 0x0004000021280000 0x000010000084a000 0x0000000063fc0000 0x60000000018ff000

def z41 : W := mkw 0xf6df000021280000 0x83db7c000084a000 0xffff000063fc000e 0xf3fffc00018ff000

def z42 : W := mkw 0x09005d2c00000010 0x10240174b0000000 0x00000c0e00000000 0x0000003038000000

def z43 : W := mkw 0xed00fc0000000000 0x13b403f000000000 0xff00fc000000000f 0x13fc03f000000000

def z44 : W := mkw 0x12db000000000000 0x804b6c0000000000 0x00ff000000000000 0x8003fc0000000000

def z45 : W := mkw 0x00240001fb780008 0x4000900007ede000 0x00000001fffc0000 0x6000000007fff000

def z46 : W := mkw 0xc090a2d00002d184 0x0f02428b40000b46 0xc0fcf3f00003f1dd 0x8f03f3cfc0000fc7

def z47 : W := mkw 0xfeffeb49fb780018 0xdbfbffad27ede000 0xffffc381fffc000e 0xf3ffff0e07fff000

def z48 : W := mkw 0x2400000012000000 0x0090000000480000 0x3f0000001f800002 0x30fc0000007e0000

def z49 : W := mkw 0x364b000000000000 0x80d92c0000000000 0x3f03000000000002 0x10fc0c0000000000

def z50 : W := mkw 0x0000000000000000 0x0000000000000000 0x00000000006001d9 0xcc00000000018007

def z51 : W := mkw 0x0000000000000000 0x0000000000000000 0x80e0c3800000000d 0x8a03830e00000000

def z52 : W := mkw 0xd8f6498bec758b41 0x4363d9262fb1d62d 0xf8ffcf8ffc7f8fff 0xffe3ff3e3ff1fe3f

def z53 : W := mkw 0xe400000152000000 0x0390000005480000 0xff000001ff80000e 0x73fc000007fe0000

def z54 : W := mkw 0x0309142400802400 0x000c245090020090 0x471f3c7e63807e2b 0xed1c7cf1f98e01f8

def z55 : W := mkw 0x030d143421a83480 0x200c3450d086a0d2 0x471c307063807000 0x011c70c1c18e01c0

def z56 : W := mkw 0xf6ffa2d1fb7ad18c 0xcfdbfe8b47edeb46 0xfffff3f1fffff1df 0xffffffcfc7ffffc7

def z57 : W := mkw 0x030d143621ac36c0 0x200c3450d886b0db 0x071f0c7e03fc0ff2 0xa81c7c31f80ff03f

def z58 : W := mkw 0xc0b4a2d1fb7ad18c 0x4f02d28b47edeb46 0xc0fcf3f1fffff1dd 0xef03f3cfc7ffffc7

def z59 : W := mkw 0x3fdb5f6c00000010 0x98ff6d7db0000000 0x3fff0ffe00000002 0x98fffc3ff8000000

def z60 : W := mkw 0xc000a00140024000 0x0700028005000900 0xc000f001e003f00d 0x470003c007800fc0

def z61 : W := mkw 0x0104143620a436c0 0x20041050d88290db 0x401c3c7e60607ff9 0xcd0070f1f98181ff

def z62 : W := mkw 0x124b000009180008 0x80492c0000246000 0x00030000001c0000 0x00000c0000007000

def z63 : W := mkw 0x3f6b5dae8c558b51 0x90fdad76ba31562d 0xbfe3cf8f9c7f8fff 0xfeff8f3e3e71fe3f

def z64 : W := mkw 0xe79db40173aa640a 0xd79e76d005cea990 0x471c300063807000 0x011c70c0018e01c0

def z65 : W := mkw 0xedb4fed1f6e3fd86 0x5fb6d3fb47db8ff6 0xfffcfff1ffe3ffff 0xfffff3ffc7ff8fff

def z66 : W := mkw 0x3e6b498a9f5d8b49 0x80f9ad262a7d762d 0xbfe3cf8f9fff8fff 0xfeff8f3e3e7ffe3f

def z67 : W := mkw 0xc0b402d1e0609184 0x4b02d00b47818246 0xc0fc03f1e06001dc 0xcb03f00fc7818007

def z68 : W := mkw 0x00200081c042c104 0x4400800207010b04 0x0000000180038000 0x0000000006000e00

def z69 : W := mkw 0xd8f6ebd9e062d184 0x4f63dbaf67818b46 0xf8ffffffe063f1df 0xdfe3ffffff818fc7

def z70 : W := mkw 0xfffbffee8c558b51 0x9bffefffba31562d 0xffffffff9c7f8fff 0xfffffffffe71fe3f

def z71 : W := mkw 0xef99fe6556836c12 0x9fbe67f9955a0db0 0xff1cfc71ff83fe2f 0x77fc73f1c7fe0ff8

def z72 : W := mkw 0xffdbff6d40024010 0x9fff6ffdb5000900 0xffffffffe003f00f 0xdfffffffff800fc0

def z73 : W := mkw 0x18f64bdaac759bc5 0x4863d92f6ab1d66f 0xb8ffcfff9c7f8fff 0xfee3ff3ffe71fe3f

def z74 : W := mkw 0x0000a2d00002d184 0x0c00028b40000b46 0x0000f3f00003f1d1 0x0c0003cfc0000fc7

def z75 : W := mkw 0xfffffc01fffb6c0a 0xd7fffff007ffedb0 0xfffffc01fffffe2f 0xf7fffff007fffff8

def z76 : W := mkw 0x09005dbe0485bfc1 0x20240176f81216ff 0x0000fffe0003fff1 0x0c0003fff8000fff

def z77 : W := mkw 0x01001436008436c0 0x20040050d80210db 0x00003c7e00007ff1 0x0c0000f1f80001ff

def z78 : W := mkw 0xf4f20001da500008 0xc3d3c80007694000 0xb8e000019c000004 0x12e3800006700000

def z79 : W := mkw 0x0020008080408100 0x0000800202010204 0x80e0c381806381dd 0xce03830e06018e07

def z80 : W := mkw 0x1842490a0c150a41 0x0061092428305429 0x38030c0e1c1c0e22 0x30e00c3038707038

def z81 : W := mkw 0xfeff498bff7d8b49 0xc3fbfd262ffdf62d 0xffffcf8fffff8fff 0xffffff3e3ffffe3f

def z82 : W := mkw 0xfffffed1fffbfd8e 0xdffffffb47ffeff6 0xfffffff1ffffffff 0xffffffffc7ffffff

def z83 : W := mkw 0x020d000021280000 0x000834000084a000 0x471f000063fc000a 0xe11c7c00018ff000

def z84 : W := mkw 0x0900fc0004836c02 0x142403f000120db0 0x0000fc000003fe21 0x040003f000000ff8

def z85 : W := mkw 0xfdf2fc01ded36c0a 0xd7f7cbf0077b4db0 0xffe0fc01ff83fe2f 0x77ff83f007fe0ff8

def z86 : W := mkw 0x0004001221ac36c0 0x200010004886b0db 0x0000000063fc7ff0 0x64000000018ff1ff

def z87 : W := mkw 0xc090a24000000000 0x0b02428900000000 0xc0fcf3f00000000d 0x8b03f3cfc0000000

def z88 : W := mkw 0xfffbffefded7ef53 0x9fffefffbf7b5fbd 0xffffffffffffffff 0xffffffffffffffff

def z89 : W := mkw 0xc0b4a2d0a0609184 0x4b02d28b42818246 0xc0fcf3f0006001dd 0x8b03f3cfc0018007

def z90 : W := mkw 0x020d001221ac36c0 0x200834004886b0db 0x471f000063fc7ffa 0xe51c7c00018ff1ff

def z91 : W := mkw 0x0100140000802400 0x0004005000020090 0x47003c0063807e2b 0x651c00f0018e01f8

def z92 : W := mkw 0x0800490a04050a41 0x0020012428101429 0x00000c0e00000e20 0x0000003038000038

def z93 : W := mkw 0xc0b4a251e0625084 0x4f02d28947818942 0xc0fc3071e060700c 0xc303f0c1c78181c0

def z94 : W := mkw 0xffdbffee04058b51 0x9bff6fffb810162d 0xfffffffe00038fff 0x9ffffffff8000e3f

def z95 : W := mkw 0x2d005c0000000000 0x10b4017000000000 0x3f000c0000000002 0x10fc003000000000

def z96 : W := mkw 0x0900fd8a0487ef43 0x142403f628121fbd 0x0000ff8e0003fff1 0x0c0003fe38000fff

def z97 : W := mkw 0xe7bdb6f5e062d194 0xdf9ef6dbd7818b46 0xc7fcf3f1e063f1dd 0xcf1ff3cfc7818fc7

def z98 : W := mkw 0x126f0000a9780000 0x0049bc0002a5e000 0xffff0001fffc000e 0xf3fffc0007fff000

def z99 : W := mkw 0x1b6f5dbeadfdbfc1 0x206dbd76fab7f6ff 0xffffffffffffffff 0xffffffffffffffff

def z100 : W := mkw 0xe400000152000000 0x0390000005480000 0x4700000063800000 0x011c0000018e0000

def z101 : W := mkw 0x36ff0000bb780008 0xc0dbfc0002ede000 0x3fff00001ffc0002 0xb0fffc00007ff000

def z102 : W := mkw 0xc990ff6c00000010 0x1b2643fdb0000000 0xc0fcfffe0000000d 0x8b03f3fff8000000

def z103 : W := mkw 0xf6ff0091fb7ad18c 0xc7dbfc0247edeb46 0xffff0001fffff1de 0xf7fffc0007ffffc7

def z104 : W := mkw 0xe799b66552826412 0x9f9e66d9954a0990 0x471c307063807000 0x011c70c1c18e01c0

def z105 : W := mkw 0xf6fb0001db580008 0xc3dbec00076d6000 0xbfe300019f9c0006 0x32ff8c00067e7000

def z106 : W := mkw 0xfffffd8bffffef4b 0xd7fffff62fffffbd 0xffffff8fffffffff 0xfffffffe3fffffff

def z107 : W := mkw 0x1862498a8c558b41 0x006189262a31562d 0x38e30f8e1c7c0ff2 0xb8e38c3e3871f03f

def z108 : W := mkw 0xe6bd0001f3680008 0xc39af40007cda000 0xc7fc0001e3e0000c 0xc31ff000078f8000

def z109 : W := mkw 0x00240083ff7d8b49 0x400090020ffdf62d 0x00000001ffff8ff0 0x6400000007fffe3f

def z110 : W := mkw 0xf7ffb6f7fbfef7cc 0xefdffedbdfeffbdf 0xffffffffffffffff 0xffffffffffffffff

def z111 : W := mkw 0xffdbff6c1b180018 0x9bff6ffdb06c6000 0xfffffffe1f9c000f 0xbbfffffff87e7000

def z112 : W := mkw 0x186249888c518901 0x0061892622314624 0xb8e0c3819c038004 0x12e3830e06700e00

def z113 : W := mkw 0xfd62fd8bded7ef43 0x17f58bf62f7b5fbd 0xffe3ff8fffffffff 0xffff8ffe3fffffff

def z114 : W := mkw 0x12ff03fca0609194 0xc84bfc0ff2818246 0x00ff03fe006001d0 0x8803fc0ff8018007

def z115 : W := mkw 0x00240001fffb6c0a 0x4400900007ffedb0 0x00000001fffffe20 0x6400000007fffff8

def z116 : W := mkw 0x030d143777af7ec2 0x240c3450dddebdfb 0x471f3c7ffffffffb 0xed1c7cf1ffffffff

def z117 : W := mkw 0xd0f60001e8700000 0x4343d80007a1c000 0xf8ff0001fc7c000e 0xf3e3fc0007f1f000

def z118 : W := mkw 0xe79d143773ac36c8 0xe39e7450ddceb0db 0x471f3c7e63fc7ffb 0xed1c7cf1f98ff1ff

def z119 : W := mkw 0x2d005c0016812c02 0x10b40170005a04b0 0x3f000c001f800e22 0x30fc0030007e0038

def z120 : W := mkw 0x00240090a0609184 0x4000900242818246 0x00000000006001d0 0x0000000000018007

def z121 : W := mkw 0xe490000152000008 0xc392400005480000 0x0000000000000000 0x0000000000000000

def z122 : W := mkw 0x0209000000000000 0x0008240000000000 0x471f00000000000a 0x811c7c0000000000

def z123 : W := mkw 0x0800498a04058b41 0x002001262810162d 0x0000cf8e00038ff1 0x0c00033e38000e3f

def z124 : W := mkw 0xc094a25020201080 0x0b02528940808042 0xc0fcf3f0606071dd 0xcf03f3cfc18181c7

def z125 : W := mkw 0x0000000000000000 0x0000000000000000 0xb80000019c00000e 0x72e0000006700000

def z126 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0xff00f001ff83f004 0x13fc03c007fe0fc0

def z127 : W := mkw 0x0000000200040240 0x0000000008001009 0x00000c0e00000ff1 0x0c0000303800003f

def z128 : W := mkw 0xc3bdb6f5e1eaf584 0x6f0ef6dbd787abd6 0xc7fcf3f1e3e3f1dd 0xcf1ff3cfc78f8fc7

def z129 : W := mkw 0x2d005c0016812c02 0x10b40170005a04b0 0xbf00cc019f838e2f 0x76fc0330067e0e38

def z130 : W := mkw 0xec00480156010800 0x03b0012005580420 0xff00cc01ff838e2f 0x77fc033007fe0e38

def z131 : W := mkw 0x0090024000000000 0x0802400900000000 0x00fc03f000000000 0x8803f00fc0000000

def z132 : W := mkw 0x1062000088500000 0x0041880002214000 0xb8e300019c7c000e 0xf2e38c000671f000

def z133 : W := mkw 0x00b402d0a0609184 0x4802d00b42818246 0x00fc03f0006001d0 0x8803f00fc0018007

def z134 : W := mkw 0xf64b00015b180008 0x83d92c00056c6000 0xff030001ff9c000e 0x73fc0c0007fe7000

def z135 : W := mkw 0xc0b4a2d3e066d3c4 0x4f02d28b4f819b4f 0xc0ffffffe07fffff 0xef03ffffff81ffff

def z136 : W := mkw 0x1062018a88548341 0x004188062a21520d 0x00e3038e007c01d0 0x88038c0e3801f007

def z137 : W := mkw 0x020d0002212c0240 0x000834000884b009 0x471f0c0e63fc0ffb 0xed1c7c30398ff03f

def z138 : W := mkw 0x0004001020201080 0x0000100040808042 0x001c0070006001d0 0x88007001c0018007

def z139 : W := mkw 0xc0b40011e0601080 0x4302d00047818042 0xc0fc3071e06071dd 0xcf03f0c1c78181c7

def z140 : W := mkw 0xfcd2eb4800000010 0x9bf34bad20000000 0xb8e0c38000000004 0x12e3830e00000000

def z141 : W := mkw 0x030d143421a83480 0x200c3450d086a0d2 0x471c307063e071d9 0xcd1c70c1c18f81c7

def z142 : W := mkw 0x0020000088500000 0x0000800002214000 0x000000019c7c0000 0x600000000671f000

def z143 : W := mkw 0xf6ffa2d1e062d184 0xcfdbfe8b47818b46 0xfffff3f1e063f1df 0xdfffffcfc7818fc7

def z144 : W := mkw 0xffdfff6c21280010 0x9bff7ffdb084a000 0xfffffffe63fc000f 0xfbfffffff98ff000

def z145 : W := mkw 0x1842490800000000 0x0061092420000000 0x38030c0e00000002 0x10e00c3038000000

def z146 : W := mkw 0x030d143421a83480 0x200c3450d086a0d2 0x471f3c7e6380700b 0x891c7cf1f98e01c0

def z147 : W := mkw 0xff6ffdbfffffffc3 0x37fdbff6ffffffff 0xffffffffffffffff 0xffffffffffffffff

def z148 : W := mkw 0xd8f2ebcbcc57cb45 0x4f63cbaf2f315f2d 0xb8e3cf8f9c7f8fff 0xfee38f3e3e71fe3f

def z149 : W := mkw 0x1862498a8c558b41 0x006189262a31562d 0xb8e3c38f9c7f81d4 0x9ae38f0e3e71fe07

def z150 : W := mkw 0xc090a24000000000 0x0b02428900000000 0x401c307000000000 0x010070c1c0000000

def z151 : W := mkw 0x0800498a04058b41 0x002001262810162d 0xb800cf8f9c038fff 0x7ee0033e3e700e3f

def z152 : W := mkw 0xc1b4b6f7e0e6f7c4 0x6f06d2dbdf839bdf 0xc0fcffffe063fffd 0xcf03f3ffff818fff

def z153 : W := mkw 0xc094a25160225084 0x4f02528945808942 0x401c307060007000 0x010070c1c18001c0

def z154 : W := mkw 0x0100142600842640 0x2004005098021099 0x00000c0e00000e20 0x0000003038000038

def z155 : W := mkw 0xc024a091e062d184 0x4700928247818b46 0xc000f001e063f1dd 0x470003c007818fc7

def z156 : W := mkw 0xf6ffa2c1fb7ac10c 0xcfdbfe8b07edeb04 0xffffc381ffff800e 0xf3ffff0e07fffe00

def z157 : W := mkw 0xe69d000173280008 0xc39a740005cca000 0x471c000063800000 0x011c7000018e0000

def z158 : W := mkw 0x10d2034800000010 0x8843480d20000000 0x00e0038000000000 0x0003800e00000000

def z159 : W := mkw 0xffdbff6e00040250 0x9bff6ffdb8001009 0xfffffffe007c0fff 0xfffffffff801f03f

def z160 : W := mkw 0xc0b0a2c1c042c104 0x4f02c28b07010b04 0xc0e0f381e003f00d 0x470383ce07800fc0

def z161 : W := mkw 0x3f4b5d2c00000010 0x90fd2d74b0000000 0xbfe3cf8e0000000f 0x9aff8f3e38000000

def z162 : W := mkw 0xd8f2ebca8c558b41 0x0b63cbaf2a31562d 0xf8ffffff9c7f8fff 0xffe3fffffe71fe3f

def z163 : W := mkw 0x0309142400000000 0x000c245090000000 0x471f3c7e0000000b 0x891c7cf1f8000000

def z164 : W := mkw 0x1842490800000000 0x0061092420000000 0xb8e3cf8e0000000f 0x9ae38f3e38000000

def z165 : W := mkw 0x0004001020201080 0x0000100040808042 0x401c3070606071d9 0xcd0070c1c18181c7

def z166 : W := mkw 0x1842490a0c150a41 0x0061092428305429 0x38030c0e1c7c0ffb 0xfce00c303871f03f

def z167 : W := mkw 0xf4f6a2d1fa72d18c 0xcfd3da8b47e9cb46 0xf8fcf3f1fc63f1dd 0xdfe3f3cfc7f18fc7

def z168 : W := mkw 0xf6db000000000000 0x83db6c0000000000 0xffff00000000000e 0x93fffc0000000000

def z169 : W := mkw 0xef0dfc3577ab7c82 0x37bc37f0d5deadf2 0xff1cfc71ff83fe2f 0x77fc73f1c7fe0ff8

def z170 : W := mkw 0xed00fc3756877ec2 0x37b403f0dd5a1dfb 0xff00fc7fff83ffff 0x7ffc03f1fffe0fff

def z171 : W := mkw 0x1842490804010800 0x0061092420100420 0xb8e3cf8f9c038e2f 0xfee38f3e3e700e38

def z172 : W := mkw 0x0104143621ac36c0 0x20041050d886b0db 0x00003c7e63fc7ff1 0x6c0000f1f98ff1ff

def z173 : W := mkw 0xe60d000173280000 0x0398340005cca000 0xff1f0001fffc000e 0xf3fc7c0007fff000

def z174 : W := mkw 0xef0dfc3777af7ec2 0x37bc37f0dddebdfb 0xff1ffc7fffffffff 0xfffc7ff1ffffffff

def z175 : W := mkw 0xffdfff7e21ac36d0 0xbbff7ffdf886b0db 0xfffffffe63fc7fff 0xfffffffff98ff1ff

def z176 : W := mkw 0x00200083ded7ef43 0x040080020f7b5fbd 0x00000001fffffff0 0x6400000007ffffff

def z177 : W := mkw 0x1adb4b6c00000010 0x886b6d2db0000000 0xb8ffcffe0000000f 0x9ae3ff3ff8000000

def z178 : W := mkw 0xc0b4a2d1f6e3fd86 0x4f02d28b47db8ff6 0xc0fcf3f1ffe3fffd 0xef03f3cfc7ff8fff

def z179 : W := mkw 0x1862498a8c558b41 0x006189262a31562d 0xb8e0cf8f9c038ff5 0x1ee3833e3e700e3f

def z180 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0x47ff000063fc0000 0x811ffc00018ff000

def z181 : W := mkw 0xc000000140000000 0x0300000005000000 0xc0000001e000000c 0x4300000007800000

def z182 : W := mkw 0xfcf2498bde558b49 0xc3f3c9262f79562d 0xb8e3cf8f9c7f8fff 0xfee38f3e3e71fe3f

def z183 : W := mkw 0xfd42fd0956836c02 0x17f50bf4255a0db0 0xffe3ff8fff83fe2f 0xffff8ffe3ffe0ff8

def z184 : W := mkw 0xffdb5d2c00000010 0x93ff6d74b0000000 0xffff0c0e0000000e 0x93fffc3038000000

def z185 : W := mkw 0x0900ff6c00000010 0x182403fdb0000000 0x0000fffe00000001 0x080003fff8000000

def z186 : W := mkw 0xffffff6dfb780018 0xdbfffffdb7ede000 0xfffffffffffc000f 0xfbfffffffffff000

def z187 : W := mkw 0x002000828c558b41 0x000080020a31562d 0x000000019c7f8ff0 0x640000000671fe3f

def z188 : W := mkw 0x1862498a8c558b41 0x006189262a31562d 0x38030c0f9c7f8ff2 0x74e00c303e71fe3f

def z189 : W := mkw 0xd2ffa2d1e97ad18c 0xcf4bfe8b47a5eb46 0xc0fff3f1e07ff1dd 0xcf03ffcfc781ffc7

def z190 : W := mkw 0x0104141221ac36c0 0x200410504886b0db 0x47003c0063fc7ffb 0x651c00f0018ff1ff

def z191 : W := mkw 0xfcf6ebd9e062d194 0xdff3dbaf67818b46 0xf8fcf3f1e063f1dd 0xdfe3f3cfc7818fc7

def z192 : W := mkw 0x10660001fb780008 0x4041980007ede000 0xb8e30001fffc000e 0xf2e38c0007fff000

def z193 : W := mkw 0x0104141020a03480 0x00041050408280d2 0x471c3c7063e07ffb 0xed1c70f1c18f81ff

def z194 : W := mkw 0xc000a00000000000 0x0300028000000000 0xc000f0000000000d 0x030003c000000000

def z195 : W := mkw 0xf6db036c00000010 0x8bdb6c0db0000000 0xffff03fe0000000e 0x9bfffc0ff8000000

def z196 : W := mkw 0xe5b4b6d1f2e2f586 0x5f96d2db47cb8bd6 0xc7fcf3f1e3e3f1dd 0xcf1ff3cfc78f8fc7

def z197 : W := mkw 0x030d143621ac36c0 0x200c3450d886b0db 0x471c3c7e63807ff1 0x0d1c70f1f98e01ff

def z198 : W := mkw 0xed90fe4156836c02 0x1fb643f9055a0db0 0xfffcfff1ff83fe2f 0xfffff3ffc7fe0ff8

def z199 : W := mkw 0xc0b0a2c1c042c104 0x4f02c28b07010b04 0x80e0c381806381dd 0xce03830e06018e07

def z200 : W := mkw 0xfcf2eb49da500018 0xdbf3cbad27694000 0xb8e0c3819c000004 0x12e3830e06700000

def z201 : W := mkw 0x12ff036ca9780018 0xc84bfc0db2a5e000 0x00ff03fe007c0000 0x8803fc0ff801f000

def z202 : W := mkw 0xf7dbb76c00000010 0x9bdf6eddb0000000 0x47ff33fe00000000 0x891ffccff8000000

def z203 : W := mkw 0xe6bda2d1f36ad18c 0xcf9af68b47cdab46 0xc7fcf3f1e3e3f1dd 0xcf1ff3cfc78f8fc7

def z204 : W := mkw 0x0820498a84458b41 0x002081262a11162d 0x80e0cf8f80638ffd 0xce03833e3e018e3f

def z205 : W := mkw 0xc0b40091e062d184 0x4702d00247818b46 0xc0fc0001e063f1dc 0xc703f00007818fc7

def z206 : W := mkw 0x1b4b5d2e0d9d2e41 0x206d2d74b83674b9 0x3f030c0e1f9c0e22 0x30fc0c30387e7038

def z207 : W := mkw 0x00240092adfdbfc1 0x200090024ab7f6ff 0x00000001fffffff0 0x6400000007ffffff

def z208 : W := mkw 0x0000000000000000 0x0000000000000000 0x470000006380000a 0x611c0000018e0000

def z209 : W := mkw 0xe699000000000000 0x839a640000000000 0x471c000000000000 0x011c700000000000

def z210 : W := mkw 0x03091436018c36c0 0x200c2450d80630db 0x07033c7e039c7ff3 0x2c1c0cf1f80e71ff

def z211 : W := mkw 0x1042010800000000 0x0041080420000000 0x00e3038e00000000 0x88038c0e38000000

def z212 : W := mkw 0x0100140000802400 0x0004005000020090 0x4700300063807000 0x011c00c0018e01c0

def z213 : W := mkw 0xe500140152802400 0x03940050054a0090 0xff003c01ff807e2f 0x77fc00f007fe01f8

def z214 : W := mkw 0x366b00009b580008 0x80d9ac00026d6000 0xbfe300019ffc000e 0xf2ff8c00067ff000

def z215 : W := mkw 0x0000000004010800 0x0000000000100420 0x000000019c038e20 0x6400000006700e38

def z216 : W := mkw 0xf7ffb665fb780018 0xdbdffed997ede000 0xffff3071fffc000e 0xf3fffcc1c7fff000

def z217 : W := mkw 0x00040012212c12c0 0x200010004884b04b 0x00000000007c01d0 0x000000000001f007

def z218 : W := mkw 0xe79d143573a83488 0xe39e7450d5cea0d2 0x471c307063807000 0x011c70c1c18e01c0

def z219 : W := mkw 0x022d0001fb780008 0x4008b40007ede000 0x471f0001fffc000a 0xe11c7c0007fff000

def z220 : W := mkw 0x1bdbff6c00000010 0x986f6ffdb0000000 0x00fffffe00000001 0x8803fffff8000000

def z221 : W := mkw 0xffdfff7c20201090 0x9bff7ffdf0808042 0xfffffffe606071df 0xdffffffff98181c7

def z222 : W := mkw 0x0100b40000826402 0x140402d000020990 0x0000300000007000 0x000000c0000001c0

def z223 : W := mkw 0x12fb03ee88548351 0x884bec0fba21520d 0x00ff03fe007c01d0 0x8803fc0ff801f007

def z224 : W := mkw 0x0000000016812c02 0x00000000005a04b0 0x000000001f800e20 0x20000000007e0038

def z225 : W := mkw 0x03091426018c2640 0x200c245098063099 0x471f3c7e039c0e2b 0xa91c7cf1f80e7038

def z226 : W := mkw 0xc000a2d14002d184 0x0f00028b45000b46 0xc000f3f1e003f1dd 0x4f0003cfc7800fc7

def z227 : W := mkw 0xfcf24989de518909 0xc3f3c92627794624 0xb8e0c3819c038004 0x12e3830e06700e00

def z228 : W := mkw 0xe4240001fb780008 0x4390900007ede000 0xff000001fffc000e 0x73fc000007fff000

def z229 : W := mkw 0xf7df143621ac36c0 0xa3df7c50d886b0db 0xffff3c7e63fc7fff 0xfffffcf1f98ff1ff

def z230 : W := mkw 0x0000000200040240 0x0000000008001009 0x00030c0e007c0ffb 0xec000c303801f03f

def z231 : W := mkw 0xef99fe6400000010 0x9bbe67f990000000 0xff1cfc700000000f 0x13fc73f1c0000000

def z232 : W := mkw 0xed00ff6d56836c12 0x1fb403fdb55a0db0 0xff00ffffff83fe2f 0x7ffc03fffffe0ff8

def z233 : W := mkw 0x2d005c0016812c02 0x10b40170005a04b0 0x7f003c007f807e2b 0x75fc00f001fe01f8

def z234 : W := mkw 0x03091426018c2640 0x200c245098063099 0x07030c0e03fc0ffb 0xec1c0c30380ff03f

def z235 : W := mkw 0x0000000000000000 0x0000000000000000 0x00000c0000000e2b 0x6400003000000038

def z236 : W := mkw 0xffdfff7c21a83490 0xbbff7ffdf086a0d2 0xfffffffe6380700f 0x9bfffffff98e01c0

def z237 : W := mkw 0x1866499aac759bc1 0x006199266ab1d66f 0xf8fffffffc7fffff 0xffe3fffffff1ffff

def z238 : W := mkw 0xf6ff0081fb788108 0xc3dbfc0207ede204 0xffffc381ffff81df 0xffffff0e07fffe07

def z239 : W := mkw 0xedb4fed1e062d184 0x5fb6d3fb47818b46 0xfffcfff1e063f1df 0xdffff3ffc7818fc7

def z240 : W := mkw 0x0100140000802400 0x0004005000020090 0x00003c0000007e21 0x040000f0000001f8

def z241 : W := mkw 0x0900fc3604877ec2 0x342403f0d8121dfb 0x0000fc7e0003fff1 0x0c0003f1f8000fff

def z242 : W := mkw 0xf6ffa001fb7a4008 0xc7dbfe8007ede900 0xfffff001fffff00f 0xf7ffffc007ffffc0

def z243 : W := mkw 0xfeffebdbff7fdbcd 0xcffbffaf6ffdff6f 0xffffffffffffffff 0xffffffffffffffff

def z244 : W := mkw 0xef0dfc3621ac36c0 0x33bc37f0d886b0db 0xff1ffc7e63fc7fff 0xfffc7ff1f98ff1ff

def z245 : W := mkw 0x0000000156034802 0x0400000005580d20 0x000000019c038000 0x0000000006700e00

def z246 : W := mkw 0xd8f2ebc9cc53c905 0x4f63cbaf27314f24 0xb8e0c3819c038004 0x12e3830e06700e00

def z247 : W := mkw 0x0309142600040240 0x000c245098001009 0x471f3c7e007c0ffb 0xed1c7cf1f801f03f

def z248 : W := mkw 0xfcf2ebc88c518911 0x9bf3cbaf22314624 0xb8e0c3819c038004 0x12e3830e06700e00

def z249 : W := mkw 0x000000001b180008 0x00000000006c6000 0x000000001f9c0000 0x20000000007e7000

def z250 : W := mkw 0xfffbff6dda500018 0xdbffeffdb7694000 0xffffffff9c00000f 0x9bfffffffe700000

def z251 : W := mkw 0xf6fb000088500000 0x83dbec0002214000 0xffff00019c7c000e 0xf3fffc000671f000

def z252 : W := mkw 0xe400a00152024000 0x0790028005480900 0xff00f001ff83f00f 0x77fc03c007fe0fc0

def z253 : W := mkw 0xffdbfffc0002d194 0x9fff6ffff0000b46 0xfffffffe0003f1df 0x9ffffffff8000fc7

def z254 : W := mkw 0x00b4a2d0a062d184 0x4c02d28b42818b46 0x00fcf3f00063f1d1 0x8c03f3cfc0018fc7

def z255 : W := mkw 0xffdbff7e008436d0 0xbbff6ffdf80210db 0xfffffffe00007fff 0x9ffffffff80001ff

def z256 : W := mkw 0x0024a2d1e062d184 0x4c00928b47818b46 0x0000f3f1e063f1d1 0x4c0003cfc7818fc7

def z257 : W := mkw 0xffffffffe1eef7d4 0xffffffffff87bbdf 0xffffffffe3ffffff 0xffffffffff8fffff

def z258 : W := mkw 0x3f4b5d2c00000010 0x90fd2d74b0000000 0x7f1f3c7e0000000b 0x99fc7cf1f8000000

def z259 : W := mkw 0xf7ff1437fbfc36c8 0xe3dffc50dfeff0db 0xffff3c7ffffc7fff 0xfffffcf1fffff1ff

def z260 : W := mkw 0xfedbeb4800000010 0x9bfb6fad20000000 0xffffc3800000000e 0x93ffff0e00000000

def z261 : W := mkw 0x1042000008100000 0x0041080000204000 0x380300001c1c0002 0x30e00c0000707000

def z262 : W := mkw 0x3d425d0a1e952e43 0x10f50974287a54b9 0x3f030c0e1f9c0e22 0x30fc0c30387e7038

def z263 : W := mkw 0xed24fc01fffb6c0a 0x57b493f007ffedb0 0xff00fc01fffffe2f 0x77fc03f007fffff8

def z264 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0xbf00cc019f838e26 0x32fc0330067e0e38

def z265 : W := mkw 0xfd42fd0800000000 0x13f50bf420000000 0xffe3ff8e0000000f 0x9bff8ffe38000000

def z266 : W := mkw 0xfdf6ffdbfef7ffc7 0x5ff7dbff6ffbdfff 0xffffffffffffffff 0xffffffffffffffff

def z267 : W := mkw 0x0004001221ac36c0 0x200010004886b0db 0x401c307063fc7ff9 0xed0070c1c18ff1ff

def z268 : W := mkw 0x1aff498aad7d8b49 0xc06bfd262ab5f62d 0xb8ffcf8f9c7f8fff 0xfee3ff3e3e71fe3f

def z269 : W := mkw 0xe490a24000000010 0x9b92428900000000 0x0000000000000000 0x0000000000000000

def z270 : W := mkw 0xfedbeb6c00000010 0x9bfb6fadb0000000 0xb8ffc3fe00000004 0x9ae3ff0ff8000000

def z271 : W := mkw 0x0800480004010800 0x0020012000100420 0x0000cc0000038e21 0x0400033000000e38

def z272 : W := mkw 0xffdfff7e212c12d0 0xbbff7ffdf884b04b 0xfffffffe007c01df 0x9bfffffff801f007

def z273 : W := mkw 0xed90fe4000000000 0x1bb643f900000000 0xfffcfff00000000f 0x9bfff3ffc0000000

def z274 : W := mkw 0x0900ff6c04836c12 0x1c2403fdb0120db0 0x0000fffe0003fe21 0x0c0003fff8000ff8

def z275 : W := mkw 0xe400000156836c02 0x07900000055a0db0 0xff000001ff83fe2e 0x77fc000007fe0ff8

def z276 : W := mkw 0x1a6f49bead7d9bc1 0x2069bd26fab5f66f 0xb8ffcfff9c7f8fff 0xfee3ff3ffe71fe3f

def z277 : W := mkw 0x1062008088508100 0x0041880202214204 0xb8e3c3819c7f81df 0xfee38f0e0671fe07

def z278 : W := mkw 0x00240093e1eef7c4 0x640090024f87bbdf 0x00000001e3fffff0 0x64000000078fffff

def z279 : W := mkw 0xe69d000173280008 0xc39a740005cca000 0xff1c0001ff80000e 0x73fc700007fe0000

def z280 : W := mkw 0xfcd2eb4800000010 0x9bf34bad20000000 0xb8e3cf8e0000000f 0x9ae38f3e38000000

def z281 : W := mkw 0x0100140000000000 0x0004005000000000 0x47003c000000000b 0x011c00f000000000

def z282 : W := mkw 0xffdbff6e0c150a51 0x9bff6ffdb8305429 0xfffffffe1c1c0e2f 0xbbfffffff8707038

def z283 : W := mkw 0xc39db67621ac36c0 0x2b0e76d9d886b0db 0xc7fffffe63fc7fff 0xef1ffffff98ff1ff

def z284 : W := mkw 0x1062000088500000 0x0041880002214000 0xb8e000019c000004 0x12e3800006700000

def z285 : W := mkw 0x13db176c00000010 0x884f6c5db0000000 0x47ff3ffe0000000b 0x891ffcfff8000000

def z286 : W := mkw 0x2500140012802402 0x10940050004a0090 0x0700000003800000 0x001c0000000e0000

def z287 : W := mkw 0x344200001a100008 0x80d1080000684000 0x380000001c000000 0x10e0000000700000

def z288 : W := mkw 0x0000000000000000 0x0000000000000000 0x00030c0e0000000b 0x88000c3038000000

def z289 : W := mkw 0x0900fed00483fd86 0x1c2403fb40120ff6 0x0000fff00003fff1 0x0c0003ffc0000fff

def z290 : W := mkw 0x0900ff7e008436d0 0x382403fdf80210db 0x0000fffe00007ff1 0x0c0003fff80001ff

def z291 : W := mkw 0x030d143421a83480 0x200c3450d086a0d2 0x471c3c7063807e2b 0x651c70f1c18e01f8

def z292 : W := mkw 0xc0b40001e0600000 0x4302d00007818000 0xc0fc0001e060000c 0xc303f00007818000

def z293 : W := mkw 0xffdbff6d52826412 0x9fff6ffdb54a0990 0xfffffffe6380700f 0x9bfffffff98e01c0

def z294 : W := mkw 0x00000012008436c0 0x20000000480210db 0x0000000000007ff0 0x04000000000001ff

def z295 : W := mkw 0x01001436008436c0 0x20040050d80210db 0x47003c7e63807ffb 0x6d1c00f1f98e01ff

def z296 : W := mkw 0x12df037e212c12d0 0xa84b7c0df884b04b 0x00ff03fe007c01d0 0x8803fc0ff801f007

def z297 : W := mkw 0x1062000088500000 0x0041880002214000 0x00e30000007c0000 0x80038c000001f000

def z298 : W := mkw 0xc0b4a241e0600000 0x4b02d28907818000 0xc0fcf3f1e060000d 0xcb03f3cfc7818000

def z299 : W := mkw 0xec00e80156034802 0x17b003a005580d20 0xb800cc019c038e2f 0x76e0033006700e38

def z300 : W := mkw 0x020d000021280000 0x000834000084a000 0x471c000063800000 0x011c7000018e0000

def z301 : W := mkw 0xe500b40152826402 0x179402d0054a0990 0x47003c0063807e2b 0x651c00f0018e01f8

def z302 : W := mkw 0x00b402d0a0609184 0x4802d00b42818246 0x40fc33f0606071d9 0xcd03f0cfc18181c7

def z303 : W := mkw 0xfeffe801ff7b480a 0xd7fbffa007fded20 0xffffc001ffff800e 0xf3ffff0007fffe00

def z304 : W := mkw 0x0299026400000010 0x880a640990000000 0x001c007000000000 0x00007001c0000000

def z305 : W := mkw 0xed005c0156812c02 0x13b40170055a04b0 0xff000c01ff800e2e 0x73fc003007fe0038

def z306 : W := mkw 0xfeff4989ff798909 0xc3fbfd2627fde624 0xffffc381ffff800e 0xf3ffff0e07fffe00

def z307 : W := mkw 0xf7ff1401fbf82408 0xc3dffc5007efe090 0xffff3c01fffc7e2f 0xf7fffcf007fff1f8

def z308 : W := mkw 0xf4620001da500000 0x03d1880007694000 0xffe30001fffc000e 0xf3ff8c0007fff000

def z309 : W := mkw 0xd862e98bcc57cb41 0x07618ba62f315f2d 0xf8e3ff8ffc7fffff 0xffe38ffe3ff1ffff

def z310 : W := mkw 0xffff5d2dfb780018 0xd3fffd74b7ede000 0xffff0c0ffffc000e 0xf3fffc303ffff000

def z311 : W := mkw 0x0000a00000024000 0x0400028000000900 0x0000f0000003f001 0x040003c000000fc0

def z312 : W := mkw 0xf6ff02d1fb78918c 0xcbdbfc0b47ede246 0xffff03f1fffc01de 0xfbfffc0fc7fff007

def z313 : W := mkw 0x1b4b5d2c00000000 0x006d2d74b0000000 0xfffffffe0000000f 0x9bfffffff8000000

def z314 : W := mkw 0xf6ffa251fb7a508c 0xcfdbfe8947ede942 0xffff3071fffc700e 0xf3fffcc1c7fff1c0

def z315 : W := mkw 0x1062018a8c558b41 0x004188062a31562d 0x00e3038f9c7f8ff0 0xec038c0e3e71fe3f

def z316 : W := mkw 0xf6ff036dfb780018 0xcbdbfc0db7ede000 0xffff03fffffc000e 0xfbfffc0ffffff000

def z317 : W := mkw 0x0209000001080000 0x0008240000042000 0x07030000039c0002 0x201c0c00000e7000

def z318 : W := mkw 0xef09fc2556836c02 0x17bc27f0955a0db0 0xff1ffc7fff83fe2f 0xfffc7ff1fffe0ff8

def z319 : W := mkw 0xf6df000173280008 0xc3db7c0005cca000 0xffff00006380000e 0x93fffc00018e0000

def z320 : W := mkw 0xffdbff6d52000010 0x9bff6ffdb5480000 0xffffffffff80000f 0xfbfffffffffe0000

def z321 : W := mkw 0xffdbfc0156836c02 0x97ff6ff0055a0db0 0xfffffc01ff83fe2f 0xf7fffff007fe0ff8

def z322 : W := mkw 0xc2bda2d1e16ad184 0x4f0af68b4785ab46 0xc7fff3f1e3fff1df 0xef1fffcfc78fffc7

def z323 : W := mkw 0xc0b0a2d1c042d184 0x4f02c28b47010b46 0x80e0f3f18003f1d5 0x0e0383cfc6000fc7

def z324 : W := mkw 0xfefb498a8c558b41 0x83fbed262a31562d 0xffffcf8f9c7f8fff 0xffffff3e3e71fe3f

def z325 : W := mkw 0xfcf2ebc9c042c114 0xdff3cbaf27010b04 0xb8e0c38180038004 0x12e3830e06000e00

def z326 : W := mkw 0xffdbff6c00802410 0x9bff6ffdb0020090 0xfffffffe63807e2f 0xfffffffff98e01f8

def z327 : W := mkw 0xc020a081c042c100 0x0700828207010b04 0xc0e0f381e063f1dd 0xcf0383ce07818fc7

def z328 : W := mkw 0xfffffffdfb7ad19c 0xdffffffff7edeb46 0xfffffffffffff1df 0xffffffffffffffc7

def z329 : W := mkw 0xed00fc0016812c02 0x13b403f0005a04b0 0xff00fc001f800e2f 0x33fc03f0007e0038

def z330 : W := mkw 0xffdbff6c04836c12 0x9fff6ffdb0120db0 0xfffffffe0003fe2f 0x9ffffffff8000ff8

def z331 : W := mkw 0xe79db66573280018 0xdb9e76d995cca000 0x471c307063800000 0x011c70c1c18e0000

def z332 : W := mkw 0x364f00003b380008 0x80d93c0000ece000 0x7f1f00007ffc000a 0xf1fc7c0001fff000

def z333 : W := mkw 0xedb4fc01f6e36c02 0x57b6d3f007db8db0 0xfffcfc01ffe3fe2f 0xf7fff3f007ff8ff8

def z334 : W := mkw 0x366f0001fb780008 0xc0d9bc0007ede000 0x3f030001fffc0002 0x70fc0c0007fff000

def z335 : W := mkw 0x0209002400000000 0x0008240090000000 0x001f007e00000000 0x88007c01f8000000

def z336 : W := mkw 0xfffbffec80408110 0x9bffefffb2010204 0xffffffff806381df 0xdffffffffe018e07

def z337 : W := mkw 0xfffbffee88548351 0x9bffefffba21520d 0xfffffffe007c01df 0x9bfffffff801f007

def z338 : W := mkw 0x0900fc0004836c02 0x142403f000120db0 0xb800fc019c03fe2f 0x76e003f006700ff8

def z339 : W := mkw 0x0004000173280008 0x4000100005cca000 0x0000000063800000 0x00000000018e0000

def z340 : W := mkw 0x00b402d0a0609184 0x4802d00b42818246 0x80fcc3f1806381dd 0xce03f30fc6018e07

def z341 : W := mkw 0xe4b40001f2600000 0x4392d00007c98000 0xfffc0001ffe0000e 0xf3fff00007ff8000

def z342 : W := mkw 0x1862490888500000 0x0061892422214000 0xb8e3cf8f9c7c000f 0xfae38f3e3e71f000

def z343 : W := mkw 0x0020008280448340 0x000080020a01120d 0x80e3cf8f807f8fff 0xee038f3e3e01fe3f

def z344 : W := mkw 0xc900fc0144836c02 0x172403f005120db0 0xc000fc01e003fe2d 0x470003f007800ff8

def z345 : W := mkw 0xff4bfd2d56836c12 0x97fd2ff4b55a0db0 0xff03fc0fff83fe2f 0x77fc0ff03ffe0ff8

def z346 : W := mkw 0xffffffffec77dbd5 0xdfffffffffb1df6f 0xfffffffffc7fffff 0xfffffffffff1ffff

def z347 : W := mkw 0xed00ff6c00000010 0x1bb403fdb0000000 0xff00fffe0000000f 0x1bfc03fff8000000

def z348 : W := mkw 0xf6ff0083ff7d8b49 0xc3dbfc020ffdf62d 0xffff0001ffff8ffe 0xf7fffc0007fffe3f

def z349 : W := mkw 0xc0b4a2c1e062c104 0x4f02d28b07818b04 0xc0fcc381e063800c 0xc303f30e07818e00

def z350 : W := mkw 0x0000000000802400 0x0000000000020090 0x0000000063807e20 0x64000000018e01f8

def z351 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0x7f003c007f807e22 0x31fc00f001fe01f8

def z352 : W := mkw 0xc090a24140024004 0x4f02428905000900 0x0000000000000000 0x0000000000000000

def z353 : W := mkw 0x0000008000008100 0x0000000200000204 0x0000c380000381d1 0x0c00030e00000e07

def z354 : W := mkw 0x00240093ec77dbc5 0x440090024fb1df6f 0x00000001fc7ffff0 0x6400000007f1ffff

def z355 : W := mkw 0x136f1436a9fc36c0 0x204dbc50daa7f0db 0xffff3c7ffffc7fff 0xfffffcf1fffff1ff

def z356 : W := mkw 0x030d143420201080 0x000c3450d0808042 0x471f3c7e606071db 0xcd1c7cf1f98181c7

def z357 : W := mkw 0x032d14b6a1ecb7c0 0x200cb452da87b2df 0xc7ffffffe3ffffff 0xef1fffffff8fffff

def z358 : W := mkw 0xffdbff6e018c2650 0xbbff6ffdb8063099 0xfffffffe039c0e2f 0xbbfffffff80e7038

def z359 : W := mkw 0x2d005c0156836c02 0x14b40170055a0db0 0x3f000c01ff83fe22 0x74fc003007fe0ff8

def z360 : W := mkw 0xf7dbb66400000010 0x9bdf6ed990000000 0xffff30700000000e 0x93fffcc1c0000000

def z361 : W := mkw 0x1b4f5d3e21ac36c0 0x206d3d74f886b0db 0xfffffffe63fc7fff 0xfffffffff98ff1ff

def z362 : W := mkw 0xc094a25160225084 0x4f02528945808942 0xc0fcf3f06000700d 0x8b03f3cfc18001c0

def z363 : W := mkw 0x0000000140024000 0x0400000005000900 0x00000001e003f000 0x4400000007800fc0

def z364 : W := mkw 0xc090000000000000 0x0302400000000000 0xc0fc00000000000c 0x8303f00000000000

def z365 : W := mkw 0x1842490800000000 0x0061092420000000 0xb8e0c38000000004 0x12e3830e00000000

def z366 : W := mkw 0x0800480004010800 0x0020012000100420 0x38000c001c000e22 0x30e0003000700038

def z367 : W := mkw 0xec00e80156034802 0x17b003a005580d20 0xf800f001fc03f00d 0x57e003c007f00fc0

def z368 : W := mkw 0xfdd2ff4800000010 0x9bf74bfd20000000 0xffe0ff800000000f 0x13ff83fe00000000

def z369 : W := mkw 0x0800490800000000 0x0020012420000000 0x0000cf8e00000001 0x0800033e38000000

def z370 : W := mkw 0xffdbfc0000000000 0x93ff6ff000000000 0xfffffc000000000f 0x93fffff000000000

def z371 : W := mkw 0x1962fd8a8cd7ef43 0x14658bf62a335fbd 0xb8e3ff8f9c7fffff 0xfee38ffe3e71ffff

def z372 : W := mkw 0x0309142401882400 0x200c245090062090 0x0700000003800000 0x001c0000000e0000

def z373 : W := mkw 0x1b6b5dae8dddaf41 0x206dad76ba3776bd 0xbfe3cf8f9fff8fff 0xfeff8f3e3e7ffe3f

def z374 : W := mkw 0x0000000152826402 0x04000000054a0990 0x0000000063807000 0x00000000018e01c0

def z375 : W := mkw 0x0900fffc0002d194 0x1c2403fff0000b46 0x0000fffe0003f1d1 0x0c0003fff8000fc7

def z376 : W := mkw 0xe400000152000000 0x0390000005480000 0xb80000019c000004 0x12e0000006700000

def z377 : W := mkw 0xd8d2eb4800000000 0x0b634bad20000000 0xf8fffffe0000000f 0x9be3fffff8000000

def z378 : W := mkw 0xfd62fd89ded3ed03 0x17f58bf6277b4fb4 0xffe0ff81ff83fe2f 0x77ff83fe07fe0ff8

def z379 : W := mkw 0xffdbff6c04010810 0x9bff6ffdb0100420 0xffffffff9c038e2f 0xfffffffffe700e38

def z380 : W := mkw 0x0000018a00048341 0x000000062800120d 0x0000038e000001d0 0x0800000e38000007

def z381 : W := mkw 0xc0b40081e0608100 0x4302d00207818204 0xc0fcc381e06381dd 0xcf03f30e07818e07

def z382 : W := mkw 0x0309142400000000 0x000c245090000000 0x471c307000000000 0x011c70c1c0000000

def z383 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0xb8ff00019c7c0004 0x92e3fc000671f000

def z384 : W := mkw 0xed00fc0004836c02 0x17b403f000120db0 0xff00fc000003fe2f 0x17fc03f000000ff8

def z385 : W := mkw 0xc000a00140024000 0x0700028005000900 0x8000c00180038004 0x0200030006000e00

def z386 : W := mkw 0x00200001da500008 0x4000800007694000 0x000000019c000000 0x0000000006700000

def z387 : W := mkw 0xec00e80156034802 0x17b003a005580d20 0xff00c001ff83800e 0x73fc030007fe0e00

def z388 : W := mkw 0xef99ff6c00000010 0x9bbe67fdb0000000 0x471cfffe00000001 0x091c73fff8000000

def z389 : W := mkw 0xd0f6a2d1e872d184 0x4f43da8b47a1cb46 0xf8fff3f1fc7ff1df 0xffe3ffcfc7f1ffc7

def z390 : W := mkw 0xc0b4a001e0624000 0x4702d28007818900 0xc0fcf001e063f00d 0xc703f3c007818fc0

def z391 : W := mkw 0x1afb4bee8c558b51 0x886bed2fba31562d 0xb8ffcfff9c7f8fff 0xfee3ff3ffe71fe3f

def z392 : W := mkw 0x0004001377af7ec2 0x240010004ddebdfb 0x00000001fffffff0 0x6400000007ffffff

def z393 : W := mkw 0x0800480004010800 0x0020012000100420 0xb800c0019c038004 0x12e0030006700e00

def z394 : W := mkw 0xf6ff0011fb781088 0xc3dbfc0047ede042 0xffff3071fffc71df 0xfffffcc1c7fff1c7

def z395 : W := mkw 0xe799b66400000010 0x9b9e66d990000000 0xc7fcf3f00000000d 0x8b1ff3cfc0000000

def z396 : W := mkw 0xc3bd1437e1ec36c0 0x630ef450df87b0db 0xc7ff3c7fe3fc7fff 0xef1ffcf1ff8ff1ff

def z397 : W := mkw 0x00240090a0609180 0x0000900242818246 0xc0fcf3f1e063f1dd 0xcf03f3cfc7818fc7

def z398 : W := mkw 0x1062018888508101 0x0041880622214204 0x00e0038000000000 0x0003800e00000000

def z399 : W := mkw 0xed04fc1176a37c82 0x17b413f045da8df2 0xff1cfc71ffe3ffff 0xfffc73f1c7ff8fff

def z400 : W := mkw 0x1862498a8c558b41 0x006189262a31562d 0xb8e0c3819c7f8ff4 0x76e3830e0671fe3f

def z401 : W := mkw 0x0800ebda0407dbc5 0x0c2003af68101f6f 0x0000fffe0003fff1 0x0c0003fff8000fff

def z402 : W := mkw 0xff4bfd2c00000010 0x93fd2ff4b0000000 0xff03fc0e0000000f 0x13fc0ff038000000

def z403 : W := mkw 0xfcf2e801de53480a 0xd7f3cba007794d20 0xb8e0c0019c038004 0x12e3830006700e00

def z404 : W := mkw 0xf4f60001fa700008 0xc3d3d80007e9c000 0xf8fc0001fc60000c 0xd3e3f00007f18000

def z405 : W := mkw 0xed94fe5176a37c86 0x5fb653f945da8df2 0xff1cfc71ff83fe2f 0x77fc73f1c7fe0ff8

def z406 : W := mkw 0xed00fc0004010800 0x13b403f000100420 0xff00fc019c038e2f 0x77fc03f006700e38

def z407 : W := mkw 0x186248008c510800 0x0061892002314420 0xb8e3cc019c7f8e2f 0xf6e38f300671fe38

def z408 : W := mkw 0x0820498a8c558b41 0x002081262a31562d 0x0000cf8f9c7f8ff1 0x6c00033e3e71fe3f

def z409 : W := mkw 0x09005c0004812c00 0x00240170001204b0 0xff00fc01ff83fe2f 0x77fc03f007fe0ff8

def z410 : W := mkw 0x0020a2d08042d184 0x0c00828b42010b46 0x80e0f3f18063f1dd 0xce0383cfc6018fc7

def z411 : W := mkw 0xc094a25160225084 0x4f02528945808942 0x401c3070606071d9 0xcd0070c1c18181c7

def z412 : W := mkw 0x0100140000802400 0x0004005000020090 0x07000c0003800e22 0x201c0030000e0038

def z413 : W := mkw 0x0020000080400000 0x0000800002010000 0x80e000018060000c 0xc203800006018000

def z414 : W := mkw 0x020d0036212c12c0 0x20083400d884b04b 0x401f307e607c71d9 0xcd007cc1f981f1c7

def z415 : W := mkw 0x002000828c558b41 0x000080020a31562d 0x80e0c3819c7f8ffd 0xee03830e0671fe3f

def z416 : W := mkw 0xe4b4a2d1f262d184 0x4f92d28b47c98b46 0xfffcf3f1ffe3f1df 0xfffff3cfc7ff8fc7

def z417 : W := mkw 0xdbffffffedffffc5 0x6f6fffffffb7ffff 0xffffffffffffffff 0xffffffffffffffff

def z418 : W := mkw 0x1862498a88548341 0x006189262a21520d 0xb8e3cf8e007c01df 0x9ae38f3e3801f007

def z419 : W := mkw 0xc8b4ebdbe467dbc5 0x4f22d3af6f919f6f 0xc0fcffffe063fffd 0xcf03f3ffff818fff

def z420 : W := mkw 0xfeff4909fb780008 0xc3fbfd2427ede000 0xffffcf8ffffc000f 0xfbffff3e3ffff000

def z421 : W := mkw 0xf4f20001da500008 0xc3d3c80007694000 0xb8e300019c7c000e 0xf2e38c000671f000

def z422 : W := mkw 0xef9dfc0177ab6c0a 0xd7be77f005deadb0 0xff1cfc01ff83fe2f 0x77fc73f007fe0ff8

def z423 : W := mkw 0xc0b4a2d3e1eef7c4 0x6f02d28b4f87bbdf 0xc0fcf3f1e3fffffd 0xef03f3cfc78fffff

def z424 : W := mkw 0xef09fc2400000000 0x13bc27f090000000 0xff1ffc7e0000000f 0x9bfc7ff1f8000000

def z425 : W := mkw 0x00240001e0600000 0x4000900007818000 0x00000001e0600000 0x4000000007818000

def z426 : W := mkw 0x030db6f621aef7c4 0x2c0c36dbd886bbdf 0x471ffffe63fffffb 0xed1c7ffff98fffff

def z427 : W := mkw 0xf7ff1427fbfc2648 0xe3dffc509feff099 0xffff0c0ffffc0e2e 0xf3fffc303ffff038

def z428 : W := mkw 0xf7ff1435fbf83488 0xe3dffc50d7efe0d2 0xffff3071fffc700e 0xf3fffcc1c7fff1c0

def z429 : W := mkw 0xffffffefff7d8b59 0xdbffffffbffdf62d 0xffffffffffff8fff 0xfffffffffffffe3f

def z430 : W := mkw 0x2d00fc0016836c02 0x14b403f0005a0db0 0x3f00fc001f83fe23 0x34fc03f0007e0ff8

def z431 : W := mkw 0x00240000a9780008 0x4000900002a5e000 0x00000000007c0000 0x000000000001f000

def z432 : W := mkw 0xfffbffec8c518911 0x9bffefffb2314624 0xffffffff9c03800f 0x9bfffffffe700e00

def z433 : W := mkw 0xe79db67621ac36d0 0xbb9e76d9d886b0db 0x471f3c7e63fc7ffb 0xed1c7cf1f98ff1ff

def z434 : W := mkw 0x3f4b5d2e0c150a51 0x90fd2d74b8305429 0x3f030c0e1c1c0e22 0x30fc0c3038707038

def z435 : W := mkw 0x12ff0000a9780008 0xc04bfc0002a5e000 0x47ff000063fc000a 0xe11ffc00018ff000

def z436 : W := mkw 0x0004001221ac36c0 0x200010004886b0db 0x00030c0e63fc7ffb 0xec000c30398ff1ff

def z437 : W := mkw 0xf4d2000000000000 0x83d3480000000000 0xb8e0000000000004 0x12e3800000000000

def z438 : W := mkw 0x0000a24000000000 0x0800028900000000 0x0000f3f000000001 0x080003cfc0000000

def z439 : W := mkw 0xc004a01160225080 0x0700128045808942 0xc01cf071e063f1dd 0xcf0073c1c7818fc7

def z440 : W := mkw 0x0100b66400000010 0x180402d990000000 0x0000307000000000 0x000000c1c0000000

def z441 : W := mkw 0xc9b4fed1e4e3fd86 0x5f26d3fb47938ff6 0xc0fcfff1e063fffd 0xcf03f3ffc7818fff

def z442 : W := mkw 0x186249888c518901 0x0061892622314624 0xb8e3cf8f9c03800f 0x9ae38f3e3e700e00

def z443 : W := mkw 0x00040012202412c0 0x000010004880904b 0x401f3c7e607c7ffb 0xed007cf1f981f1ff

def z444 : W := mkw 0xc100b40140826400 0x070402d005020990 0xc700fc01e383fe2f 0x671c03f0078e0ff8

def z445 : W := mkw 0xe79db67560225094 0xdf9e76d9d5808942 0x471c307060007000 0x011c70c1c18001c0

def z446 : W := mkw 0xf6fb0001da500008 0xc3dbec0007694000 0xffff00019c00000e 0x93fffc0006700000

def z447 : W := mkw 0x0100140156836c02 0x04040050055a0db0 0x47003c01ff83fe2b 0x651c00f007fe0ff8

def z448 : W := mkw 0x0820488084418900 0x0020812202110624 0xb8e0cf819c638fff 0xfee3833e06718e3f

def z449 : W := mkw 0xe70db43773ae76c2 0x379c36d0ddceb9db 0x471f3c7e63fc7ffb 0xed1c7cf1f98ff1ff

def z450 : W := mkw 0xe500b40156836c02 0x179402d0055a0db0 0x47003001ff83fe20 0x651c00c007fe0ff8

def z451 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0xc0fcf3f1e003f004 0x0303f3cfc7800fc0

def z452 : W := mkw 0xf6ff0003fb7c0248 0xc3dbfc000fedf009 0xffff0c0ffffc0fff 0xfffffc303ffff03f

def z453 : W := mkw 0xe400a00152024002 0x1790028005480900 0x0000000000000000 0x0000000000000000

def z454 : W := mkw 0xe500b40152826402 0x179402d0054a0990 0xff003001ff80700e 0x73fc00c007fe01c0

def z455 : W := mkw 0x1842498a04058b41 0x006109262810162d 0xb8e3cf8e00038fff 0x9ee38f3e38000e3f

def z456 : W := mkw 0x126f01bea97c93c1 0x2049bc06faa5f24f 0x00ff03fe007c01d0 0x8803fc0ff801f007

def z457 : W := mkw 0xf6dba24000000000 0x8bdb6e8900000000 0xfffff3f00000000f 0x9bffffcfc0000000

def z458 : W := mkw 0x000000900002d184 0x0400000240000b46 0x000000000003f1d0 0x0400000000000fc7

def z459 : W := mkw 0x00000002018c2640 0x2000000008063099 0x00000000039c0e20 0x20000000000e7038

def z460 : W := mkw 0x2709142400000010 0x909c245090000000 0x0700000000000000 0x001c000000000000

def z461 : W := mkw 0xc000a00140024000 0x0700028005000900 0x4000300060007000 0x010000c0018001c0

def z462 : W := mkw 0x0b0d5c3625ad3ec0 0x202c3570d896b4fb 0xff1ffc7fffffffff 0xfffc7ff1ffffffff

def z463 : W := mkw 0xc094a25160225084 0x4f02528945808942 0xc01cf071e003f00d 0x470073c1c7800fc0

def z464 : W := mkw 0x030d1436212c12c0 0x200c3450d884b04b 0x471f3c7e007c01db 0x891c7cf1f801f007

def z465 : W := mkw 0x136f15bea9fcb7c1 0x204dbc56faa7f2df 0x47ff3ffe63fc7ffb 0xed1ffcfff98ff1ff

def z466 : W := mkw 0xffdbff6c16812c12 0x9bff6ffdb05a04b0 0xfffffffe1f800e2f 0xbbfffffff87e0038

def z467 : W := mkw 0x0020008288548341 0x000080020a21520d 0x00000000007c01d0 0x000000000001f007

def z468 : W := mkw 0xd8f6ebd9ec73d985 0x4f63dbaf67b1cf66 0xf8fcf3f1fc63f1dd 0xdfe3f3cfc7f18fc7

def z469 : W := mkw 0xecb4ead1f663d986 0x5fb2d3ab47d98f66 0xf8fcf3f1fc63f1dd 0xdfe3f3cfc7f18fc7

def z470 : W := mkw 0xf6df00017b380008 0xc3db7c0005ece000 0x7f1f00007f9c0002 0x31fc7c0001fe7000

def z471 : W := mkw 0x12ff0001fb780008 0xc04bfc0007ede000 0x00ff0001fffc0000 0xe003fc0007fff000

def z472 : W := mkw 0x0020008080408100 0x0000800202010204 0x80e0c38180038004 0x0203830e06000e00

def z473 : W := mkw 0xe69d000173280008 0xc39a740005cca000 0x471f000063fc000a 0xe11c7c00018ff000

def z474 : W := mkw 0x13df177e21ac36d0 0xa84f7c5df886b0db 0x47ff3ffe63fc7ffb 0xed1ffcfff98ff1ff

def z475 : W := mkw 0xe799b66400000010 0x9b9e66d990000000 0x471f3c7e0000000b 0x891c7cf1f8000000

def z476 : W := mkw 0x186249888c518901 0x0061892622314624 0xb8e3c3819c7f800e 0xf2e38f0e0671fe00

def z477 : W := mkw 0xed00fc0000802400 0x13b403f000020090 0xff00fc0063807e2f 0x77fc03f0018e01f8

def z478 : W := mkw 0xf6db00001b180008 0x83db6c00006c6000 0xffff00001f9c000e 0xb3fffc00007e7000

def z479 : W := mkw 0xfdd2ff4956836c12 0x9ff74bfd255a0db0 0xffe0ff81ff83fe2f 0x77ff83fe07fe0ff8

def z480 : W := mkw 0xed00fd8b5687ef43 0x17b403f62d5a1fbd 0xff00ff8fff83ffff 0x7ffc03fe3ffe0fff

def z481 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0x80fcc3f1806381d4 0x8a03f30fc6018e07

def z482 : W := mkw 0xef09fc27578f6e42 0x37bc27f09d5e3db9 0xff03fc0fff9ffe2f 0x77fc0ff03ffe7ff8

def z483 : W := mkw 0xc000a00156836c02 0x07000280055a0db0 0xc000f001ff83fe2d 0x670003c007fe0ff8

def z484 : W := mkw 0xfffffc01fb780008 0xd3fffff007ede000 0xfffffc01fffc000f 0xf3fffff007fff000

def z485 : W := mkw 0x1042010a08140241 0x0041080428205009 0x0003000e001c0000 0x00000c0038007000

def z486 : W := mkw 0xfffffffdf6e3fd96 0xdffffffff7db8ff6 0xffffffffffe3ffff 0xffffffffffff8fff

def z487 : W := mkw 0xfd62fc01ded36c02 0x17f58bf0077b4db0 0xffe3fc01fffffe2f 0xf7ff8ff007fffff8

def z488 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0x401c3071e063f1d0 0x450070c1c7818fc7

def z489 : W := mkw 0xf6db000152000000 0x83db6c0005480000 0xffff0001ff80000e 0xf3fffc0007fe0000

def z490 : W := mkw 0x186249888c518901 0x0061892622314624 0xb8e0cf819c038e2f 0x76e3833e06700e38

def z491 : W := mkw 0xffdfff7d60225094 0xdfff7ffdf5808942 0xfffffffe6000700f 0x9bfffffff98001c0

def z492 : W := mkw 0xe79db67421a83490 0xbb9e76d9d086a0d2 0x471c307063807000 0x011c70c1c18e01c0

def z493 : W := mkw 0xc0b0a2c080408100 0x0b02c28b02010204 0xc0fcf3f1806381dd 0xcf03f3cfc6018e07

def z494 : W := mkw 0x00b002c080408104 0x4802c00b02010204 0x00e0038000000000 0x0003800e00000000

def z495 : W := mkw 0x0020008080408100 0x0000800202010204 0x00e00380006001d0 0x8803800e00018007

def z496 : W := mkw 0xd2dba36c00000010 0x8b4b6e8db0000000 0xc0fff3fe0000000d 0x8b03ffcff8000000

def z497 : W := mkw 0x184249080c110801 0x0061092420304420 0x380000001c000000 0x10e0000000700000

def z498 : W := mkw 0xc0b4a2d3ec77dbc5 0x4f02d28b4fb1df6f 0xc0fcf3f1fc7ffffd 0xef03f3cfc7f1ffff

def z499 : W := mkw 0xf6ff0000a9780008 0xc3dbfc0002a5e000 0xffff0000007c000e 0x93fffc000001f000

def z500 : W := mkw 0x0800498804018901 0x0020012620100624 0x0000c38000038000 0x0000030e00000e00

def z501 : W := mkw 0x19625d8a8cd5af41 0x006589762a3356bd 0xffe3ff8fffffffff 0xffff8ffe3fffffff

def z502 : W := mkw 0x2c00480016010802 0x10b0012000580420 0x380000001c000000 0x10e0000000700000

def z503 : W := mkw 0x01001436008436c0 0x20040050d80210db 0x00033c7e007c7ffb 0xec000cf1f801f1ff

def z504 : W := mkw 0x00240091f6e3fd86 0x4400900247db8ff6 0x00000001ffe3fff0 0x6400000007ff8fff

def z505 : W := mkw 0x3f4b5d2c16812c12 0x90fd2d74b05a04b0 0x3f030c0e1f800e22 0x30fc0c30387e0038

def z506 : W := mkw 0xd2ffa3fde062d194 0xcf4bfe8ff7818b46 0xc0fff3ffe063f1dd 0xcf03ffcfff818fc7

def z507 : W := mkw 0x1842490a00040240 0x0061092428001009 0xb8e3cf8e007c0fff 0xfee38f3e3801f03f

def z508 : W := mkw 0xfeff490bff7d0a49 0xc3fbfd242ffdf429 0xffff0c0ffffc0e2e 0xf3fffc303ffff038

def z509 : W := mkw 0xf7ff1425fb780008 0xc3dffc5097ede000 0xffff3c7ffffc000f 0xfbfffcf1fffff000

def z510 : W := mkw 0x030d142421280000 0x000c34509084a000 0x471f3c7e63fc000b 0xe91c7cf1f98ff000

def z511 : W := mkw 0x029d000021280008 0xc00a74000084a000 0x001c000000000000 0x0000700000000000

def z512 : W := mkw 0x0000000200040240 0x0000000008001009 0x0003000e007c01d0 0x88000c003801f007

def z513 : W := mkw 0xf6ff0013fbfc36c8 0xe3dbfc004feff0db 0xffff0001fffc7ffe 0xf7fffc0007fff1ff

def z514 : W := mkw 0xfd42fd0b5e976e43 0x17f50bf42d7a5db9 0xff03fc0fff9ffe2f 0x77fc0ff03ffe7ff8

def z515 : W := mkw 0x030d143621ac36c0 0x200c3450d886b0db 0x471c307063fc7ff0 0x651c70c1c18ff1ff

def z516 : W := mkw 0x12ff018aa97c8349 0xc04bfc062aa5f20d 0x00ff038e007c01d0 0x8803fc0e3801f007

def z517 : W := mkw 0x00240091fb7ad18c 0x4400900247edeb46 0x00000001fffff1d0 0x6400000007ffffc7

def z518 : W := mkw 0x3f4b5c001f992c0a 0x90fd2d70007e64b0 0x3f030c001f9c0e22 0x30fc0c30007e7038

def z519 : W := mkw 0x0000036c00000010 0x0800000db0000000 0x000003fe00000000 0x0800000ff8000000

def z520 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0xfffcf3f000000004 0x13fff3cfc0000000

def z521 : W := mkw 0x2f095c26178d2e42 0x30bc2570985e34b9 0x3f030c0e1f9c0e22 0x30fc0c30387e7038

def z522 : W := mkw 0x00240013fbfc36c8 0x600090004feff0db 0x00000001fffc7ff0 0x6400000007fff1ff

def z523 : W := mkw 0x032d14b7e1eef7c4 0x640cb452df87bbdf 0x471f3c7fe3fffffb 0xed1c7cf1ff8fffff

def z524 : W := mkw 0x032d1437fbfc36c8 0x600cb450dfeff0db 0x471f3c7ffffc7ffb 0xed1c7cf1fffff1ff

def z525 : W := mkw 0xc090a24140024000 0x0f02428905000900 0xc0fcf3f1e003f00d 0xcf03f3cfc7800fc0

def z526 : W := mkw 0xffffff7ffbfc36d8 0xfbfffffdffeff0db 0xfffffffffffc7fff 0xfffffffffffff1ff

def z527 : W := mkw 0xc800e80144034800 0x072003a005100d20 0xf800fc01fc03fe2f 0x77e003f007f00ff8

def z528 : W := mkw 0xf6ff0001e0600000 0xc3dbfc0007818000 0xffff0001e060000e 0xd3fffc0007818000

def z529 : W := mkw 0xe70d143773ac36c0 0x239c3450ddceb0db 0xff1f3c7ffffc7fff 0xfffc7cf1fffff1ff

def z530 : W := mkw 0x0900ffee04058b51 0x182403ffb810162d 0x0000fffe00038ff1 0x0c0003fff8000e3f

def z531 : W := mkw 0xf6ff0001fffb6c0a 0xc7dbfc0007ffedb0 0xffff0001fffffe2e 0xf7fffc0007fffff8

def z532 : W := mkw 0xc1b4b6d1e0e2f584 0x4f06d2db47838bd6 0xc7fcfff1e3e3ffff 0xef1ff3ffc78f8fff

def z533 : W := mkw 0x0800480204050a40 0x0020012008101429 0xb803cc0f9c7f8fff 0xfee00f303e71fe3f

def z534 : W := mkw 0xc3bdb6f5e062d184 0x4f0ef6dbd7818b46 0xc7ffffffe063f1df 0xcf1fffffff818fc7

def z535 : W := mkw 0x0000a25000025084 0x0c00028940000942 0x0000307000007000 0x000000c1c00001c0

def z536 : W := mkw 0x1062018a88548341 0x004188062a21520d 0x00e30f8e007c0ffb 0xec038c3e3801f03f

def z537 : W := mkw 0x0b09ff6c00000010 0x182c27fdb0000000 0x471ffffe0000000b 0x891c7ffff8000000

def z538 : W := mkw 0xfedb490800000000 0x83fb6d2420000000 0xffffcf8e0000000f 0x9bffff3e38000000

def z539 : W := mkw 0x0000008204058b41 0x000000020810162d 0x0000000000038ff0 0x0400000000000e3f

def z540 : W := mkw 0xe500b40000000000 0x139402d000000000 0x4700300000000000 0x011c00c000000000

def z541 : W := mkw 0x0000000004836c02 0x0400000000120db0 0x000000000003fe20 0x0400000000000ff8

def z542 : W := mkw 0xefbdfef7f7efffc6 0x7fbef7fbdfdfbfff 0xffffffffffffffff 0xffffffffffffffff

def z543 : W := mkw 0x00b40000a0600000 0x4002d00002818000 0x00fc000000600000 0x8003f00000018000

def z544 : W := mkw 0x124b012c00000010 0x80492c04b0000000 0x0003000e00000000 0x00000c0038000000

def z545 : W := mkw 0x0309142400000000 0x000c245090000000 0x07030c0e00000002 0x001c0c3038000000

def z546 : W := mkw 0xfdd2ff6c00000010 0x9bf74bfdb0000000 0xb8e0fffe00000005 0x1ae383fff8000000

def z547 : W := mkw 0x19625dbe8cd5bfc1 0x20658976fa3356ff 0xb8e3ffff9c7fffff 0xfee38ffffe71ffff

def z548 : W := mkw 0xc39db67761ae76c4 0x6f0e76d9dd86b9db 0x471f3c7e63fc7ffb 0xed1c7cf1f98ff1ff

def z549 : W := mkw 0x00240091e062d184 0x4400900247818b46 0x401c3071e063f1d9 0xcd0070c1c7818fc7

def z550 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0x40fc33f0606071d0 0x8903f0cfc18181c7

def z551 : W := mkw 0x3e4b490a1f1d0a49 0x80f92d24287c7429 0x3f030c0e1f9c0e22 0x30fc0c30387e7038

def z552 : W := mkw 0x3f4f5d3e21ac36d0 0xb0fd3d74f886b0db 0x7f1f3c7e63fc7ffb 0xfdfc7cf1f98ff1ff

def z553 : W := mkw 0x0004001021a83480 0x200010004086a0d2 0x0000000063807000 0x00000000018e01c0

def z554 : W := mkw 0xed04fc1377af7ec2 0x37b413f04ddebdfb 0xff00fc01ffffffff 0x77fc03f007ffffff

def z555 : W := mkw 0xed00fc0156034802 0x17b403f005580d20 0xff00fc019c03800f 0x13fc03f006700e00

def z556 : W := mkw 0x1b4f5d3e2dbd3ec1 0x206d3d74f8b6f4fb 0x7f1f3c7e7ffc7ffb 0xfdfc7cf1f9fff1ff

def z557 : W := mkw 0x00240091e062d184 0x4400900247818b46 0x80e0c381e063f1dd 0xce03830e07818fc7

def z558 : W := mkw 0xf6ff0037fb7c12c8 0xe3dbfc00dfedf04b 0xffff007ffffc01de 0xfbfffc01fffff007

def z559 : W := mkw 0x020d0036212c12c0 0x20083400d884b04b 0x471f007e63fc01da 0xe91c7c01f98ff007

def z560 : W := mkw 0x030d143621ac36c0 0x200c3450d886b0db 0x471f307e63fc71d0 0x891c7cc1f98ff1c7

def z561 : W := mkw 0x1062018a88548341 0x004188062a21520d 0x80e3c38f807f81dd 0xce038f0e3e01fe07

def z562 : W := mkw 0xff4bfc015f9b6c0a 0x97fd2ff0057e6db0 0xff03fc01ff9ffe2f 0x77fc0ff007fe7ff8

def z563 : W := mkw 0xf6ffa241fb780008 0xcbdbfe8907ede000 0xfffff3f1fffc000f 0xfbffffcfc7fff000

def z564 : W := mkw 0x0004001020201080 0x0000100040808042 0x401c307060007000 0x010070c1c18001c0

def z565 : W := mkw 0x002000828c558b41 0x000080020a31562d 0x00030c0f9c7f8ffb 0xec000c303e71fe3f

def z566 : W := mkw 0x0b0d5dbe25adbfc1 0x202c3576f896b6ff 0x471ffffe63fffffb 0xed1c7ffff98fffff

def z567 : W := mkw 0xfffffffca0609194 0xdbfffffff2818246 0xfffffffe006001df 0x9bfffffff8018007

def z568 : W := mkw 0xffffff6de0600010 0xdbfffffdb7818000 0xffffffffe060000f 0xdbffffffff818000

def z569 : W := mkw 0xc2bda2f7e16ed3c4 0x6f0af68bdf85bb4f 0xc0fff3ffe07ff1dd 0xcf03ffcfff81ffc7

def z570 : W := mkw 0xffdfff6d73280018 0xdbff7ffdb5cca000 0xfffffffe6380000f 0x9bfffffff98e0000

def z571 : W := mkw 0x374f14363bbc36c8 0xa0dd3c50d8eef0db 0x7f1f3c7e7ffc7ffb 0xfdfc7cf1f9fff1ff

def z572 : W := mkw 0xc0b40001fb780008 0x4302d00007ede000 0xc0fc0001fffc000c 0xe303f00007fff000

def z573 : W := mkw 0x186249888c518901 0x0061892622314624 0xb8e0c3819c6381dd 0xdee3830e06718e07

def z574 : W := mkw 0x2f0d5c3637ad3ec2 0x30bc3570d8deb4fb 0x7f1f3c7e7ffc7ffb 0xfdfc7cf1f9fff1ff

def z575 : W := mkw 0x1866499bec77dbc5 0x446199266fb1df6f 0xb8e3cf8ffc7fffff 0xfee38f3e3ff1ffff

def z576 : W := mkw 0xc9b4fffde062d194 0x5f26d3fff7818b46 0xc0fcffffe063f1dd 0xcf03f3ffff818fc7

def z577 : W := mkw 0x000002d000009184 0x0800000b40000246 0x000003f0000001d0 0x0800000fc0000007

def z578 : W := mkw 0x0004a2d02022d184 0x0c00128b40808b46 0x401cf3f06063f1d9 0xcd0073cfc1818fc7

def z579 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0x80e0c381e063f1d4 0x4603830e07818fc7

def z580 : W := mkw 0x020d0036212c12c0 0x20083400d884b04b 0x001f0c7e007c0ffb 0xec007c31f801f03f

def z581 : W := mkw 0x0004000020200000 0x0000100000808000 0x401c000060600008 0xc100700001818000

def z582 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0x7f1f3c7e00000002 0x11fc7cf1f8000000

def z583 : W := mkw 0x2609000013080008 0x80982400004c2000 0x0700000003800000 0x001c0000000e0000

def z584 : W := mkw 0xc30db43761ae76c0 0x270c36d0dd86b9db 0xc71ffc7fe3ffffff 0xef1c7ff1ff8fffff

def z585 : W := mkw 0x030d143621ac36c0 0x200c3450d886b0db 0x001f3c7e007c7ff1 0x8c007cf1f801f1ff

def z586 : W := mkw 0x1842490a0c150a41 0x0061092428305429 0xb803cc0f9c1f8e2f 0x76e00f303e707e38

def z587 : W := mkw 0xfffbffedc042c114 0xdfffefffb7010b04 0xffffffff8003800f 0x9bfffffffe000e00

def z588 : W := mkw 0x1062000288540240 0x004188000a215009 0xb8e30c0f9c7c0fff 0xfee38c303e71f03f

def z589 : W := mkw 0xd2ff0001e9780008 0xc34bfc0007a5e000 0xc0ff0001e07c000c 0xc303fc000781f000

def z590 : W := mkw 0x082048828c558b41 0x002081220a31562d 0xb800cc019c7f8fff 0x76e003300671fe3f

def z591 : W := mkw 0xfc62e98bde57cb43 0x17f18ba62f795f2d 0xb8e3cf8f9c7f8fff 0xfee38f3e3e71fe3f

def z592 : W := mkw 0x0000000000000000 0x0000000000000000 0x00030000007c000a 0xe0000c000001f000

def z593 : W := mkw 0x09005c0004812c02 0x10240170001204b0 0x00000c0000000e20 0x0000003000000038

def z594 : W := mkw 0x0900fc0000000000 0x102403f000000000 0x0000fc0000000001 0x000003f000000000

def z595 : W := mkw 0x00b402d1e062d184 0x4c02d00b47818b46 0x00fc03f1e063f1d0 0xcc03f00fc7818fc7

def z596 : W := mkw 0x02090026010c0240 0x2008240098043009 0x0003000e001c0000 0x00000c0038007000

def z597 : W := mkw 0xed20fc81d6c3ed02 0x17b483f2075b0fb4 0xffe0ff81ffe3ffff 0xffff83fe07ff8fff

def z598 : W := mkw 0xedb0fec1d6c3ed06 0x5fb6c3fb075b0fb4 0xffe0ff81ff83fe2f 0x77ff83fe07fe0ff8

def z599 : W := mkw 0x1866499aadfdbfc1 0x206199266ab7f6ff 0xb8e3cf8fffffffff 0xfee38f3e3fffffff

def z600 : W := mkw 0x12ff02d0a978918c 0xc84bfc0b42a5e246 0x00ff03f0007c01d0 0x8803fc0fc001f007

def z601 : W := mkw 0x10f2000088500008 0xc043c80002214000 0x00e0000000000000 0x0003800000000000

def z602 : W := mkw 0x3f4bff6c00000010 0x98fd2ffdb0000000 0x3f03fffe00000003 0x18fc0ffff8000000

def z603 : W := mkw 0xc39db67561aa7484 0x6f0e76d9d586a9d2 0x471c307063807000 0x011c70c1c18e01c0

def z604 : W := mkw 0x0000a2c00002c104 0x0c00028b00000b04 0x0000c38000038000 0x0000030e00000e00

def z605 : W := mkw 0xec00e80000000000 0x13b003a000000000 0xb800c00000000004 0x12e0030000000000

def z606 : W := mkw 0xe69da251732a508c 0xcf9a768945cca942 0x471c307063807000 0x011c70c1c18e01c0

def z607 : W := mkw 0x0800480000000000 0x0020012000000000 0xb800cc000000000f 0x12e0033000000000

def z608 : W := mkw 0x1b6b5dae8c558b41 0x006dad76ba31562d 0xffffffff9c7f8fff 0xfffffffffe71fe3f

def z609 : W := mkw 0xd0f6a3dbe876d3c5 0x4f43da8f6fa1db4f 0xc0fff3ffe07ff1dd 0xcf03ffcfff81ffc7

def z610 : W := mkw 0x1842498a0c158b41 0x006109262830562d 0x3803cf8e1c1f8ff3 0x3ce00f3e38707e3f

def z611 : W := mkw 0x0094025020201084 0x4802500940808042 0x001c007000000000 0x00007001c0000000

def z612 : W := mkw 0xc8b4ead1e463d984 0x4f22d3ab47918f66 0xf8fcfff1fc63ffff 0xffe3f3ffc7f18fff

def z613 : W := mkw 0xfc62e989de53c903 0x17f18ba627794f24 0xb8e0c3819c038004 0x12e3830e06700e00

def z614 : W := mkw 0xfffbff6c88500010 0x9bffeffdb2214000 0xffffffff9c7c000f 0xfbfffffffe71f000

def z615 : W := mkw 0xe6bd0001fb780008 0xc39af40007ede000 0x471c0001fffc0000 0x611c700007fff000

def z616 : W := mkw 0x0020008080408100 0x0000800202010204 0x00000001806381d0 0x4400000006018e07

def z617 : W := mkw 0x1962ffee8c558b51 0x18658bffba31562d 0xb8e3ffff9c7f8fff 0xfee38ffffe71fe3f

def z618 : W := mkw 0x0000000200040240 0x0000000008001009 0x00000000007c0ff0 0x640000000001f03f

def z619 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0x4700fc006383fe21 0x051c03f0018e0ff8

def z620 : W := mkw 0x0000000200040240 0x0000000008001009 0x00030c0e001c0e22 0x20000c3038007038

def z621 : W := mkw 0xed00fc0152826402 0x17b403f0054a0990 0xff00fc006380700f 0x13fc03f0018e01c0

def z622 : W := mkw 0x03091426018c2640 0x200c245098063099 0x47033c0e639c7e2b 0x651c0cf0398e71f8

def z623 : W := mkw 0xfc62498bde558b41 0x03f189262f79562d 0xffe3cf8fffff8fff 0xffff8f3e3ffffe3f

def z624 : W := mkw 0x1866498bff7d8b49 0x406199262ffdf62d 0xb8e3cf8fffff8fff 0xfee38f3e3ffffe3f

def z625 : W := mkw 0x0100143400803480 0x20040050d00200d2 0x0000307000007000 0x000000c1c00001c0

def z626 : W := mkw 0xf4f60001fb780008 0xc3d3d80007ede000 0xb8e00001fffc0004 0x72e3800007fff000

def z627 : W := mkw 0xffdfff7f77af7ed2 0xbfff7ffdfddebdfb 0xffffffffffffffff 0xffffffffffffffff

def z628 : W := mkw 0x3c42490800000010 0x90f1092420000000 0x3800000000000000 0x10e0000000000000

def z629 : W := mkw 0xf7db142400000000 0x83df6c5090000000 0xffff3c7e0000000f 0x9bfffcf1f8000000

def z630 : W := mkw 0x030d143421a83480 0x200c3450d086a0d2 0x471f307063fc700a 0xe11c7cc1c18ff1c0

def z631 : W := mkw 0x0800498a04058b41 0x002001262810162d 0x0003cf8e007f8ffb 0xec000f3e3801fe3f

def z632 : W := mkw 0xfd62fd8a8c558b41 0x13f58bf62a31562d 0xffe3ff8f9c7f8fff 0xffff8ffe3e71fe3f

def z633 : W := mkw 0xffffff6dfffb6c1a 0xdffffffdb7ffedb0 0xfffffffffffffe2f 0xfffffffffffffff8

def z634 : W := mkw 0x032d14b6adfdbfc1 0x200cb452dab7f6ff 0x471f3c7ffffffffb 0xed1c7cf1ffffffff

def z635 : W := mkw 0x0800eb4800000010 0x182003ad20000000 0x0000c38000000000 0x0000030e00000000

def z636 : W := mkw 0xed00fc0152000000 0x13b403f005480000 0xff00fc01ff80000f 0x73fc03f007fe0000

def z637 : W := mkw 0x10f603daa87493c5 0x4843d80f6aa1d24f 0x00ff03fe007c01d0 0x8803fc0ff801f007

def z638 : W := mkw 0x1862498bded7ef43 0x046189262f7b5fbd 0xb8e3cf8fffffffff 0xfee38f3e3fffffff

def z639 : W := mkw 0x0800e80004034802 0x142003a000100d20 0x0000c00000038000 0x0000030000000e00

def z640 : W := mkw 0x3f4b5d2e018c2650 0xb0fd2d74b8063099 0x3f030c0e039c0e22 0x30fc0c30380e7038

def z641 : W := mkw 0x1062018a88548341 0x004188062a21520d 0xb8e3038f9c7c01de 0xfae38c0e3e71f007

def z642 : W := mkw 0x0100142400000000 0x0004005090000000 0x00003c7e00000001 0x080000f1f8000000

def z643 : W := mkw 0xe594b65172a27486 0x5f9652d945ca89d2 0x471c307063807000 0x011c70c1c18e01c0

def z644 : W := mkw 0x374b14261b9c2648 0xa0dd2c50986e7099 0x3f030c0e1f9c0e22 0x30fc0c30387e7038

def z645 : W := mkw 0xfcf2ebca8c558b51 0x9bf3cbaf2a31562d 0xb8e3cf8f9c7f8fff 0xfee38f3e3e71fe3f

def z646 : W := mkw 0xed20fc83ded7ef43 0x17b483f20f7b5fbd 0xff00fc01ffffffff 0x77fc03f007ffffff

def z647 : W := mkw 0x1862498a8c558b41 0x006189262a31562d 0x00e3cf8e007f8ff1 0x8c038f3e3801fe3f

def z648 : W := mkw 0x0000000152000000 0x0000000005480000 0x00000001ff800000 0x6000000007fe0000

def z649 : W := mkw 0x0900fc0004836c02 0x142403f000120db0 0x4700fc006383fe2b 0x651c03f0018e0ff8

def z650 : W := mkw 0xe400000000000000 0x0390000000000000 0xff0000000000000e 0x13fc000000000000

def z651 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0xfffc0001ff800004 0x13fff00007fe0000

def z652 : W := mkw 0x020d000021280000 0x000834000084a000 0x001f0000007c0000 0x80007c000001f000

def z653 : W := mkw 0x12ff0036a97c12c8 0xe04bfc00daa5f04b 0x00ff007e007c01d0 0x8803fc01f801f007

def z654 : W := mkw 0xc094000160200000 0x4302500005808000 0x401c000060000000 0x0100700001800000

def z655 : W := mkw 0xed00fed15683fd86 0x1fb403fb455a0ff6 0xff00fff1ff83ffff 0x7ffc03ffc7fe0fff

def z656 : W := mkw 0xed24fc91f6e3fd86 0x57b493f247db8ff6 0xff00fc01ffe3ffff 0x77fc03f007ff8fff

def z657 : W := mkw 0x02bd02f6a16c93c4 0x680af40bda85b24f 0x00ff03fe007c01d0 0x8803fc0ff801f007

def z658 : W := mkw 0xe70db43573aa7482 0x379c36d0d5cea9d2 0x471c307063807000 0x011c70c1c18e01c0

def z659 : W := mkw 0xed00fc0356876e42 0x17b403f00d5a1db9 0xff03fc0fffffffff 0xfffc0ff03fffffff

def z660 : W := mkw 0x0000000000000000 0x0000000000000000 0x4000300060007009 0x450000c0018001c0

def z661 : W := mkw 0xfffffc37ffff7eca 0xf7fffff0dffffdfb 0xfffffc7fffffffff 0xfffffff1ffffffff

def z662 : W := mkw 0x1a6f498aad7d8b41 0x0069bd262ab5f62d 0xffffcf8fffff8fff 0xffffff3e3ffffe3f

def z663 : W := mkw 0xef0dfc0177ab6c02 0x17bc37f005deadb0 0xff1ffc01fffffe2f 0xf7fc7ff007fffff8

def z664 : W := mkw 0xec00e80156836c02 0x17b003a0055a0db0 0xb800c001ff83fe24 0x76e0030007fe0ff8

def z665 : W := mkw 0xf6ff018bfb7c8349 0xc3dbfc062fedf20d 0xffff038ffffc01de 0xfbfffc0e3ffff007

def z666 : W := mkw 0x030d143621ac36c0 0x200c3450d886b0db 0x471f3c7e639c7e22 0x211c7cf1f98e71f8

def z667 : W := mkw 0x13ff1436a9fc36c8 0xe04ffc50daa7f0db 0x47ff3c7e63fc7ffb 0xed1ffcf1f98ff1ff

def z668 : W := mkw 0x1942ff6c00000010 0x18650bfdb0000000 0xb8e3fffe0000000f 0x9ae38ffff8000000

def z669 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0xbfe3cf8e00000006 0x12ff8f3e38000000

def z670 : W := mkw 0xfeff4801ff790808 0xc3fbfd2007fde420 0xffffcc01ffff8e2f 0xf7ffff3007fffe38

def z671 : W := mkw 0x020d003621ac36c0 0x20083400d886b0db 0x001f007e63fc7ff0 0xec007c01f98ff1ff

def z672 : W := mkw 0x03091436008436c0 0x200c2450d80210db 0x471f3c7e00007ffb 0x8d1c7cf1f80001ff

def z673 : W := mkw 0x0100b6f60086f7c4 0x2c0402dbd8021bdf 0x0000fffe0003fff1 0x0c0003fff8000fff

def z674 : W := mkw 0x03bd16f6a1ecb7c4 0x680ef45bda87b2df 0x47ff3ffe63fc7ffb 0xed1ffcfff98ff1ff

def z675 : W := mkw 0x030d143621ac36c0 0x200c3450d886b0db 0x07030c0e63fc7ff2 0x641c0c30398ff1ff

def z676 : W := mkw 0xffff5c01fff92c0a 0xd3fffd7007ffe4b0 0xffff0c01fffc0e2e 0xf3fffc3007fff038

def z677 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0xb800fc019c03fe25 0x16e003f006700ff8

def z678 : W := mkw 0xc0b0a2c1c042c104 0x4f02c28b07010b04 0xc0fcf3f18003800d 0x8b03f3cfc6000e00

def z679 : W := mkw 0x0004001160225084 0x4400100045808942 0x0000000060007000 0x00000000018001c0

def z680 : W := mkw 0x1042000000000000 0x0041080000000000 0xb8e300000000000e 0x92e38c0000000000

def z681 : W := mkw 0x1842490a0c150a41 0x0061092428305429 0xb8e3cf8e1c1c0e2f 0xbae38f3e38707038

def z682 : W := mkw 0x002000808c518901 0x0000800202314624 0x000000019c038000 0x0000000006700e00

def z683 : W := mkw 0xf7ffb401fbfa640a 0xd7dffed007efe990 0xffff3001fffc700e 0xf3fffcc007fff1c0

def z684 : W := mkw 0x1862ebda8c57dbc5 0x0c618baf6a315f6f 0xb8e3ffff9c7fffff 0xfee38ffffe71ffff

def z685 : W := mkw 0x000000020c150a41 0x0000000008305429 0x000000001c1c0e20 0x2000000000707038

def z686 : W := mkw 0x030d142621ac2640 0x200c34509886b099 0x471f0c0e63fc0e2a 0xe11c7c30398ff038

def z687 : W := mkw 0xc2bd0001e1680000 0x430af4000785a000 0xc7ff0001e3fc000e 0xe31ffc00078ff000

def z688 : W := mkw 0xecb0eac1d643c906 0x5fb2c3ab07590f24 0xb8e0c3819c038004 0x12e3830e06700e00

def z689 : W := mkw 0x12ff0000a9780008 0xc04bfc0002a5e000 0xb8ff00019c7c000e 0xf2e3fc000671f000

def z690 : W := mkw 0xfffffffeadfdbfd1 0xbbfffffffab7f6ff 0xffffffffffffffff 0xffffffffffffffff

def z691 : W := mkw 0xf4f20001da500008 0xc3d3c80007694000 0xffe00001ff80000e 0x73ff800007fe0000

def z692 : W := mkw 0xc094a2d16022d184 0x4f02528b45808b46 0x401cf3f06003f1d1 0x0d0073cfc1800fc7

def z693 : W := mkw 0x1862498880408100 0x0061892622010204 0xb8e3cf8f806381df 0xdee38f3e3e018e07

def z694 : W := mkw 0x030d140021a82400 0x000c34500086a090 0x471f3c0063fc7e2b 0xe51c7cf0018ff1f8

def z695 : W := mkw 0x0900fc0156836c02 0x142403f0055a0db0 0x0000fc01ff83fe21 0x640003f007fe0ff8

def z696 : W := mkw 0x1862498a8c558b41 0x006189262a31562d 0xb8e3cf8f9c1f8e26 0x32e38f3e3e707e38

def z697 : W := mkw 0xed00fc0140024000 0x17b403f005000900 0xff00fc01e003f00f 0x57fc03f007800fc0

def z698 : W := mkw 0x020d003421281080 0x20083400d084a042 0x001c007000000000 0x00007001c0000000

def z699 : W := mkw 0x0000000000000000 0x0000000000000000 0x8000c0018003800d 0x4600030006000e00

def z700 : W := mkw 0x0100140200842640 0x0004005008021099 0x47033c0e63fc7ffb 0xed1c0cf0398ff1ff

def z701 : W := mkw 0xffff5dbffffdbfc9 0xe3fffd76fffff6ff 0xffffffffffffffff 0xffffffffffffffff

def z702 : W := mkw 0x00000036000412c0 0x20000000d800104b 0x0000007e000001d0 0x08000001f8000007

def z703 : W := mkw 0x0b0dff7e21ac36d0 0x382c37fdf886b0db 0x471ffffe63fc7ffb 0xed1c7ffff98ff1ff

def z704 : W := mkw 0x0000001000001080 0x0000000040000042 0x00003070000071d1 0x0c0000c1c00001c7

def z705 : W := mkw 0xc090a24000000000 0x0b02428900000000 0x80e0c38000000004 0x0203830e00000000

def z706 : W := mkw 0x106200828c558b41 0x004188020a31562d 0xb8e300019c7f8ffe 0xf6e38c000671fe3f

def z707 : W := mkw 0x364b00001b180008 0x80d92c00006c6000 0xbfe300001f9c000e 0xb2ff8c00007e7000

def z708 : W := mkw 0xed90fe4156836c12 0x9fb643f9055a0db0 0xff00fc01ff83fe2f 0x77fc03f007fe0ff8

def z709 : W := mkw 0x0900ffee0487ef53 0x1c2403ffb8121fbd 0x0000fffe0003fff1 0x0c0003fff8000fff

def z710 : W := mkw 0x2d005c0156836c02 0x14b40170055a0db0 0xbf00cc01ff83fe2f 0x76fc033007fe0ff8

def z711 : W := mkw 0xfcf2ebc9de53c90d 0xcff3cbaf27794f24 0xb8e0c3819c038004 0x12e3830e06700e00

def z712 : W := mkw 0xffdbff6d52024012 0x9fff6ffdb5480900 0xfffffffe0000000f 0x9bfffffff8000000

def z713 : W := mkw 0x13db176c00000010 0x884f6c5db0000000 0x47ff33fe00000000 0x891ffccff8000000

def z714 : W := mkw 0x09005c3604853ec2 0x30240170d81214fb 0x00003c7e00007ff1 0x0c0000f1f80001ff

def z715 : W := mkw 0x24240001fb780008 0x4090900007ede000 0x3f000001fffc0002 0x70fc000007fff000

def z716 : W := mkw 0xffdbff6d40024010 0x9fff6ffdb5000900 0xffffffff8003800f 0x9bfffffffe000e00

def z717 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0xfffffffe6380000f 0xfbfffffff98e0000

def z718 : W := mkw 0xe424a091fb7ad18c 0x4790928247edeb46 0xff00f001fffff1df 0x77fc03c007ffffc7

def z719 : W := mkw 0x1bdbff6c04836c12 0x9c6f6ffdb0120db0 0x00fffffe0003fe21 0x8c03fffff8000ff8

def z720 : W := mkw 0xfedbeb6c00000010 0x9bfb6fadb0000000 0xffffc3fe0000000e 0x9bffff0ff8000000

def z721 : W := mkw 0xc990ff6d44836c12 0x1f2643fdb5120db0 0xc0fcffffe003fe2d 0xcf03f3ffff800ff8

def z722 : W := mkw 0x0090a2d00002d184 0x0c02428b40000b46 0x00fcf3f00003f1d1 0x8c03f3cfc0000fc7

def z723 : W := mkw 0x09245dbea4e5bfc1 0x20249176fa9396ff 0xc0fcffffe063fffd 0xcf03f3ffff818fff

def z724 : W := mkw 0xf6ff02c1fb78810c 0xcbdbfc0b07ede204 0xffff0381fffc000e 0xf3fffc0e07fff000

def z725 : W := mkw 0xf6ffa2d1fb7ad18c 0xcfdbfe8b47edeb46 0xffff33f1fffc71de 0xfbfffccfc7fff1c7

def z726 : W := mkw 0xffdbff6c16812c12 0x9bff6ffdb05a04b0 0xfffffffe7f807e2f 0xfffffffff9fe01f8

def z727 : W := mkw 0xffdbff6d56836c12 0x9fff6ffdb55a0db0 0xffffffff9c03fe2f 0x9ffffffffe700ff8

def z728 : W := mkw 0xd8d6eb5b6c375ac5 0x4f635bad6db0dd6b 0x781f3c7e7c1c7e22 0x31e07cf1f9f071f8

def z729 : W := mkw 0xf562b58bdad6e743 0x17d58ad62f6b5b9d 0x47e3338e63fc71d0 0x891f8cce398ff1c7

def z730 : W := mkw 0xe4b4a2d1fb7ad18c 0x4f92d28b47edeb46 0xfffcf3f1fffff1df 0xfffff3cfc7ffffc7

def z731 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0xff03fc0fff83fe2f 0xfffc0ff03ffe0ff8

def z732 : W := mkw 0xffdbff6c04812c10 0x9bff6ffdb01204b0 0xffffffffff83fe2f 0xfffffffffffe0ff8

def z733 : W := mkw 0xed24fc93f7efffc6 0x77b493f24fdfbfff 0xff00fc01ffffffff 0x77fc03f007ffffff

def z734 : W := mkw 0x0924ff6dfb780018 0x582493fdb7ede000 0x0000fffffffc0001 0x680003fffffff000

def z735 : W := mkw 0x1862498a8c558b41 0x006189262a31562d 0xf8e3ff8ffc7fffff 0xffe38ffe3ff1ffff

def z736 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0x40fcf3f06063f1d1 0x8d03f3cfc1818fc7

def z737 : W := mkw 0x240000001b180008 0x00900000006c6000 0x3f0000001f9c0002 0x30fc0000007e7000

def z738 : W := mkw 0x1bfffc00adfb6c0a 0xd46ffff002b7edb0 0x00fffc00007ffe21 0x8403fff00001fff8

def z739 : W := mkw 0xfcf2ebc9de53c913 0x9ff3cbaf27794f24 0xb8e0c3819c038004 0x12e3830e06700e00

def z740 : W := mkw 0x1862498a8c558b41 0x006189262a31562d 0xf8ffffff9c7f8fff 0xffe3fffffe71fe3f

def z741 : W := mkw 0xe7b9b6e68c558b51 0x9b9ee6db9a31562d 0x471c30719c7f8ff0 0x651c70c1c671fe3f

def z742 : W := mkw 0x36db036c00000010 0x88db6c0db0000000 0x3fff03fe00000002 0x98fffc0ff8000000

def z743 : W := mkw 0xe4b4a2d1e062d184 0x4f92d28b47818b46 0xfffcf3f1e063f1df 0xdffff3cfc7818fc7

def z744 : W := mkw 0x12db036d56836c12 0x8c4b6c0db55a0db0 0x00ff03ffff83fe20 0xec03fc0ffffe0ff8

def z745 : W := mkw 0x12db036c09180018 0x884b6c0db0246000 0x00ff03fe001c0000 0x8803fc0ff8007000

def z746 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0x7fff3ffe00000002 0x99fffcfff8000000

def z747 : W := mkw 0xf6ffa241fb7a400c 0xcfdbfe8907ede900 0xffff0001fffc000e 0xf3fffc0007fff000

def z748 : W := mkw 0xffdbff6c08100010 0x9bff6ffdb0204000 0xfffffffe1c1c000f 0xbbfffffff8707000

def z749 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0xfffffffe00000e2f 0xfffffffff8000038

def z750 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0x7f1f0001fffc0002 0x71fc7c0007fff000

def z751 : W := mkw 0x1b6f5dbcadf9bd81 0x206dbd76f2b7e6f6 0xfffcf3f1ff83f004 0x13fff3cfc7fe0fc0

def z752 : W := mkw 0x00240093f7efffc6 0x640090024fdfbfff 0x00000001fffffff0 0x6400000007ffffff

def z753 : W := mkw 0xff4bfd2c00000000 0x13fd2ff4b0000000 0xfffffffe0000000f 0x9bfffffff8000000

def z754 : W := mkw 0xfcd6eb5a21ac36d0 0xbbf35bad6886b0db 0xb8e0c38063fc7ff4 0x76e3830e018ff1ff

def z755 : W := mkw 0x00b4a2d1e062d184 0x4c02d28b47818b46 0x00fcf3f1e063f1d1 0xcc03f3cfc7818fc7

def z756 : W := mkw 0x00b4a2d0a062d184 0x4c02d28b42818b46 0x40fcf3f06063f1d9 0xcd03f3cfc1818fc7

def z757 : W := mkw 0xec00e80156836c02 0x17b003a0055a0db0 0xff00c001ff83fe2e 0x77fc030007fe0ff8

def z758 : W := mkw 0xc094a2d02022d184 0x0f02528b40808b46 0xc0fcf3f06063f1dd 0xcf03f3cfc1818fc7

def z759 : W := mkw 0xffdbff6c13080018 0x9bff6ffdb04c2000 0xfffffffe0380000f 0x9bfffffff80e0000

def z760 : W := mkw 0x364b012c1b180018 0x80d92c04b06c6000 0x3f03000e1f9c0002 0x30fc0c00387e7000

def z761 : W := mkw 0xe500b40156836c02 0x179402d0055a0db0 0xff003001ff83fe2e 0x77fc00c007fe0ff8

def z762 : W := mkw 0xf6ff0109fb780008 0xc3dbfc0427ede000 0xffff038ffffc000e 0xfbfffc0e3ffff000

def z763 : W := mkw 0xe799b66400000010 0x9b9e66d990000000 0xc7fffffe0000000f 0x8b1ffffff8000000

def z764 : W := mkw 0xd2dba36c00000010 0x8b4b6e8db0000000 0x80ffc3fe00000004 0x8a03ff0ff8000000

def z765 : W := mkw 0x1adb4b6c00000010 0x886b6d2db0000000 0xb8ffc3fe00000004 0x9ae3ff0ff8000000

def z766 : W := mkw 0xf6db036c00000010 0x8bdb6c0db0000000 0xb8ff03fe00000004 0x9ae3fc0ff8000000

def z767 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0xffffc381fffc000f 0xfbffff0e07fff000

def z768 : W := mkw 0x2db45ed0b6e1bd86 0x58b6d17b42db86f6 0x3ffc0ff01fe00ff2 0xb8fff03fc07f803f

def z769 : W := mkw 0xf6ffa36dfb780018 0xcbdbfe8db7ede000 0xfffff3fffffc000f 0xfbffffcffffff000

def z770 : W := mkw 0xd2dba36d40024010 0x8f4b6e8db5000900 0xc0fff3ffe003f00d 0xcf03ffcfff800fc0

def z771 : W := mkw 0x366f0091fb7ad18c 0xc4d9bc0247edeb46 0x3f030001fffff1d2 0x74fc0c0007ffffc7

def z772 : W := mkw 0x124b012c00000000 0x00492c04b0000000 0x00ff03fe00000000 0x8803fc0ff8000000

def z773 : W := mkw 0xe6bd0001fb780008 0xc39af40007ede000 0xff1c0001fffc000e 0x73fc700007fff000

def z774 : W := mkw 0xed90fe4156836c02 0x1fb643f9055a0db0 0xffe0ff81ff83fe2f 0x77ff83fe07fe0ff8

def z775 : W := mkw 0x00240093edffffc5 0x640090024fb7ffff 0x00000001fffffff0 0x6400000007ffffff

def z776 : W := mkw 0x364f00017b380008 0xc0d93c0005ece000 0x3f0300007f9c0002 0x30fc0c0001fe7000

def z777 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0xffff0001fffc0004 0x93fffc0007fff000

def z778 : W := mkw 0xee0de837772f5ac2 0x37b837a0dddcbd6b 0xb81fc07f9c7f81d4 0x9ae07f01fe71fe07

def z779 : W := mkw 0xc0b4a2d0a062d184 0x4f02d28b42818b46 0xc0fcf3f00063f1dd 0x8f03f3cfc0018fc7

def z780 : W := mkw 0xe400000152000000 0x0390000005480000 0xff030001fffc000e 0xf3fc0c0007fff000

def z781 : W := mkw 0x00240093e16ed3c4 0x640090024f85bb4f 0x00000001e07ff1d0 0x440000000781ffc7

def z782 : W := mkw 0x36ff0000bb780008 0xc0dbfc0002ede000 0x7fff00007ffc000a 0xf1fffc0001fff000

def z783 : W := mkw 0xf4660001fb780008 0x43d1980007ede000 0xffe30001fffc000e 0xf3ff8c0007fff000

def z784 : W := mkw 0xe404000173280000 0x0390100005cca000 0xff000001fffc000e 0x73fc000007fff000

def z785 : W := mkw 0xffdbff6c1a100018 0x9bff6ffdb0684000 0xfffffffe1c00000f 0x9bfffffff8700000

def z786 : W := mkw 0x3f4b5d2c00000010 0x90fd2d74b0000000 0xfffffffe0000000f 0x9bfffffff8000000

def z787 : W := mkw 0xffdbff6c00802410 0x9bff6ffdb0020090 0xfffffffe03800e2f 0xbbfffffff80e0038

def z788 : W := mkw 0xc0b0a2d08042d184 0x0f02c28b42010b46 0xc0fcf3f18063f1dd 0xcf03f3cfc6018fc7

def z789 : W := mkw 0xf6ffa001fb7a400a 0xd7dbfe8007ede900 0xffff0001fffc000e 0xf3fffc0007fff000

def z790 : W := mkw 0x3f4b5d2e178d2e52 0xb0fd2d74b85e34b9 0x3f030c0e1f9c0e22 0x30fc0c30387e7038

def z791 : W := mkw 0xee9d498b772d8b49 0xc3ba75262ddcb62d 0x471ccf8e63838ff1 0x0d1c733e398e0e3f

def z792 : W := mkw 0x00240092a16c93c4 0x600090024a85b24f 0x00000000007c01d0 0x000000000001f007

def z793 : W := mkw 0xffdbff6c01080010 0x9bff6ffdb0042000 0xfffffffe039c000f 0xbbfffffff80e7000

def z794 : W := mkw 0x0900ff7e04877ed2 0x3c2403fdf8121dfb 0x0000fffe0003fff1 0x0c0003fff8000fff

def z795 : W := mkw 0xf6ff03fdfb78919c 0xcbdbfc0ff7ede246 0xffff03fffffc01de 0xfbfffc0ffffff007

def z796 : W := mkw 0xf6ffa2d1fb78918c 0xcbdbfe8b47ede246 0xfffff3f1fffc01df 0xfbffffcfc7fff007

def z797 : W := mkw 0x1842490a04050a40 0x0061092428101429 0xb8e3cf8f9c7f8fff 0xfee38f3e3e71fe3f

def z798 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0xbf00cc01ff83fe26 0x76fc033007fe0ff8

def z799 : W := mkw 0xf6ffa2d1fb7ad18c 0xcfdbfe8b47edeb46 0xffff3071fffff1de 0xf7fffcc1c7ffffc7

def z800 : W := mkw 0xf6dba36c00000010 0x8bdb6e8db0000000 0xfffff3fe0000000f 0x9bffffcff8000000

def z801 : W := mkw 0x36db00001b180008 0x80db6c00006c6000 0x3fff00001f9c0002 0xb0fffc00007e7000

def z802 : W := mkw 0x36db036c1b180018 0x88db6c0db06c6000 0x3fff03fe1f9c0002 0xb8fffc0ff87e7000

def z803 : W := mkw 0xffdbff6c04010810 0x9bff6ffdb0100420 0xfffffffe1c000e2f 0xbbfffffff8700038

def z804 : W := mkw 0xffdbff6c16812c12 0x9bff6ffdb05a04b0 0xffffffff9f838e2f 0xfffffffffe7e0e38

def z805 : W := mkw 0x134b152c00000000 0x004d2c54b0000000 0x47ff3ffe0000000b 0x891ffcfff8000000

def z806 : W := mkw 0xffdbff6d52000010 0x9bff6ffdb5480000 0xfffffffe6380000f 0x9bfffffff98e0000

def z807 : W := mkw 0xf6db00015b180008 0xc3db6c00056c6000 0x3f0300001f9c0002 0x30fc0c00007e7000

def z808 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0x80fcf3f18063f1d5 0x8e03f3cfc6018fc7

def z809 : W := mkw 0x030d143621ac36c0 0x200c3450d886b0db 0xff1f3c7ffffc7fff 0xfffc7cf1fffff1ff

def z810 : W := mkw 0x2400000156836c02 0x04900000055a0db0 0x3f000001ff83fe22 0x74fc000007fe0ff8

def z811 : W := mkw 0xf6ff0091fb78918c 0xc3dbfc0247ede246 0xffff0001fffc01de 0xf3fffc0007fff007

def z812 : W := mkw 0xed00fc0004812c00 0x13b403f0001204b0 0xff00fc01ff83fe2f 0x77fc03f007fe0ff8

def z813 : W := mkw 0xed24fc93ffffffc3 0x37b493f24fffffff 0xff00fc01ffffffff 0x77fc03f007ffffff

def z814 : W := mkw 0xc0b4a2d0a0609180 0x0b02d28b42818246 0xc0fcf3f1e063f1dd 0xcf03f3cfc7818fc7

def z815 : W := mkw 0xc3b9b6e7c1cee744 0x6f0ee6db9f073b9d 0x87e3cf8f839f8e26 0x221f8f3e3e0e7e38

def z816 : W := mkw 0xffdbff6c00024010 0x9fff6ffdb0000900 0xfffffffe0003f00f 0x9ffffffff8000fc0

def z817 : W := mkw 0x36ff0001fb780008 0xc0dbfc0007ede000 0x3fff0001fffc0002 0xf0fffc0007fff000

def z818 : W := mkw 0x364f00003b380008 0x80d93c0000ece000 0x7f1f00007f9c0002 0x31fc7c0001fe7000

def z819 : W := mkw 0xf5f21437dad436c8 0xe3d7c850df6b50db 0xb8e03c7f9c007ff5 0x1ee380f1fe7001ff

def z820 : W := mkw 0xf6ff0091fb789188 0xc3dbfc0247ede246 0xfffff3f1fffff1df 0xffffffcfc7ffffc7

def z821 : W := mkw 0xc0b40091e0609180 0x4302d00247818246 0xc0fcf3f1e063f1dd 0xcf03f3cfc7818fc7

def z822 : W := mkw 0x3f6f5dbde062d194 0xd4fdbd76f7818b46 0x3f030c0fe063f1d2 0x54fc0c303f818fc7

def z823 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0xff00fc01ffe3ffff 0xfffc03f007ff8fff

def z824 : W := mkw 0x364b00001b180008 0x80d92c00006c6000 0x7f1f00001f9c000a 0xb1fc7c00007e7000

def z825 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0xfffffffe6000700f 0xdffffffff98001c0

def z826 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0xffffc001ffff800f 0xf7ffff0007fffe00

def z827 : W := mkw 0xf6ffa3fdfb7ad19c 0xcfdbfe8ff7edeb46 0xfffff3fffffff1df 0xffffffcfffffffc7

def z828 : W := mkw 0xf4f6a2d1fa72d184 0x4fd3da8b47e9cb46 0xfffff3f1fffff1df 0xffffffcfc7ffffc7

def z829 : W := mkw 0xed24fc93fef7ffc7 0x57b493f24ffbdfff 0xff00fc01ffffffff 0x77fc03f007ffffff

def z830 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0xfffffffe007c000f 0xfbfffffff801f000

def z831 : W := mkw 0x09005d2e04852e41 0x20240174b81214b9 0x00000c0e00000e20 0x0000003038000038

def z832 : W := mkw 0x12ff0000a9780008 0xc04bfc0002a5e000 0xffff0001fffc000e 0xf3fffc0007fff000

def z833 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0xffff3001fffc700f 0xf7fffcc007fff1c0

def z834 : W := mkw 0x13db176c00802410 0x884f6c5db0020090 0x47ff3ffe63807e2b 0xed1ffcfff98e01f8

def z835 : W := mkw 0x00b402d0a0609184 0x4802d00b42818246 0xc0fcf3f1e063f1dd 0xcf03f3cfc7818fc7

def z836 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0xff1cfc71ff83fe2f 0xfffc73f1c7fe0ff8

def z837 : W := mkw 0xc0b4a2d1e16ad184 0x4f02d28b4785ab46 0xc0fcf3f1e3fff1dd 0xef03f3cfc78fffc7

def z838 : W := mkw 0x13db176c00000010 0x884f6c5db0000000 0x00ff3ffe00000001 0x8803fcfff8000000

def z839 : W := mkw 0x344200001a100000 0x00d1080000684000 0x3f0300001f9c0002 0x30fc0c00007e7000

def z840 : W := mkw 0xf6db00015b180008 0x83db6c00056c6000 0xffff0001ff9c000e 0xf3fffc0007fe7000

def z841 : W := mkw 0x12dba36c00000010 0x884b6e8db0000000 0x00fff3fe00000001 0x8803ffcff8000000

def z842 : W := mkw 0x0900fc0004836c02 0x142403f000120db0 0xff00fc01ff83fe2f 0x77fc03f007fe0ff8

def z843 : W := mkw 0x36ff0000bb780008 0xc0dbfc0002ede000 0xbfff00019ffc000e 0xf2fffc00067ff000

def z844 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0xffff0001fffc01df 0xfffffc0007fff007

def z845 : W := mkw 0x00240092a97c93c1 0x200090024aa5f24f 0x00000000007c01d0 0x000000000001f007

def z846 : W := mkw 0xffdbff6d52826412 0x9fff6ffdb54a0990 0xfffffffe63807e2f 0xfffffffff98e01f8

def z847 : W := mkw 0x18d24b4800000000 0x0863492d20000000 0xb8ffcffe0000000f 0x9ae3ff3ff8000000

def z848 : W := mkw 0xed90ff6d56836c12 0x1fb643fdb55a0db0 0xfffcffffff83fe2f 0xfffff3fffffe0ff8

def z849 : W := mkw 0xe4b4a2d1f262d186 0x5f92d28b47c98b46 0xc0fcf3f1e063f1dd 0xcf03f3cfc7818fc7

def z850 : W := mkw 0xffdbff6d40826410 0x9fff6ffdb5020990 0xffffffffe383fe2f 0xffffffffff8e0ff8

def z851 : W := mkw 0x00240093fbfef7cc 0x640090024feffbdf 0x00000001fffffff0 0x6400000007ffffff

def z852 : W := mkw 0x366b00009b580008 0x80d9ac00026d6000 0xbfe300019f9c0006 0x32ff8c00067e7000

def z853 : W := mkw 0x09005d3e04853ec1 0x20240174f81214fb 0x00003c7e00007ff1 0x0c0000f1f80001ff

def z854 : W := mkw 0x00240092a9fcb7c1 0x200090024aa7f2df 0x0000000063fc7ff0 0x64000000018ff1ff

def z855 : W := mkw 0xffdbff6c12000010 0x9bff6ffdb0480000 0xfffffffe1f80000f 0xbbfffffff87e0000

def z856 : W := mkw 0x12ff02f6a97c93cc 0xe84bfc0bdaa5f24f 0x00ff03fe007c01d0 0x8803fc0ff801f007

def z857 : W := mkw 0x12ff01bea97c93c9 0xe04bfc06faa5f24f 0x00ff03fe007c01d0 0x8803fc0ff801f007

def z858 : W := mkw 0xf4f20001da500008 0xc3d3c80007694000 0xffe30001fffc000e 0xf3ff8c0007fff000

def z859 : W := mkw 0x364b00001b180008 0x80d92c00006c6000 0x7f0300007f9c000a 0x71fc0c0001fe7000

def z860 : W := mkw 0x13db176c00000010 0x884f6c5db0000000 0x07ff0ffe00000002 0x881ffc3ff8000000

def z861 : W := mkw 0x1adb4b6c00000010 0x886b6d2db0000000 0x38ff0ffe00000002 0x98e3fc3ff8000000

def z862 : W := mkw 0x3fdb5f6c00000010 0x98ff6d7db0000000 0xbfffcffe0000000f 0x9affff3ff8000000

def z863 : W := mkw 0x13dbb76c00000010 0x984f6eddb0000000 0x00ff33fe00000000 0x8803fccff8000000

def z864 : W := mkw 0xf6ffa2c1fb788108 0xcbdbfe8b07ede204 0xfffff3f1ffff81df 0xffffffcfc7fffe07

def z865 : W := mkw 0xffdbff6d40000010 0x9bff6ffdb5000000 0xffffffffe000000f 0xdbffffffff800000

def z866 : W := mkw 0x0309142600842640 0x000c245098021099 0x471f3c7e63fc7ffb 0xed1c7cf1f98ff1ff

def z867 : W := mkw 0x3f4b5d2e1f9d2e43 0x30fd2d74b87e74b9 0x3f030c0e1f9c0e22 0x30fc0c30387e7038

def z868 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0xc7fcf3f1e3e3f1df 0xef1ff3cfc78f8fc7

def z869 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0x7fff00007ffc0002 0xb1fffc0001fff000

def z870 : W := mkw 0x00240093e467dbc5 0x440090024f919f6f 0x00000001e063fff0 0x4400000007818fff

def z871 : W := mkw 0xc9b4ffdbe4e7ffc7 0x5f26d3ff6f939fff 0xc0fcffffe063fffd 0xcf03f3ffff818fff

def z872 : W := mkw 0xd9d2ff6c00000010 0x1b674bfdb0000000 0xf8fffffe0000000f 0x9be3fffff8000000

def z873 : W := mkw 0x126f0090a9789180 0x0049bc0242a5e246 0xfffff3f1fffff1df 0xffffffcfc7ffffc7

def z874 : W := mkw 0xf4f60001fa700000 0x43d3d80007e9c000 0xffff0001fffc000e 0xf3fffc0007fff000

def z875 : W := mkw 0xf7dbb76c00000010 0x9bdf6eddb0000000 0xc7fff3fe0000000d 0x8b1fffcff8000000

def z876 : W := mkw 0xffdbff6d44034810 0x9fff6ffdb5100d20 0xfffffffffc03fe2f 0xfffffffffff00ff8

def z877 : W := mkw 0xf6ff0251fb78108c 0xcbdbfc0947ede042 0xffff0071fffc000e 0xf3fffc01c7fff000

def z878 : W := mkw 0xe79db67573aa7492 0xbf9e76d9d5cea9d2 0x471c307063807000 0x011c70c1c18e01c0

def z879 : W := mkw 0xffdbff6c00802410 0x9bff6ffdb0020090 0xfffffffe00007e2f 0x9ffffffff80001f8

def z880 : W := mkw 0xf6ff0091fb7ad18c 0xc7dbfc0247edeb46 0xffffc381fffff1df 0xffffff0e07ffffc7

def z881 : W := mkw 0xc0b4a2d1fa72d18c 0x4f02d28b47e9cb46 0xc0fcf3f1fc63f1dd 0xcf03f3cfc7f18fc7

def z882 : W := mkw 0xf6ff02d1fb7ad18c 0xcfdbfc0b47edeb46 0xffff03f1fffff1de 0xfffffc0fc7ffffc7

def z883 : W := mkw 0x366f0000bb780008 0xc0d9bc0002ede000 0x3f0300001ffc0002 0x30fc0c00007ff000

def z884 : W := mkw 0xe6bda2d1f36ad184 0x4f9af68b47cdab46 0xfffff3f1fffff1df 0xffffffcfc7ffffc7

def z885 : W := mkw 0x0900fc820487ef43 0x142403f208121fbd 0x0000fc000003fff1 0x040003f000000fff

def z886 : W := mkw 0xe40000015b180008 0x03900000056c6000 0xff000001ff9c000e 0x73fc000007fe7000

def z887 : W := mkw 0xffdbff6d40024014 0xdfff6ffdb5000900 0xfffffffe0000000f 0x9bfffffff8000000

def z888 : W := mkw 0xfcf2ebc9de53c907 0x5ff3cbaf27794f24 0xb8e0c3819c038004 0x12e3830e06700e00

def z889 : W := mkw 0x0900fc2604876e42 0x342403f098121db9 0x0000fc0e0003fe21 0x040003f038000ff8

def z890 : W := mkw 0xf6ff0241fb780008 0xcbdbfc0907ede000 0xffff03f1fffc000e 0xfbfffc0fc7fff000

def z891 : W := mkw 0xffdbff6d52024010 0x9fff6ffdb5480900 0xffffffffff83f00f 0xfffffffffffe0fc0

def z892 : W := mkw 0xe4b40001fb780008 0x4392d00007ede000 0xfffc0001fffc000e 0xf3fff00007fff000

def z893 : W := mkw 0xffdbff6c1f992c1a 0x9bff6ffdb07e64b0 0xfffffffe1f9c0e2f 0xbbfffffff87e7038

def z894 : W := mkw 0x1bdbff6c00000010 0x986f6ffdb0000000 0x47fffffe0000000b 0x891ffffff8000000

def z895 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0xffe0ff81ff83fe2f 0xffff83fe07fe0ff8

def z896 : W := mkw 0xf64ba0015b1a4008 0x87d92e80056c6900 0xff03f001ff9ff00f 0x77fc0fc007fe7fc0

def z897 : W := mkw 0xec00480156836c02 0x07b00120055a0db0 0xff00cc01ff83fe2f 0x77fc033007fe0ff8

def z898 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0xffffffff8003800f 0xdffffffffe000e00

def z899 : W := mkw 0xf6df000173280000 0x83db7c0005cca000 0xffff0001fffc000e 0xf3fffc0007fff000

def z900 : W := mkw 0xf7dbb76c00000010 0x9bdf6eddb0000000 0x47ff3ffe0000000b 0x891ffcfff8000000

def z901 : W := mkw 0xf6fb0001db580008 0xc3dbec00076d6000 0xffe30001ff9c000e 0x73ff8c0007fe7000

def z902 : W := mkw 0xe500140156836c02 0x07940050055a0db0 0xff003c01ff83fe2f 0x77fc00f007fe0ff8

def z903 : W := mkw 0x364b00015b180008 0x80d92c00056c6000 0x3f030001ff9c0002 0x70fc0c0007fe7000

def z904 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0xff03fc01fffffe2f 0xf7fc0ff007fffff8

def z905 : W := mkw 0xc9b4ffffe4e7ffc5 0x6f26d3ffff939fff 0xc0fcffffe063fffd 0xcf03f3ffff818fff

def z906 : W := mkw 0xf6fba2c1db5ac10c 0xcfdbee8b076d6b04 0xbfe3c3819f9f8006 0x32ff8f0e067e7e00

def z907 : W := mkw 0xffdbff6c00826412 0x9fff6ffdb0020990 0xfffffffe0000700f 0x9bfffffff80001c0

def z908 : W := mkw 0xf6ffa241fb780018 0xdbdbfe8907ede000 0xffff0001fffc000e 0xf3fffc0007fff000

def z909 : W := mkw 0xffdbff6c04010810 0x9bff6ffdb0100420 0xfffffffe00038e2f 0x9ffffffff8000e38

def z910 : W := mkw 0x0900fffe0485bfd1 0x382403fff81216ff 0x0000fffe0003fff1 0x0c0003fff8000fff

def z911 : W := mkw 0x366f0001fb780008 0xc0d9bc0007ede000 0xbfe30001fffc000e 0xf2ff8c0007fff000

def z912 : W := mkw 0x1bdbff6c00000010 0x986f6ffdb0000000 0xb8fffffe0000000f 0x9ae3fffff8000000

def z913 : W := mkw 0x364ba2d01b1ad18c 0x8cd92e8b406c6b46 0x3f03f3f01f9ff1d3 0x3cfc0fcfc07e7fc7

def z914 : W := mkw 0xcb99ff6c00000010 0x1b2e67fdb0000000 0xc7fffffe0000000f 0x8b1ffffff8000000

def z915 : W := mkw 0x030d143621ac36c0 0x200c3450d886b0db 0xc71ffc7fe3ffffff 0xef1c7ff1ff8fffff

def z916 : W := mkw 0xf4f60001fb780008 0xc3d3d80007ede000 0xffe00001fffc000e 0x73ff800007fff000

def z917 : W := mkw 0x12ff03fea97c93c5 0x684bfc0ffaa5f24f 0x00ff03fe007c01d0 0x8803fc0ff801f007

def z918 : W := mkw 0x00240092ad7d9bc1 0x200090024ab5f66f 0x000000019c7f8ff0 0x640000000671fe3f

def z919 : W := mkw 0xe609000153080000 0x03982400054c2000 0xff030001ff9c000e 0x73fc0c0007fe7000

def z920 : W := mkw 0x00240093e876d3c5 0x440090024fa1db4f 0x00000001e07ff1d0 0x440000000781ffc7

def z921 : W := mkw 0x09005c0156836c02 0x04240170055a0db0 0xff00fc01ff83fe2f 0x77fc03f007fe0ff8

def z922 : W := mkw 0x0090036c00000010 0x0802400db0000000 0x00fc03fe00000000 0x8803f00ff8000000

def z923 : W := mkw 0x1862498a8c558b41 0x006189262a31562d 0xffe3cf8fffff8fff 0xffff8f3e3ffffe3f

def z924 : W := mkw 0x366b0001db580008 0xc0d9ac00076d6000 0x3f0300019f9c0002 0x30fc0c00067e7000

def z925 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0xffffffff9c00000f 0xfbfffffffe700000

def z926 : W := mkw 0x1862498a8c558b41 0x006189262a31562d 0xb8e3cf8f9c7f8ff5 0x9ee38f3e3e71fe3f

def z927 : W := mkw 0x0399166400000000 0x080e645990000000 0x47ff3ffe0000000b 0x891ffcfff8000000

def z928 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0xb8fffffe00000005 0x9ae3fffff8000000

def z929 : W := mkw 0xf6ffa251fb781088 0xcbdbfe8947ede042 0xfffff3f1fffc71df 0xffffffcfc7fff1c7

def z930 : W := mkw 0x0024a2d0a062d184 0x0c00928b42818b46 0xc0fcf3f1e063f1dd 0xcf03f3cfc7818fc7

def z931 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0xbfe30001fffc0006 0x72ff8c0007fff000

def z932 : W := mkw 0x00240092a87493c5 0x400090024aa1d24f 0x00000000007c01d0 0x000000000001f007

def z933 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0x47fffffe00000001 0x891ffffff8000000

def z934 : W := mkw 0x0990ff6c00000010 0x182643fdb0000000 0x00fcfffe00000001 0x8803f3fff8000000

def z935 : W := mkw 0xffdbff6c04034812 0x9fff6ffdb0100d20 0xfffffffe0003800f 0x9bfffffff8000e00

def z936 : W := mkw 0xf6ffa2c1fb7ac10c 0xcfdbfe8b07edeb04 0xffffc381ffff81df 0xffffff0e07fffe07

def z937 : W := mkw 0x1adb4b6c00000010 0x886b6d2db0000000 0x00ffcffe00000001 0x8803ff3ff8000000

def z938 : W := mkw 0xf6fb0001db580008 0xc3dbec00076d6000 0xbfe300019ffc000e 0xf2ff8c00067ff000

def z939 : W := mkw 0xfedbeb6c00000010 0x9bfb6fadb0000000 0xb8ffcffe0000000f 0x9ae3ff3ff8000000

def z940 : W := mkw 0xffdbff6c04836c12 0x9fff6ffdb0120db0 0xfffffffe6383fe2f 0xfffffffff98e0ff8

def z941 : W := mkw 0xf6df00017b380008 0xc3db7c0005ece000 0xff1f0001ff9c000e 0x73fc7c0007fe7000

def z942 : W := mkw 0x00240093ffffffc3 0x240090024fffffff 0x00000001fffffff0 0x6400000007ffffff

def z943 : W := mkw 0xfdd2ff4956836c02 0x1ff74bfd255a0db0 0xffffffffff83fe2f 0xfffffffffffe0ff8

def z944 : W := mkw 0x364b00001b180008 0x80d92c00006c6000 0xbf0300019f9c000e 0x72fc0c00067e7000

def z945 : W := mkw 0xf6db036c00000010 0x8bdb6c0db0000000 0x47ff03fe00000000 0x891ffc0ff8000000

def z946 : W := mkw 0xf6ffa241fb7a4008 0xcfdbfe8907ede900 0xfffff3f1fffff00f 0xffffffcfc7ffffc0

def z947 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0xfffc0001fffc0004 0x73fff00007fff000

def z948 : W := mkw 0xffdb5d2c00000000 0x83ff6d74b0000000 0xfffffffe0000000f 0x9bfffffff8000000

def z949 : W := mkw 0xf6fb00009b580008 0x83dbec00026d6000 0xffff00019ffc000e 0xf3fffc00067ff000

def z950 : W := mkw 0xf6ff0081fb788108 0xc3dbfc0207ede204 0xffffc381ffff800e 0xf3ffff0e07fffe00

def z951 : W := mkw 0x366b00009b580008 0x80d9ac00026d6000 0x3fe300001ffc0002 0xb0ff8c00007ff000

def z952 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0xff00fc01ff83fe26 0x33fc03f007fe0ff8

def z953 : W := mkw 0xf6ff0265fb780018 0xcbdbfc0997ede000 0xffff0071fffc000e 0xf3fffc01c7fff000

def z954 : W := mkw 0xffdbff6d56034812 0x9fff6ffdb5580d20 0xffffffff9c038e2f 0xfffffffffe700e38

def z955 : W := mkw 0x030d143621ac36c0 0x200c3450d886b0db 0x471f3c7e63fc7ff1 0x8d1c7cf1f98ff1ff

def z956 : W := mkw 0xed90fc0156836c02 0x17b643f0055a0db0 0xfffcfc01ff83fe2f 0xf7fff3f007fe0ff8

def z957 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0xff00fc01ff83fe25 0x17fc03f007fe0ff8

def z958 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0xff00f001ff83fe24 0x77fc03c007fe0ff8

def z959 : W := mkw 0x1842490800000000 0x0061092420000000 0xf8fffffe0000000f 0x9be3fffff8000000

def z960 : W := mkw 0x00240093ff7fdbcd 0x440090024ffdff6f 0x00000001fffffff0 0x6400000007ffffff

def z961 : W := mkw 0xfedbeb6c00000010 0x9bfb6fadb0000000 0xf8fff3fe0000000d 0x9be3ffcff8000000

def z962 : W := mkw 0xdadbeb6c00000010 0x8b6b6fadb0000000 0xf8fffffe0000000f 0x9be3fffff8000000

def z963 : W := mkw 0x366f0000bb780008 0x80d9bc0002ede000 0xffff0001fffc000e 0xf3fffc0007fff000

def z964 : W := mkw 0x0900fc1204877ec2 0x342403f048121dfb 0x0000fc000003fff1 0x040003f000000fff

def z965 : W := mkw 0xe79db67573aa7486 0x7f9e76d9d5cea9d2 0x471c307063807000 0x011c70c1c18e01c0

def z966 : W := mkw 0xf6ffa001fb7a4008 0xc7dbfe8007ede900 0xffffc001ffff800e 0xf3ffff0007fffe00

def z967 : W := mkw 0xffdbff6c04812c12 0x9bff6ffdb01204b0 0xfffffffe00000e2f 0x9bfffffff8000038

def z968 : W := mkw 0x12db036c00000010 0x884b6c0db0000000 0x40ff33fe00000009 0x8903fccff8000000

def z969 : W := mkw 0xfdd2ff6c00000010 0x9bf74bfdb0000000 0xf8fcfffe0000000d 0x9be3f3fff8000000

def z970 : W := mkw 0xc890eb4800000000 0x0b2243ad20000000 0xc0fcfffe0000000d 0x8b03f3fff8000000

def z971 : W := mkw 0xed00fd2d56836c12 0x17b403f4b55a0db0 0xff00fc0fff83fe2f 0x77fc03f03ffe0ff8

def z972 : W := mkw 0x1bdb5f6c00000010 0x886f6d7db0000000 0xfffffffe0000000f 0x9bfffffff8000000

def z973 : W := mkw 0xe4b4a2d1f262d18c 0xcf92d28b47c98b46 0xc0fcf3f1e063f1dd 0xcf03f3cfc7818fc7

def z974 : W := mkw 0xf6ff0011fb781088 0xc3dbfc0047ede042 0xffff0001fffc71de 0xf7fffc0007fff1c7

def z975 : W := mkw 0xd3dbb76c00000010 0x8b4f6eddb0000000 0xc7fffffe0000000f 0x8b1ffffff8000000

def z976 : W := mkw 0xf6ff0081fb788108 0xc3dbfc0207ede204 0xffff0381fffc01de 0xfbfffc0e07fff007

def z977 : W := mkw 0x1adb4b6c04010810 0x886b6d2db0100420 0xb8ffcfff9c038e2f 0xfee3ff3ffe700e38

def z978 : W := mkw 0x2d00fc0156836c02 0x14b403f0055a0db0 0x3f00fc01ff83fe23 0x74fc03f007fe0ff8

def z979 : W := mkw 0x00240091e062d184 0x4400900247818b46 0xc0fcf3f1e063f1dd 0xcf03f3cfc7818fc7

def z980 : W := mkw 0xf6ffa001fb7a4008 0xc7dbfe8007ede900 0xffff3001fffc700e 0xf3fffcc007fff1c0

def z981 : W := mkw 0xe69d000173280008 0xc39a740005cca000 0xff1f0001fffc000e 0xf3fc7c0007fff000

def z982 : W := mkw 0xdbdbff6c00000010 0x9b6f6ffdb0000000 0xc0fffffe0000000d 0x8b03fffff8000000

def z983 : W := mkw 0xffdbff6d5f9b6c1a 0x9fff6ffdb57e6db0 0xffffffffff9ffe2f 0xfffffffffffe7ff8

def z984 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0xf8fcf3f1fc63f1df 0xffe3f3cfc7f18fc7

def z985 : W := mkw 0xe4b4a2d1f262d184 0x4f92d28b47c98b46 0xc7fcf3f1e3e3f1dd 0xcf1ff3cfc78f8fc7

def z986 : W := mkw 0x364f00003b380008 0x80d93c0000ece000 0x3f1f00001ffc0002 0xb0fc7c00007ff000

def z987 : W := mkw 0xc824e893ec77dbc5 0x472093a24fb1df6f 0xf800fc01fc7fffff 0x77e003f007f1ffff

def z988 : W := mkw 0x12ff03fea97c93d1 0xa84bfc0ffaa5f24f 0x00ff03fe007c01d0 0x8803fc0ff801f007

def z989 : W := mkw 0xc090a2d14002d184 0x0f02428b45000b46 0xc0fcf3f1e003f1dd 0xcf03f3cfc7800fc7

def z990 : W := mkw 0x3f4b5d2e1f9d2e49 0xa0fd2d74b87e74b9 0x3f030c0e1f9c0e22 0x30fc0c30387e7038

def z991 : W := mkw 0xf6db00001b180008 0x83db6c00006c6000 0xbfe300001f9c0006 0x32ff8c00007e7000

def z992 : W := mkw 0x020d0012212c12c0 0x000834004884b04b 0x471f3c7e63fc7ffb 0xed1c7cf1f98ff1ff

def z993 : W := mkw 0xfedbeb4800000000 0x8bfb6fad20000000 0xfffffffe0000000f 0x9bfffffff8000000

def z994 : W := mkw 0xf64b00015b180008 0x83d92c00056c6000 0xbf0300019f9c0006 0x32fc0c00067e7000

def z995 : W := mkw 0x12db036c00000010 0x884b6c0db0000000 0x47ff03fe0000000a 0x891ffc0ff8000000

def z996 : W := mkw 0x12ff03daa97c93cd 0xc84bfc0f6aa5f24f 0x00ff03fe007c01d0 0x8803fc0ff801f007

def z997 : W := mkw 0xc0b4a2d1e97ad18c 0x4f02d28b47a5eb46 0xc0fcf3f1e07ff1dd 0xcf03f3cfc781ffc7

def z998 : W := mkw 0xe500b40152826400 0x079402d0054a0990 0xff00fc01ff83fe2f 0x77fc03f007fe0ff8

def z999 : W := mkw 0x346200009a500000 0x00d1880002694000 0xbfe300019ffc000e 0xf2ff8c00067ff000

def z1000 : W := mkw 0x124b000009180000 0x00492c0000246000 0x3f0300001f9c0002 0x30fc0c00007e7000

def z1001 : W := mkw 0xf6fb0001db580008 0xc3dbec00076d6000 0xffff00019f9c000e 0xb3fffc00067e7000

def z1002 : W := mkw 0xf6ff0091fb7ad18c 0xc7dbfc0247edeb46 0xffff3071fffff1df 0xfffffcc1c7ffffc7

def z1003 : W := mkw 0xf66b0001db580008 0x83d9ac00076d6000 0xffe30001fffc000e 0xf3ff8c0007fff000

def z1004 : W := mkw 0xffdbff6c00802410 0x9bff6ffdb0020090 0xfffffffe6380700f 0x9bfffffff98e01c0

def z1005 : W := mkw 0xf7dbb76d52826412 0x9fdf6eddb54a0990 0x47ff33fe63807000 0x891ffccff98e01c0

def z1006 : W := mkw 0xc094a2d16022d184 0x4f02528b45808b46 0xc0fcf3f06003f1dd 0x8f03f3cfc1800fc7

def z1007 : W := mkw 0x00240093fffdbfc9 0x600090024ffff6ff 0x00000001fffffff0 0x6400000007ffffff

def z1008 : W := mkw 0xf6ff0011fb781088 0xc3dbfc0047ede042 0xffff0071fffc01de 0xfbfffc01c7fff007

def z1009 : W := mkw 0x00240092a1ecb7c0 0x200090024a87b2df 0x00000001e3fffff0 0x64000000078fffff

def z1010 : W := mkw 0xffdbff6c09180018 0x9bff6ffdb0246000 0xfffffffe001c000f 0x9bfffffff8007000

def z1011 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0xffff3071fffc000f 0xfbfffcc1c7fff000

def z1012 : W := mkw 0x00240092ac759bc5 0x400090024ab1d66f 0x000000019c7f8ff0 0x640000000671fe3f

def z1013 : W := mkw 0xf6ffa091fb7ad18c 0xc7dbfe8247edeb46 0xfffff001fffff1df 0xf7ffffc007ffffc7

def z1014 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0xc0ffffffe063f1df 0xcf03ffffff818fc7

def z1015 : W := mkw 0xf64b00001b180008 0x83d92c00006c6000 0xff0300001f9c000e 0x33fc0c00007e7000

def z1016 : W := mkw 0x0900fdbe0487ffc3 0x342403f6f8121fff 0x0000fffe0003fff1 0x0c0003fff8000fff

def z1017 : W := mkw 0xffdbff6d52000010 0x9bff6ffdb5480000 0xffffffff9c00000f 0x9bfffffffe700000

def z1018 : W := mkw 0x09005d8a0485af43 0x10240176281216bd 0x0000cf8e00038ff1 0x0c00033e38000e3f

def z1019 : W := mkw 0x1bdb5f6c00000010 0x986f6d7db0000000 0x00ff0ffe00000000 0x8803fc3ff8000000

def z1020 : W := mkw 0xed90ff6c00000010 0x1bb643fdb0000000 0xfffcfffe0000000f 0x9bfff3fff8000000

def z1021 : W := mkw 0xf6db036d52000010 0x8bdb6c0db5480000 0xffff03ffff80000e 0xfbfffc0ffffe0000

def z1022 : W := mkw 0x3f4b5d2e1e952e53 0x90fd2d74b87a54b9 0x3f030c0e1f9c0e22 0x30fc0c30387e7038

def z1023 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0xfffffffe00000006 0x13fffffff8000000

def z1024 : W := mkw 0xffdbff6d52802410 0x9bff6ffdb54a0090 0xffffffffff807e2f 0xfffffffffffe01f8

def z1025 : W := mkw 0xf6fb0001da500000 0x83dbec0007694000 0xffff0001fffc000e 0xf3fffc0007fff000

def z1026 : W := mkw 0xf6ffa251fb7a508c 0xcfdbfe8947ede942 0xfffff3f1fffc700f 0xfbffffcfc7fff1c0

def z1027 : W := mkw 0xc094a25160225080 0x0f02528945808942 0xc0fcf3f1e063f1dd 0xcf03f3cfc7818fc7

def z1028 : W := mkw 0xdbdbff6c00000000 0x0b6f6ffdb0000000 0xfffffffe0000000f 0x9bfffffff8000000

def z1029 : W := mkw 0x36ff02d0bb78918c 0xc8dbfc0b42ede246 0x3fff03f01ffc01d2 0xb8fffc0fc07ff007

def z1030 : W := mkw 0x1062000088500000 0x0041880002214000 0xffe30001fffc000e 0xf3ff8c0007fff000

def z1031 : W := mkw 0x364f00003b380008 0x80d93c0000ece000 0x3f0300007ffc0002 0x70fc0c0001fff000

def z1032 : W := mkw 0x0900fd0a04876e43 0x142403f428121db9 0x0000fc0e0003fe21 0x040003f038000ff8

def z1033 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0xbfff00019ffc0006 0xb2fffc00067ff000

def z1034 : W := mkw 0x2609000013080000 0x00982400004c2000 0x3f0300001f9c0002 0x30fc0c00007e7000

def z1035 : W := mkw 0x09005dae0485af41 0x20240176b81216bd 0x0000cf8e00038ff1 0x0c00033e38000e3f

def z1036 : W := mkw 0x366f0001fb780008 0xc0d9bc0007ede000 0x7f1f0001fffc000a 0xf1fc7c0007fff000

def z1037 : W := mkw 0x00240093fef7ffc7 0x440090024ffbdfff 0x00000001fffffff0 0x6400000007ffffff

def z1038 : W := mkw 0xffdbff6d56836c12 0x9fff6ffdb55a0db0 0xfffffffe6383fe2f 0x9ffffffff98e0ff8

def z1039 : W := mkw 0xc090a24000000000 0x0b02428900000000 0xc0fffffe0000000f 0x8b03fffff8000000

def z1040 : W := mkw 0xf6df00003b380008 0x83db7c0000ece000 0xffff00007ffc000e 0xf3fffc0001fff000

def z1041 : W := mkw 0x09005c2604852e42 0x30240170981214b9 0x00000c0e00000e20 0x0000003038000038

def z1042 : W := mkw 0xe60da011732a5080 0x0798368045cca942 0xff1ff071fffff1df 0xfffc7fc1c7ffffc7

def z1043 : W := mkw 0xec00e80156034800 0x07b003a005580d20 0xff00fc01ff83fe2f 0x77fc03f007fe0ff8

def z1044 : W := mkw 0xc0b4a2d1e872d184 0x4f02d28b47a1cb46 0xc0fcf3f1fc7ff1dd 0xef03f3cfc7f1ffc7

def z1045 : W := mkw 0xf64f00017b380008 0x83d93c0005ece000 0xff1f0001fffc000e 0xf3fc7c0007fff000

def z1046 : W := mkw 0xc9b4fef7e4e7ffc6 0x7f26d3fbdf939fff 0xc0fcffffe063fffd 0xcf03f3ffff818fff

def z1047 : W := mkw 0xd2db036c00000010 0x8b4b6c0db0000000 0xc0ff03fe0000000c 0x8b03fc0ff8000000

def z1048 : W := mkw 0x364b00001b180008 0x80d92c00006c6000 0x3f0300001ffc000a 0xf0fc0c00007ff000

def z1049 : W := mkw 0x0309142400000000 0x000c245090000000 0xc7fffffe0000000f 0x8b1ffffff8000000

def z1050 : W := mkw 0xf6ff012dfb780018 0xc3dbfc04b7ede000 0xffff000ffffc000e 0xf3fffc003ffff000

def z1051 : W := mkw 0xc399b66540826400 0x0f0e66d995020990 0xc7ffffffe383fe2f 0xef1fffffff8e0ff8

def z1052 : W := mkw 0xef99ff6c00000010 0x9bbe67fdb0000000 0xc7fcfffe0000000d 0x8b1ff3fff8000000

def z1053 : W := mkw 0xed00fd0956836c02 0x17b403f4255a0db0 0xff00ff8fff83fe2f 0x7ffc03fe3ffe0ff8

def z1054 : W := mkw 0xffdbff6d52826412 0x9fff6ffdb54a0990 0xffffffffff80700f 0xfbfffffffffe01c0

def z1055 : W := mkw 0xf6ffa001fb780008 0xc3dbfe8007ede000 0xfffff001fffc000f 0xf3ffffc007fff000

def z1056 : W := mkw 0xf6ff0081fb788108 0xc3dbfc0207ede204 0xffff0001ffff81de 0xf7fffc0007fffe07

def z1057 : W := mkw 0x124f000029380000 0x00493c0000a4e000 0x7f1f00007ffc000a 0xf1fc7c0001fff000

def z1058 : W := mkw 0xffdbff6d56010810 0x9bff6ffdb5580420 0xffffffffff838e2f 0xfffffffffffe0e38

def z1059 : W := mkw 0x0900fc0204876e42 0x142403f008121db9 0x0000fc0e0003fff1 0x0c0003f038000fff

def z1060 : W := mkw 0xc124b493e1eef7c4 0x670492d24f87bbdf 0xc700fc01e3ffffff 0x671c03f0078fffff

def z1061 : W := mkw 0x2d005c0156836c02 0x14b40170055a0db0 0x7f003c01ff83fe2b 0x75fc00f007fe0ff8

def z1062 : W := mkw 0x12db036c00000010 0x884b6c0db0000000 0xb8ff03fe0000000e 0x9ae3fc0ff8000000

def z1063 : W := mkw 0xe400a00156836c02 0x07900280055a0db0 0xff00f001ff83fe2f 0x77fc03c007fe0ff8

def z1064 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0xc0fff3f1e07ff1df 0xef03ffcfc781ffc7

def z1065 : W := mkw 0xffdbff6d56836c12 0x9fff6ffdb55a0db0 0xfffffffe7f807e2f 0xbbfffffff9fe01f8

def z1066 : W := mkw 0xc900fc0144836c00 0x072403f005120db0 0xff00fc01ff83fe2f 0x77fc03f007fe0ff8

def z1067 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0xfffffffe006001df 0xdffffffff8018007

def z1068 : W := mkw 0x0900fef60487ffc6 0x3c2403fbd8121fff 0x0000fffe0003fff1 0x0c0003fff8000fff

def z1069 : W := mkw 0xed00ff4956836c12 0x1fb403fd255a0db0 0xff00ff81ff83fe2f 0x77fc03fe07fe0ff8

def z1070 : W := mkw 0xf6ffa2d1fb7ad18c 0xcfdbfe8b47edeb46 0xffffc381fffff1de 0xf7ffff0e07ffffc7

def z1071 : W := mkw 0xd2ffa2d1e97ad184 0x4f4bfe8b47a5eb46 0xfffff3f1fffff1df 0xffffffcfc7ffffc7

def z1072 : W := mkw 0xf6ff0035fb781088 0xe3dbfc00d7ede042 0xffff0071fffc000e 0xf3fffc01c7fff000

def z1073 : W := mkw 0xe62d0001fb780008 0x4398b40007ede000 0xff1f0001fffc000e 0xf3fc7c0007fff000

def z1074 : W := mkw 0xd2dba36c00000010 0x8b4b6e8db0000000 0x40ff33fe00000000 0x8903fccff8000000

def z1075 : W := mkw 0xe6bd0001f3680000 0x439af40007cda000 0xffff0001fffc000e 0xf3fffc0007fff000

def z1076 : W := mkw 0xf6ffa2c1fb7ac10c 0xcfdbfe8b07edeb04 0xfffff381fffff00f 0xf7ffffce07ffffc0

def z1077 : W := mkw 0xe4200001da500000 0x0390800007694000 0xff000001fffc000e 0x73fc000007fff000

def z1078 : W := mkw 0x126f0001fb780008 0x4049bc0007ede000 0xffff0001fffc000e 0xf3fffc0007fff000

def z1079 : W := mkw 0xf6ffa241fb780008 0xcbdbfe8907ede000 0xffffc381fffc000e 0xf3ffff0e07fff000

def z1080 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0xbfffcffe00000006 0x9affff3ff8000000

def z1081 : W := mkw 0x0820488284458b40 0x002081220a11162d 0xb8e3cf8f9c7f8fff 0xfee38f3e3e71fe3f

def z1082 : W := mkw 0xffdbff6d56034812 0x9fff6ffdb5580d20 0xffffffffff83800f 0xfbfffffffffe0e00

def z1083 : W := mkw 0xed005c0156836c02 0x17b40170055a0db0 0xff000c01ff83fe2e 0x77fc003007fe0ff8

def z1084 : W := mkw 0xffdbff6c12802412 0x9bff6ffdb04a0090 0xfffffffe0380000f 0x9bfffffff80e0000

def z1085 : W := mkw 0xc090a36c00000010 0x0b02428db0000000 0xc0fcf3fe0000000d 0x8b03f3cff8000000

def z1086 : W := mkw 0xf6ff0025fb780008 0xc3dbfc0097ede000 0xffff007ffffc000e 0xfbfffc01fffff000

def z1087 : W := mkw 0x00240093e066d3c4 0x440090024f819b4f 0x00000001e07ffff0 0x640000000781ffff

def z1088 : W := mkw 0xf6ff0000a9780000 0x83dbfc0002a5e000 0xffff0001fffc000e 0xf3fffc0007fff000

def z1089 : W := mkw 0x366b00809b588108 0x80d9ac02026d6204 0xbfe3c3819fff81df 0xfeff8f0e067ffe07

def z1090 : W := mkw 0xe79db67573aa748c 0xef9e76d9d5cea9d2 0x471c307063807000 0x011c70c1c18e01c0

def z1091 : W := mkw 0xf6df00017b380008 0xc3db7c0005ece000 0xffff00007f9c000e 0xb3fffc0001fe7000

def z1092 : W := mkw 0xc0b0a2c1c042c100 0x0f02c28b07010b04 0xc0fcf3f1e063f1dd 0xcf03f3cfc7818fc7

def z1093 : W := mkw 0x3f4b5d2e0d9d2e51 0xb0fd2d74b83674b9 0x3f030c0e1f9c0e22 0x30fc0c30387e7038

def z1094 : W := mkw 0xf462a081da52c100 0x07d18a8207694b04 0xffe3f381fffff1df 0xffff8fce07ffffc7

def z1095 : W := mkw 0x0104141220a436c0 0x00041050488290db 0x471f3c7e63fc7ffb 0xed1c7cf1f98ff1ff

def z1096 : W := mkw 0xffdbff6c16836c12 0x9fff6ffdb05a0db0 0xfffffffe1f83fe2f 0xbffffffff87e0ff8

def z1097 : W := mkw 0x030d143621ac36c0 0x200c3450d886b0db 0x471f3c7e63fc7ff2 0x651c7cf1f98ff1ff

def z1098 : W := mkw 0xf6ff02d1fb78918c 0xcbdbfc0b47ede246 0xffffc3f1ffff81df 0xffffff0fc7fffe07

def z1099 : W := mkw 0xf6ffa2d1fb7ad18c 0xcfdbfe8b47edeb46 0xffffc3f1ffff81de 0xfbffff0fc7fffe07

def z1100 : W := mkw 0xe4b4a2d1f262d184 0x4f92d28b47c98b46 0xf8fcf3f1fc63f1dd 0xdfe3f3cfc7f18fc7

def z1101 : W := mkw 0xf6ffa251fb7a508c 0xcfdbfe8947ede942 0xfffff071fffff00f 0xf7ffffc1c7ffffc0

def z1102 : W := mkw 0xc190b66400000000 0x0b0642d990000000 0xc0fcfffe0000000d 0x8b03f3fff8000000

def z1103 : W := mkw 0xf6ffa2c1fb7ac10c 0xcfdbfe8b07edeb04 0xfffff3f1ffff800f 0xfbffffcfc7fffe00

def z1104 : W := mkw 0xffdbff6d5b180018 0x9bff6ffdb56c6000 0xffffffffff9c000f 0xfbfffffffffe7000

def z1105 : W := mkw 0xf66f0001fb780008 0xc3d9bc0007ede000 0xff030001fffc000e 0x73fc0c0007fff000

def z1106 : W := mkw 0xffdbff6d44836c12 0x9fff6ffdb5120db0 0xffffffffe003fe2f 0xdfffffffff800ff8

def z1107 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0xc0fcf3f1e063f1d4 0x4703f3cfc7818fc7

def z1108 : W := mkw 0x126b000089580000 0x0049ac0002256000 0xbfe300019ffc000e 0xf2ff8c00067ff000

def z1109 : W := mkw 0xf7dbb66400000000 0x8bdf6ed990000000 0xfffffffe0000000f 0x9bfffffff8000000

def z1110 : W := mkw 0xc0b4a2d1f262d184 0x4f02d28b47c98b46 0xc0fcf3f1ffe3f1dd 0xef03f3cfc7ff8fc7

def z1111 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0xffff0c01fffc0e2f 0xf7fffc3007fff038

def z1112 : W := mkw 0xd2ff0001e9780000 0x434bfc0007a5e000 0xffff0001fffc000e 0xf3fffc0007fff000

def z1113 : W := mkw 0xff4bfd2d56836c02 0x17fd2ff4b55a0db0 0xffffffffff83fe2f 0xfffffffffffe0ff8

def z1114 : W := mkw 0xffdbff6c16010812 0x9bff6ffdb0580420 0xfffffffe1c00000f 0x9bfffffff8700000

def z1115 : W := mkw 0xf6ff02d1fb78918c 0xcbdbfc0b47ede246 0xffff33f1fffc71df 0xfffffccfc7fff1c7

def z1116 : W := mkw 0xed00fc0156836c02 0x17b403f0055a0db0 0x7f003c01ff83fe22 0x75fc00f007fe0ff8

def z1117 : W := mkw 0xffdbff6c04010810 0x9bff6ffdb0100420 0xffffffff9c03800f 0x9bfffffffe700e00

def z1118 : W := mkw 0xc299a26400000000 0x0b0a668990000000 0xc0fff3fe0000000d 0x8b03ffcff8000000

def z1119 : W := mkw 0xfdd2ff4800000000 0x1bf74bfd20000000 0xfffffffe0000000f 0x9bfffffff8000000

def z1120 : W := mkw 0xd8d2eb4944034800 0x0f634bad25100d20 0xf8fffffffc03fe2f 0xffe3fffffff00ff8

def z1121 : W := mkw 0x1862498a8c558b41 0x006189262a31562d 0xb8e3cf8f9c7f8ff6 0x76e38f3e3e71fe3f

def z1122 : W := mkw 0x37db176c00000010 0x98df6c5db0000000 0x07ff03fe00000000 0x881ffc0ff8000000

def z1123 : W := mkw 0xf6dba36c00000010 0x9bdb6e8db0000000 0x00ff03fe00000000 0x8803fc0ff8000000

def z1124 : W := mkw 0xf6ffa251fb7a508c 0xcfdbfe8947ede942 0xffff3071fffc71df 0xfffffcc1c7fff1c7

def z1125 : W := mkw 0xef99fe6400000000 0x1bbe67f990000000 0xfffffffe0000000f 0x9bfffffff8000000

def z1126 : W := mkw 0x12db036c00000010 0x884b6c0db0000000 0x00ff0ffe0000000b 0x8803fc3ff8000000

def z1127 : W := mkw 0xed00fc2556836c02 0x17b403f0955a0db0 0xff00fc7fff83fe2f 0x7ffc03f1fffe0ff8

def z1128 : W := mkw 0x364f00103b381088 0x80d93c0040ece042 0x7f1f30707ffc71db 0xfdfc7cc1c1fff1c7

def z1129 : W := mkw 0xf6dba2401b180008 0x8bdb6e89006c6000 0xfffff3f01f9c000f 0xbbffffcfc07e7000

def z1130 : W := mkw 0xf6ff0011fb781088 0xc3dbfc0047ede042 0xffff3071fffc700e 0xf3fffcc1c7fff1c0

def z1131 : W := mkw 0x3edb4b6c00000010 0x98fb6d2db0000000 0x38ff03fe00000000 0x98e3fc0ff8000000

def z1132 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0xffff0001ff9c0006 0x33fffc0007fe7000

def z1133 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0xc0fcfff1e063ffff 0xef03f3ffc7818fff

def z1134 : W := mkw 0xffdbff6d56836c12 0x9fff6ffdb55a0db0 0xffffffff9f838e2f 0xbbfffffffe7e0e38

def z1135 : W := mkw 0x3fdbff6c00000010 0x98ff6ffdb0000000 0x3ffffffe00000003 0x98fffffff8000000

def z1136 : W := mkw 0x260d000033280000 0x0098340000cca000 0x7f1f00007ffc000a 0xf1fc7c0001fff000

def z1137 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0xc0fcf3f1e063f1d4 0x8b03f3cfc7818fc7

def z1138 : W := mkw 0x10d2034800000000 0x0843480d20000000 0x00ff03fe00000000 0x8803fc0ff8000000

def z1139 : W := mkw 0xf6ff0081fb7ac10c 0xc7dbfc0207edeb04 0xffff0001ffff800e 0xf3fffc0007fffe00

def z1140 : W := mkw 0xffdbff6c0c110811 0x9bff6ffdb0304420 0xfffffffe1c00000f 0x9bfffffff8700000

def z1141 : W := mkw 0xfedbeb6d56034812 0x9ffb6fadb5580d20 0xb8ffc3ff9c038004 0x9ae3ff0ffe700e00

def z1142 : W := mkw 0xed00fe6556836c12 0x1fb403f9955a0db0 0xff00fc71ff83fe2f 0x77fc03f1c7fe0ff8

def z1143 : W := mkw 0xffdb5f6c00000010 0x9bff6d7db0000000 0xffff0ffe0000000e 0x9bfffc3ff8000000

def z1144 : W := mkw 0xf6ff0001fb7a4008 0xc7dbfc0007ede900 0xffff0001fffff00e 0xf7fffc0007ffffc0

def z1145 : W := mkw 0x1062008288548340 0x004188020a21520d 0xb8e3cf8f9c7f8fff 0xfee38f3e3e71fe3f

def z1146 : W := mkw 0xffdbff6d56812c12 0x9bff6ffdb55a04b0 0xffffffffff800e2f 0xfbfffffffffe0038

def z1147 : W := mkw 0xf6ff0349fb780018 0xcbdbfc0d27ede000 0xffff0381fffc000e 0xf3fffc0e07fff000

def z1148 : W := mkw 0xf66f0001fb780000 0x03d9bc0007ede000 0xffff0001fffc000e 0xf3fffc0007fff000

def z1149 : W := mkw 0xc0b4a2d1e062d184 0x4f02d28b47818b46 0xc0fcf3f1e003f1d5 0x0f03f3cfc7800fc7

def z1150 : W := mkw 0x030d143621ac36c0 0x200c3450d886b0db 0x471f3c7e63fc7ff2 0xa91c7cf1f98ff1ff

def z1151 : W := mkw 0x00b4a2d0a062d184 0x4c02d28b42818b46 0x80fcf3f18063f1dd 0xce03f3cfc6018fc7

def z1152 : W := mkw 0xf6ff0001fb780008 0xc3dbfc0007ede000 0xffff0c0ffffc000f 0xfbfffc303ffff000

def z1153 : W := mkw 0x1862498a8c558b41 0x006189262a31562d 0xb8e3cf8f9c7f8ff6 0xbae38f3e3e71fe3f

def z1154 : W := mkw 0x0299026400000000 0x080a640990000000 0x00ff03fe00000000 0x8803fc0ff8000000

def z1155 : W := mkw 0x00240093e0e6f7c4 0x640090024f839bdf 0x00000001e063fff0 0x4400000007818fff

def z1156 : W := mkw 0xffdbff6c04836c12 0x9fff6ffdb0120db0 0xffffffff9c03fe2f 0xfffffffffe700ff8

def z1157 : W := mkw 0x2d005c0016812c02 0x10b40170005a04b0 0xff00fc01ff83fe2f 0x77fc03f007fe0ff8

def z1158 : W := mkw 0xfcd2eb4800000010 0x9bf34bad20000000 0xf8fffffe0000000f 0x9be3fffff8000000

def z1159 : W := mkw 0xffdbff6d52826412 0x9fff6ffdb54a0990 0xffffffffe383f00f 0xdfffffffff8e0fc0

def z1160 : W := mkw 0xffdbff6d40024010 0x9fff6ffdb5000900 0xfffffffe6000700f 0x9bfffffff98001c0

def z1161 : W := mkw 0xf6ff0189fb788109 0xc3dbfc0627ede204 0xffff0381fffc000e 0xf3fffc0e07fff000

def z1162 : W := mkw 0x020d000021280000 0x000834000084a000 0xff1f0001fffc000e 0xf3fc7c0007fff000

def z1163 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0xfffcfffe00000005 0x1bfff3fff8000000

def z1164 : W := mkw 0xc0b0a2d1c042d184 0x4f02c28b47010b46 0xc0fcf3f18003f1dd 0x8f03f3cfc6000fc7

def z1165 : W := mkw 0x09005d0a04852e43 0x10240174281214b9 0x00000c0e00000e20 0x0000003038000038

def z1166 : W := mkw 0xed00fe4156836c02 0x1fb403f9055a0db0 0xff00fff1ff83fe2f 0x7ffc03ffc7fe0ff8

def z1167 : W := mkw 0xf6db00001b180008 0x83db6c00006c6000 0x7f1f00001f9c0002 0x31fc7c00007e7000

def z1168 : W := mkw 0xc024a091e062d180 0x0700928247818b46 0xc0fcf3f1e063f1dd 0xcf03f3cfc7818fc7

def z1169 : W := mkw 0x00240092a1ecb7c4 0x600090024a87b2df 0x0000000063fc7ff0 0x64000000018ff1ff

def z1170 : W := mkw 0xffdbff6d52000018 0xdbff6ffdb5480000 0xfffffffe0000000f 0x9bfffffff8000000

def z1171 : W := mkw 0xc904fc3764a77ec2 0x372413f0dd929dfb 0xc01cfc7fe063fffd 0xcf0073f1ff818fff

def z1172 : W := mkw 0x00240092ac759bc1 0x000090024ab1d66f 0x00000001fc7ffff0 0x6400000007f1ffff

def z1173 : W := mkw 0xf7db176c00000010 0x8bdf6c5db0000000 0xffff3ffe0000000f 0x9bfffcfff8000000

def z1174 : W := mkw 0xf6ffa241fb780008 0xcbdbfe8907ede000 0xffff3071fffc000e 0xf3fffcc1c7fff000

def z1175 : W := mkw 0xffdbff6d56034812 0x9fff6ffdb5580d20 0xfffffffffc03f00f 0xdffffffffff00fc0

def z1176 : W := mkw 0x36fb00009b580008 0xc0dbec00026d6000 0x3fe300001f9c0002 0x30ff8c00007e7000

def z1177 : W := mkw 0xf6ffa081fb7ac108 0xc7dbfe8207edeb04 0xfffff381fffff1df 0xffffffce07ffffc7

def z1178 : W := mkw 0xed005c0156812c00 0x03b40170055a04b0 0xff00fc01ff83fe2f 0x77fc03f007fe0ff8

def z1179 : W := mkw 0xf6ff0000bb780008 0xc3dbfc0002ede000 0xffff00001ffc000e 0xb3fffc00007ff000

def z1180 : W := mkw 0x366b00009b580008 0x80d9ac00026d6000 0x3f0300019ffc0002 0x70fc0c00067ff000

def z1181 : W := mkw 0x030d143621ac36c0 0x200c3450d886b0db 0xc7fffffe63fc7fff 0xef1ffffff98ff1ff

def z1182 : W := mkw 0x0900ffda0487ffc7 0x1c2403ff68121fff 0x0000fffe0003fff1 0x0c0003fff8000fff

def z1183 : W := mkw 0xf7dbb76c00000010 0x9bdf6eddb0000000 0xffff33fe0000000e 0x9bfffccff8000000

def z1184 : W := mkw 0xc920fd8bc4c7ef43 0x172483f62f131fbd 0xc0e0ff8fe063fffd 0xcf0383fe3f818fff

def z1185 : W := mkw 0xf6ff0011fb7a508c 0xc7dbfc0047ede942 0xffff0001fffc700e 0xf3fffc0007fff1c0

def z1186 : W := mkw 0xed90fc0156836c0a 0xd7b643f0055a0db0 0xff00fc01ff83fe2f 0x77fc03f007fe0ff8

def z1187 : W := mkw 0xffdbff6c01882410 0xbbff6ffdb0062090 0xfffffffe0380000f 0x9bfffffff80e0000

def z1188 : W := mkw 0x09005c3604853ec0 0x20240170d81214fb 0x0000fc7e0003fff1 0x0c0003f1f8000fff

def z1189 : W := mkw 0xe4b4a2d1e062d194 0xdf92d28b47818b46 0xc0fcf3f1e063f1dd 0xcf03f3cfc7818fc7

def z1190 : W := mkw 0xd0d2a34800000000 0x0b434a8d20000000 0xc0fff3fe0000000d 0x8b03ffcff8000000

def z1191 : W := mkw 0xef99fe6556836c02 0x1fbe67f9955a0db0 0xffffffffff83fe2f 0xfffffffffffe0ff8

def z1192 : W := mkw 0x3fdb5f6c00000010 0x98ff6d7db0000000 0x7fff3ffe0000000b 0x99fffcfff8000000

def z1193 : W := mkw 0x1adbeb6c00000010 0x986b6fadb0000000 0x00ffc3fe00000000 0x8803ff0ff8000000

def z1194 : W := mkw 0x3fdb5f6c16812c12 0x98ff6d7db05a04b0 0x3fff0ffe1f800e22 0xb8fffc3ff87e0038

def z1195 : W := mkw 0x0900fffe0487ffc5 0x2c2403fff8121fff 0x0000fffe0003fff1 0x0c0003fff8000fff

def z1196 : W := mkw 0xed90fe4156836c06 0x5fb643f9055a0db0 0xff00fc01ff83fe2f 0x77fc03f007fe0ff8

def z1197 : W := mkw 0xf6df00017b380008 0xc3db7c0005ece000 0x7f1f00007ffc000a 0xf1fc7c0001fff000

def z1198 : W := mkw 0xf6ffa011fb7a5088 0xc7dbfe8047ede942 0xfffff071fffff1df 0xffffffc1c7ffffc7

def z1199 : W := mkw 0x12db036c00000010 0x884b6c0db0000000 0x80ffc3fe0000000d 0x8a03ff0ff8000000

def z1200 : W := mkw 0x1b4bff6c00000010 0x186d2ffdb0000000 0xfffffffe0000000f 0x9bfffffff8000000

def z1201 : W := mkw 0xf6ffa2d1fb7ad18c 0xcfdbfe8b47edeb46 0xfffff3f1fffff00e 0xf3ffffcfc7ffffc0

def z1202 : W := mkw 0x09005d8a0485af41 0x00240176281216bd 0x0000ff8e0003fff1 0x0c0003fe38000fff

def z1203 : W := mkw 0xf6dfa2517b3a508c 0xcfdb7e8945ece942 0x7f1f30707f9c7002 0x31fc7cc1c1fe71c0

def z1204 : W := mkw 0x36df00003b380008 0xc0db7c0000ece000 0x3f1f00001f9c0002 0x30fc7c00007e7000

def z1205 : W := mkw 0xc0b4a2d1f36ad18c 0x4f02d28b47cdab46 0xc0fcf3f1e3e3f1dd 0xcf03f3cfc78f8fc7

def z1206 : W := mkw 0xf64b00015b180008 0x83d92c00056c6000 0x7f0300007f9c0002 0x31fc0c0001fe7000

def z1207 : W := mkw 0xffdbff6d56836c12 0x9fff6ffdb55a0db0 0xffffffffff83f00f 0x9bfffffffffe0fc0

def z1208 : W := mkw 0xed90fe4156836c02 0x1fb643f9055a0db0 0xff1cfc71ff83fe2f 0x77fc73f1c7fe0ff8

def z1209 : W := mkw 0x1b4b5d2c04812c00 0x006d2d74b01204b0 0xffffffffff83fe2f 0xfffffffffffe0ff8

def z1210 : W := mkw 0xffdbff6c00000010 0x9bff6ffdb0000000 0xfffff3fe00000004 0x9bffffcff8000000

def z1211 : W := mkw 0x09245c92adfdbfc1 0x202491724ab7f6ff 0xff00fc01ffffffff 0x77fc03f007ffffff

def z1212 : W := mkw 0x1a4b492c00000000 0x00692d24b0000000 0xb8ffcffe0000000f 0x9ae3ff3ff8000000

def z1213 : W := mkw 0xf44200015a100000 0x03d1080005684000 0xff030001ff9c000e 0x73fc0c0007fe7000

def z1214 : W := mkw 0xfedb4b6c00000010 0x8bfb6d2db0000000 0xffffcffe0000000f 0x9bffff3ff8000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z8,z1,z2,z9,z4,z5]),(0,[z10,z7,z1,z2,z4,z5,z11]),(0,[z7,z1,z2,z4,z5,z12,z6])],[(0,[z13,z1,z14,z2,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z15]),(0,[z7,z16,z1,z2,z4,z5,z6]),(0,[z7,z1,z17,z2,z4,z6,z18]),(0,[z7,z19,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z20])],[(0,[z7,z1,z2,z4,z5,z21,z6]),(0,[z7,z1,z2,z22,z4,z5,z6]),(0,[z7,z23,z1,z2,z4,z5,z6]),(0,[z24,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z25,z5,z6]),(0,[z26,z7,z1,z27,z2,z4,z5]),(0,[z28,z7,z29,z1,z2,z5,z6]),(0,[z7,z1,z30,z2,z4,z5,z6])],[(0,[z31,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z32,z33,z4,z5]),(0,[z7,z8,z1,z2,z34,z4,z5]),(0,[z7,z35,z1,z2,z36,z5,z6]),(0,[z7,z1,z2,z36,z4,z5,z11]),(0,[z7,z1,z37,z2,z4,z5,z6])],[(0,[z38,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z39,z2,z4,z5,z6]),(0,[z40,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z41,z5,z6]),(0,[z7,z42,z1,z2,z4,z5,z6]),(1,[z7,z1,z2,z43,z5,z11]),(0,[z7,z44,z8,z1,z2,z4,z5]),(0,[z45,z7,z1,z46,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z47,z6]),(0,[z7,z1,z48,z2,z4,z5,z6]),(0,[z7,z1,z49,z17,z2,z4,z6])],[(0,[z50,z7,z1,z2,z4,z5,z6]),(0,[z51,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z52,z4,z5,z6]),(0,[z28,z7,z1,z2,z53,z5,z6]),(0,[z54,z7,z1,z2,z4,z5,z6])],[(0,[z55,z7,z1,z2,z4,z56,z6]),(0,[z55,z7,z8,z1,z2,z4,z5]),(0,[z57,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z58,z4,z5,z6])]],
   [[(0,[z7,z1,z59,z60,z2,z4,z5]),(0,[z7,z8,z1,z2,z4,z5,z56]),(0,[z61,z7,z1,z17,z2,z4,z6]),(0,[z7,z62,z1,z17,z2,z4,z6]),(0,[z7,z1,z63,z2,z4,z5,z6]),(0,[z7,z1,z2,z64,z4,z5,z6])],[(0,[z7,z1,z60,z4,z65,z5,z6]),(0,[z7,z1,z17,z66,z2,z4,z6]),(0,[z7,z1,z67,z2,z4,z5,z6])],[(0,[z68,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z69,z4,z5,z6]),(0,[z7,z8,z1,z2,z4,z5,z70]),(0,[z7,z1,z2,z4,z71,z5,z6]),(0,[z7,z1,z60,z2,z4,z5,z72]),(0,[z7,z1,z73,z2,z4,z5,z6]),(0,[z74,z7,z1,z2,z4,z5,z6])],[(0,[z10,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z53,z4,z6,z75])],[(0,[z7,z76,z1,z2,z4,z5,z6]),(0,[z77,z7,z1,z2,z4,z78,z6]),(0,[z79,z7,z80,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z81,z6]),(0,[z7,z1,z2,z4,z5,z6,z82])],[(0,[z7,z8,z1,z14,z2,z4,z5]),(0,[z83,z7,z84,z1,z2,z4,z6]),(0,[z7,z1,z2,z4,z5,z85,z6]),(0,[z86,z7,z1,z87,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z6,z88]),(0,[z7,z1,z89,z2,z4,z5,z6]),(0,[z90,z7,z1,z2,z4,z5,z6])],[(0,[z91,z7,z1,z2,z4,z5,z11]),(0,[z83,z7,z1,z2,z4,z5,z6]),(0,[z7,z92,z1,z2,z4,z5,z6]),(0,[z7,z1,z93,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z94]),(0,[z7,z1,z95,z2,z4,z5,z6]),(0,[z7,z84,z1,z17,z2,z4,z6])],[(0,[z7,z96,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z97,z4,z5,z6]),(1,[z7,z1,z2,z4,z56,z6]),(0,[z7,z1,z17,z17,z2,z4,z6])]],
   [[(0,[z7,z98,z1,z99,z2,z4,z6]),(0,[z7,z1,z17,z2,z4,z78,z6]),(0,[z7,z1,z2,z100,z4,z5,z6]),(0,[z7,z1,z101,z60,z2,z4,z6]),(0,[z7,z1,z17,z2,z102,z4,z6]),(0,[z7,z8,z1,z87,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z103,z6]),(0,[z7,z1,z2,z104,z4,z5,z11])],[(1,[z7,z1,z2,z4,z105,z6]),(0,[z77,z7,z1,z2,z4,z56,z6]),(0,[z7,z1,z2,z4,z5,z6,z106]),(0,[z7,z107,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z6,z6]),(0,[z7,z1,z2,z34,z4,z56,z6]),(0,[z7,z1,z2,z108,z4,z5,z6]),(0,[z109,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z59,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z56,z110,z6]),(1,[z7,z1,z17,z2,z4,z111])],[(0,[z7,z112,z1,z2,z4,z5,z11]),(0,[z7,z35,z2,z4,z5,z113,z6]),(0,[z7,z114,z1,z2,z4,z5,z6]),(0,[z115,z7,z1,z2,z4,z5,z6]),(0,[z7,z116,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z4,z4,z5,z6]),(0,[z7,z1,z2,z117,z4,z5,z6]),(0,[z7,z1,z2,z118,z4,z5,z6]),(0,[z28,z7,z1,z119,z2,z5,z6]),(0,[z7,z1,z2,z4,z5,z11,z18]),(0,[z120,z7,z1,z2,z4,z5,z11])],[(0,[z7,z1,z2,z121,z4,z5,z6]),(0,[z122,z7,z1,z2,z4,z5,z6]),(0,[z83,z7,z123,z1,z2,z4,z6]),(0,[z7,z1,z124,z2,z4,z5,z6]),(0,[z125,z7,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z126,z4,z5,z6]),(0,[z127,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z128,z4,z5,z6]),(0,[z7,z1,z129,z2,z4,z5,z6]),(0,[z7,z1,z2,z130,z4,z5,z6]),(0,[z131,z7,z1,z2,z4,z5,z6])],[(0,[z77,z7,z132,z1,z2,z4,z6]),(0,[z133,z7,z1,z2,z4,z134,z6]),(0,[z7,z1,z17,z2,z43,z4,z6])]],
   [[(0,[z0,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z4,z65,z56,z6]),(1,[z74,z7,z1,z17,z4,z6])],[(0,[z7,z1,z2,z135,z4,z5,z6]),(0,[z7,z136,z8,z1,z2,z4,z5]),(0,[z137,z7,z1,z2,z4,z5,z6]),(0,[z7,z123,z1,z2,z4,z5,z11]),(0,[z7,z1,z87,z2,z4,z5,z18])],[(0,[z138,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z139,z2,z4,z5,z6]),(0,[z7,z8,z1,z2,z4,z5,z140]),(0,[z141,z7,z1,z2,z4,z5,z6]),(0,[z7,z136,z1,z2,z5,z113,z6]),(0,[z142,z7,z1,z2,z4,z5,z6]),(1,[z7,z8,z1,z2,z5,z11]),(0,[z7,z1,z2,z4,z5,z143,z6])],[(0,[z7,z1,z2,z4,z5,z6,z144]),(0,[z7,z145,z1,z2,z4,z5,z6]),(0,[z7,z35,z1,z17,z2,z4,z6]),(0,[z146,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z27,z4,z5,z6,z18])],[(0,[z7,z1,z2,z4,z5,z147,z6]),(0,[z7,z1,z2,z148,z4,z5,z6]),(0,[z7,z149,z1,z2,z4,z5,z6]),(0,[z7,z1,z150,z2,z4,z5,z6]),(1,[z7,z1,z101,z2,z4,z6]),(0,[z7,z151,z1,z2,z4,z5,z6]),(0,[z45,z7,z1,z2,z4,z5,z11])],[(0,[z7,z1,z2,z152,z4,z5,z6]),(1,[z7,z80,z153,z4,z5,z6]),(0,[z154,z7,z1,z2,z4,z56,z6]),(0,[z7,z8,z1,z155,z2,z4,z5])],[(0,[z7,z1,z14,z2,z4,z156,z6]),(0,[z7,z1,z17,z2,z157,z4,z6]),(0,[z7,z158,z8,z1,z2,z4,z5])],[(0,[z55,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z159]),(0,[z7,z1,z160,z2,z4,z5,z6]),(0,[z7,z1,z161,z2,z4,z5,z6]),(0,[z133,z7,z1,z2,z4,z5,z11]),(0,[z7,z1,z2,z162,z4,z5,z6]),(0,[z7,z8,z1,z2,z4,z5,z18])]],
   [[(0,[z163,z7,z164,z1,z2,z4,z5])],[(0,[z165,z7,z1,z17,z2,z4,z6]),(0,[z7,z166,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z167,z5,z6]),(0,[z7,z80,z153,z2,z4,z5,z6]),(0,[z7,z123,z1,z2,z53,z4,z6]),(0,[z7,z1,z17,z2,z4,z168,z6])],[(0,[z7,z1,z2,z4,z169,z5,z6]),(0,[z7,z1,z2,z4,z170,z5,z6]),(0,[z7,z171,z1,z2,z4,z5,z11]),(0,[z172,z7,z1,z2,z4,z5,z6])],[(0,[z13,z7,z1,z2,z4,z56,z6]),(0,[z91,z7,z35,z1,z2,z5,z6]),(0,[z7,z1,z2,z173,z4,z174,z6]),(0,[z7,z1,z2,z4,z5,z140,z6]),(0,[z163,z7,z1,z2,z4,z5,z175]),(0,[z176,z7,z1,z2,z4,z5,z6]),(1,[z7,z1,z177,z2,z4,z5]),(1,[z133,z7,z1,z119,z5,z6]),(1,[z7,z1,z17,z2,z102,z4]),(1,[z7,z1,z2,z4,z103,z6]),(0,[z7,z84,z1,z2,z4,z6,z75]),(0,[z7,z1,z2,z178,z4,z5,z6])],[(0,[z7,z8,z1,z153,z2,z4,z5]),(0,[z7,z1,z17,z2,z4,z6,z75]),(0,[z45,z7,z1,z2,z53,z4,z6])],[(0,[z7,z179,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z180,z5,z6]),(0,[z7,z1,z181,z2,z4,z5,z6]),(0,[z7,z1,z2,z43,z4,z56,z6])],[(0,[z7,z1,z2,z4,z5,z182,z6]),(0,[z7,z136,z1,z2,z4,z5,z11]),(0,[z7,z1,z2,z4,z5,z183,z6]),(0,[z7,z1,z2,z4,z5,z184,z6]),(0,[z26,z7,z1,z87,z4,z5,z6]),(0,[z7,z185,z1,z2,z4,z6,z186])],[(1,[z7,z1,z2,z4,z5,z6]),(0,[z187,z26,z7,z1,z2,z4,z5]),(0,[z7,z188,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z189,z4,z5,z6]),(0,[z190,z7,z8,z1,z2,z4,z5])]],
   [[(1,[z86,z1,z2,z4,z5,z140]),(0,[z7,z1,z2,z4,z5,z191,z6]),(0,[z7,z136,z2,z36,z4,z5,z6]),(0,[z7,z132,z1,z17,z2,z4,z6]),(0,[z7,z192,z1,z2,z4,z5,z6]),(0,[z193,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z102,z4,z5,z6])],[(0,[z7,z1,z153,z2,z4,z56,z6]),(0,[z7,z35,z136,z2,z4,z5,z6]),(0,[z7,z1,z194,z2,z4,z5,z6]),(1,[z7,z8,z1,z2,z4,z56]),(0,[z7,z84,z1,z2,z4,z195,z5])],[(0,[z7,z1,z2,z34,z4,z5,z6]),(0,[z7,z1,z2,z196,z4,z5,z6]),(0,[z197,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z48,z17,z2,z4,z6]),(1,[z7,z1,z2,z198,z5,z6])],[(0,[z7,z1,z199,z2,z4,z5,z6]),(0,[z7,z1,z87,z2,z4,z56,z6]),(0,[z7,z1,z2,z4,z5,z200,z6])],[(0,[z7,z201,z1,z2,z4,z5,z6])],[],[(0,[z86,z7,z1,z2,z4,z56,z6]),(0,[z86,z7,z8,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z202,z6]),(0,[z7,z1,z2,z203,z4,z5,z6]),(0,[z7,z204,z1,z2,z4,z5,z6]),(0,[z7,z1,z205,z2,z4,z5,z6])],[(1,[z7,z1,z206,z4,z5,z6]),(0,[z207,z7,z1,z2,z4,z5,z6]),(0,[z165,z7,z80,z1,z4,z5,z6]),(0,[z208,z7,z1,z2,z4,z5,z6]),(0,[z7,z80,z1,z2,z4,z5,z11]),(1,[z7,z1,z2,z4,z5,z202]),(0,[z7,z1,z2,z209,z4,z5,z6]),(0,[z210,z7,z1,z2,z4,z5,z6]),(0,[z74,z7,z1,z17,z2,z4,z6]),(0,[z7,z211,z8,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z168,z6,z186])]],
   [[(0,[z212,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z173,z4,z5,z6]),(0,[z7,z1,z2,z213,z4,z5,z6]),(0,[z7,z1,z214,z153,z2,z4,z6]),(0,[z215,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z216,z6]),(0,[z7,z1,z2,z4,z56,z6,z186]),(0,[z74,z7,z1,z17,z4,z5,z6])],[(0,[z7,z1,z99,z2,z4,z56,z6]),(0,[z7,z1,z17,z2,z33,z4,z6]),(0,[z217,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z218,z4,z5,z6]),(0,[z7,z1,z2,z4,z56,z6,z175]),(0,[z219,z7,z1,z2,z4,z5,z6]),(1,[z187,z7,z2,z9,z4,z5]),(0,[z7,z8,z1,z2,z4,z56,z6])],[(0,[z26,z7,z164,z1,z2,z4,z5]),(0,[z74,z7,z1,z4,z65,z5,z6]),(0,[z7,z1,z220,z2,z4,z5,z6])],[(0,[z112,z1,z99,z2,z4,z5,z6]),(0,[z7,z8,z112,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z6,z221]),(0,[z83,z7,z1,z17,z2,z4,z6]),(0,[z222,z7,z1,z2,z4,z5,z6]),(0,[z7,z223,z1,z2,z4,z5,z6]),(0,[z224,z7,z1,z2,z4,z5,z6]),(0,[z225,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z226,z2,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z227,z6]),(0,[z26,z7,z1,z2,z4,z5,z186]),(1,[z7,z8,z1,z2,z228,z4]),(0,[z7,z1,z2,z4,z5,z229,z6])],[(0,[z230,z1,z99,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z231,z5,z6]),(0,[z7,z1,z2,z4,z232,z5,z6])],[(0,[z7,z1,z233,z2,z4,z5,z6]),(0,[z234,z7,z1,z2,z4,z5,z6]),(0,[z133,z7,z1,z119,z4,z5,z6]),(0,[z28,z7,z8,z1,z2,z4,z5])],[(0,[z235,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z236]),(0,[z7,z1,z237,z2,z4,z5,z6]),(0,[z86,z187,z7,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z238,z6]),(0,[z7,z132,z1,z2,z157,z4,z6]),(1,[z7,z1,z4,z65,z56,z6]),(0,[z7,z1,z87,z4,z5,z56,z6]),(0,[z7,z1,z2,z4,z5,z11,z75]),(0,[z7,z29,z1,z2,z4,z5,z11]),(0,[z7,z1,z2,z4,z239,z5,z6])]],
   [[(0,[z240,z7,z1,z2,z4,z5,z6]),(1,[z7,z241,z1,z2,z4,z6]),(0,[z7,z1,z2,z4,z5,z242,z6]),(0,[z7,z1,z2,z4,z56,z243,z6]),(0,[z7,z1,z2,z4,z244,z5,z6])],[(0,[z7,z1,z2,z3,z4,z56,z6]),(0,[z245,z7,z1,z2,z4,z5,z6]),(0,[z79,z7,z1,z2,z4,z238,z6]),(0,[z7,z1,z2,z246,z4,z5,z6]),(0,[z7,z1,z2,z36,z4,z56,z6]),(0,[z247,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z248,z6]),(0,[z249,z7,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z6,z250]),(0,[z7,z1,z2,z4,z251,z5,z6]),(0,[z7,z1,z2,z252,z4,z56,z6]),(0,[z7,z1,z2,z4,z5,z6,z253]),(0,[z254,z7,z1,z53,z4,z5,z6])],[(0,[z13,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z255]),(0,[z7,z1,z2,z4,z5,z6,z72]),(0,[z256,z7,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z6,z257]),(0,[z7,z1,z258,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z259,z6]),(0,[z7,z1,z2,z4,z5,z260,z6]),(0,[z7,z261,z1,z2,z4,z5,z6]),(0,[z7,z1,z262,z2,z4,z5,z6]),(0,[z7,z1,z17,z2,z36,z4,z6]),(0,[z7,z1,z66,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z263,z5,z6])],[(0,[z230,z7,z1,z17,z2,z4,z6]),(0,[z7,z1,z2,z264,z4,z5,z6]),(0,[z86,z163,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z265,z6]),(0,[z7,z1,z2,z43,z4,z5,z6])],[(0,[z1,z2,z4,z5,z140,z6,z175]),(0,[z7,z1,z2,z4,z5,z266,z6]),(0,[z7,z1,z177,z2,z36,z4,z5]),(0,[z267,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z53,z5,z6,z11])],[(0,[z83,z7,z132,z1,z2,z4,z6]),(0,[z7,z1,z17,z2,z9,z4,z6]),(0,[z7,z8,z1,z60,z2,z4,z5]),(0,[z7,z29,z1,z2,z53,z4,z6]),(0,[z190,z7,z1,z2,z4,z5,z6])]],
   [[(0,[z7,z1,z2,z53,z4,z5,z11]),(0,[z7,z1,z268,z2,z4,z5,z6])],[(0,[z7,z1,z2,z269,z4,z5,z6]),(1,[z7,z1,z2,z4,z5,z270]),(0,[z7,z241,z1,z2,z4,z174,z6]),(0,[z7,z1,z153,z2,z4,z5,z6]),(0,[z7,z271,z1,z2,z4,z5,z6])],[(1,[z165,z1,z33,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z272]),(0,[z7,z1,z17,z2,z34,z4,z6]),(0,[z7,z1,z2,z4,z273,z5,z6]),(0,[z7,z8,z1,z2,z4,z5,z75]),(0,[z7,z274,z1,z2,z4,z5,z11]),(1,[z7,z1,z2,z275,z5,z6])],[(0,[z91,z7,z1,z2,z174,z5,z6]),(0,[z7,z1,z276,z2,z4,z5,z6]),(0,[z7,z164,z1,z2,z4,z5,z11]),(0,[z7,z1,z87,z2,z4,z5,z6]),(0,[z7,z1,z2,z53,z4,z6,z186]),(0,[z28,z7,z1,z2,z4,z5,z11])],[(0,[z55,z7,z1,z17,z2,z4,z6]),(0,[z91,z7,z1,z2,z4,z56,z6]),(0,[z91,z7,z8,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z6,z175]),(0,[z7,z277,z1,z2,z4,z56,z6])],[(0,[z278,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z279,z4,z5,z6]),(0,[z133,z7,z1,z60,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z280,z6]),(0,[z7,z1,z2,z3,z4,z5,z11]),(0,[z86,z7,z1,z2,z4,z5,z6]),(0,[z133,z7,z1,z2,z65,z5,z6]),(0,[z7,z1,z87,z2,z198,z5,z6])],[(1,[z7,z76,z1,z2,z4,z6]),(0,[z281,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z282]),(0,[z7,z211,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z283,z4,z5,z6])]],
   [[(0,[z7,z284,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z78,z5,z11]),(0,[z7,z164,z1,z2,z9,z4,z5]),(0,[z7,z1,z60,z2,z4,z242,z6]),(0,[z7,z8,z1,z27,z2,z4,z5]),(1,[z7,z1,z2,z232,z5,z6])],[(0,[z7,z1,z99,z2,z4,z5,z6]),(0,[z7,z112,z1,z2,z4,z56,z6]),(0,[z7,z285,z1,z2,z4,z5,z6]),(0,[z7,z1,z286,z2,z4,z5,z6]),(0,[z7,z1,z287,z17,z2,z4,z6]),(0,[z7,z8,z1,z2,z4,z5,z6])],[(0,[z288,z7,z1,z2,z4,z5,z6]),(0,[z0,z7,z1,z2,z4,z5,z11]),(0,[z7,z289,z1,z2,z4,z5,z6])],[(0,[z7,z290,z1,z2,z4,z5,z6]),(0,[z291,z7,z1,z2,z4,z5,z6]),(0,[z7,z8,z1,z292,z2,z4,z5])],[(0,[z7,z1,z17,z14,z2,z4,z6]),(0,[z163,z1,z2,z4,z5,z6,z175]),(0,[z7,z1,z2,z4,z5,z6,z293]),(1,[z7,z1,z17,z2,z4,z6])],[(0,[z294,z7,z1,z2,z4,z5,z6]),(0,[z79,z7,z1,z153,z4,z5,z6]),(0,[z295,z7,z1,z2,z4,z5,z6]),(0,[z7,z185,z1,z2,z4,z168,z5])],[(0,[z7,z241,z1,z2,z4,z5,z6]),(0,[z77,z7,z1,z17,z2,z4,z6]),(0,[z7,z296,z1,z2,z4,z5,z6]),(0,[z7,z297,z1,z2,z4,z5,z6]),(0,[z7,z1,z220,z2,z53,z4,z5]),(1,[z7,z1,z2,z53,z5,z11]),(0,[z7,z1,z2,z4,z5,z6,z75]),(0,[z7,z1,z298,z2,z4,z5,z6])],[(0,[z7,z1,z2,z299,z4,z5,z6]),(0,[z300,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z301,z4,z5,z6]),(0,[z302,z7,z1,z2,z4,z5,z6]),(0,[z7,z123,z1,z2,z4,z56,z6]),(0,[z7,z123,z8,z1,z2,z4,z5]),(0,[z7,z1,z17,z87,z2,z4,z6]),(1,[z28,z7,z8,z1,z2,z5])]],
   [[(0,[z7,z1,z2,z4,z5,z303,z6]),(1,[z163,z1,z2,z4,z5,z175]),(0,[z304,z7,z1,z2,z4,z5,z6]),(1,[z7,z1,z2,z4,z5,z72]),(0,[z7,z1,z2,z305,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z306,z6]),(0,[z7,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z307,z6]),(0,[z77,z7,z1,z2,z4,z259,z6]),(0,[z7,z1,z2,z36,z4,z5,z6]),(0,[z7,z1,z2,z4,z308,z113,z6]),(0,[z7,z1,z2,z309,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z310])],[(0,[z7,z164,z1,z2,z4,z5,z70]),(0,[z311,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z312,z6]),(0,[z7,z1,z2,z252,z4,z5,z6]),(0,[z45,z7,z1,z2,z4,z56,z6]),(0,[z45,z7,z8,z1,z2,z4,z5])],[(1,[z7,z1,z313,z2,z4,z5]),(1,[z7,z1,z2,z4,z156,z6]),(0,[z7,z1,z2,z4,z5,z314,z6]),(0,[z7,z204,z1,z17,z2,z4,z6]),(0,[z26,z7,z185,z1,z2,z4,z5]),(0,[z7,z315,z1,z2,z4,z5,z6]),(0,[z7,z8,z1,z2,z4,z5,z316])],[(0,[z317,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z318,z5,z6]),(1,[z7,z1,z214,z2,z4,z6]),(0,[z7,z1,z2,z4,z319,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z320]),(0,[z7,z1,z2,z4,z5,z321,z6])],[(0,[z7,z1,z2,z322,z4,z5,z6]),(0,[z7,z1,z323,z2,z4,z5,z6]),(0,[z7,z1,z17,z2,z4,z259,z6]),(0,[z133,z7,z1,z2,z4,z56,z6]),(0,[z133,z7,z8,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z324,z6])],[(0,[z7,z1,z2,z4,z5,z325,z6])],[(0,[z7,z1,z2,z4,z5,z6,z326])]],
   [[(0,[z91,z0,z1,z2,z4,z5,z6]),(0,[z7,z1,z327,z2,z4,z5,z6]),(0,[z7,z164,z1,z87,z2,z4,z5]),(0,[z7,z1,z119,z60,z2,z5,z6]),(0,[z7,z1,z2,z4,z56,z6,z328]),(0,[z7,z1,z2,z329,z4,z5,z6])],[(0,[z7,z84,z1,z2,z4,z5,z330]),(0,[z7,z185,z8,z1,z2,z4,z5]),(0,[z7,z1,z2,z331,z4,z5,z6])],[(0,[z7,z1,z2,z32,z4,z5,z6]),(0,[z7,z1,z332,z2,z4,z5,z6]),(0,[z86,z7,z1,z2,z4,z5,z140]),(0,[z7,z1,z2,z4,z333,z5,z6]),(0,[z7,z1,z2,z4,z198,z5,z6]),(0,[z7,z1,z334,z87,z2,z4,z6]),(0,[z7,z84,z29,z1,z2,z5,z6]),(0,[z335,z7,z8,z1,z2,z4,z5])],[(0,[z7,z1,z2,z4,z5,z6,z336]),(0,[z7,z1,z2,z4,z5,z6,z337]),(0,[z7,z338,z1,z2,z4,z5,z6]),(0,[z339,z7,z1,z2,z4,z5,z6]),(0,[z7,z84,z1,z2,z4,z6,z186])],[(0,[z91,z7,z1,z2,z4,z5,z6]),(0,[z7,z136,z1,z2,z4,z56,z6]),(0,[z340,z7,z1,z2,z4,z5,z6]),(1,[z7,z1,z119,z2,z5,z11]),(0,[z7,z277,z1,z2,z4,z5,z6]),(0,[z7,z1,z17,z2,z4,z6,z186])],[(0,[z165,z79,z7,z1,z4,z5,z6]),(0,[z7,z1,z17,z2,z4,z6,z175])],[(0,[z7,z1,z2,z341,z4,z5,z6]),(0,[z249,z7,z1,z17,z2,z4,z6]),(0,[z7,z84,z1,z2,z53,z5,z6]),(0,[z7,z1,z2,z104,z4,z5,z6]),(0,[z7,z342,z1,z2,z4,z5,z6])],[(0,[z165,z7,z1,z14,z4,z5,z6]),(0,[z343,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z33,z4,z5,z11]),(0,[z0,z7,z35,z1,z2,z5,z6]),(0,[z7,z1,z2,z344,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z345,z6]),(0,[z7,z44,z1,z2,z4,z5,z6])]],
   [[(0,[z13,z7,z1,z17,z2,z4,z6]),(0,[z163,z7,z1,z2,z4,z5,z11]),(0,[z79,z7,z2,z34,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z346]),(0,[z7,z1,z2,z4,z347,z5,z6])],[(0,[z7,z112,z1,z2,z4,z5,z6]),(0,[z83,z1,z2,z4,z5,z259,z6]),(1,[z7,z1,z2,z4,z5,z293]),(0,[z7,z1,z2,z4,z5,z348,z6]),(0,[z133,z7,z1,z4,z5,z56,z6]),(0,[z7,z261,z1,z17,z2,z4,z6]),(0,[z7,z8,z29,z1,z2,z4,z5])],[(0,[z7,z1,z349,z2,z4,z5,z6]),(0,[z120,z7,z1,z2,z4,z5,z6])],[(0,[z350,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z351,z4,z5,z6]),(0,[z7,z1,z17,z153,z2,z4,z6]),(0,[z7,z1,z2,z4,z56,z56,z6])],[(0,[z7,z1,z352,z2,z4,z5,z6]),(0,[z7,z76,z1,z99,z2,z4,z6]),(0,[z353,z7,z1,z2,z4,z5,z6]),(0,[z354,z7,z1,z2,z34,z4,z5]),(0,[z7,z1,z2,z4,z56,z113,z6]),(0,[z7,z355,z1,z2,z4,z5,z6]),(0,[z356,z7,z1,z2,z4,z5,z6])],[(0,[z7,z357,z1,z2,z4,z5,z6]),(0,[z7,z80,z1,z2,z4,z56,z6]),(0,[z7,z8,z1,z2,z53,z4,z5])],[(0,[z7,z1,z2,z4,z5,z6,z358]),(0,[z7,z123,z84,z1,z2,z4,z6]),(1,[z7,z1,z359,z2,z5,z6]),(0,[z7,z1,z87,z4,z5,z6,z18]),(0,[z7,z185,z1,z2,z4,z5,z11]),(1,[z45,z7,z185,z1,z2,z4])],[(0,[z7,z123,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z360,z6]),(0,[z187,z7,z8,z1,z2,z4,z5]),(1,[z7,z1,z2,z4,z195,z5])]],
   [[(0,[z7,z1,z2,z4,z5,z110,z6]),(0,[z7,z1,z2,z4,z308,z5,z6]),(0,[z7,z1,z361,z2,z4,z5,z6]),(0,[z7,z1,z362,z2,z4,z5,z6])],[(0,[z1,z14,z2,z33,z4,z5,z6]),(0,[z363,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z364,z2,z4,z5,z6]),(0,[z7,z1,z292,z2,z4,z5,z11]),(1,[z7,z1,z2,z4,z5,z320]),(0,[z45,z7,z84,z1,z2,z4,z6]),(1,[z7,z1,z58,z4,z5,z6])],[(0,[z7,z365,z1,z2,z4,z5,z6]),(0,[z165,z13,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z33,z4,z5,z6]),(0,[z7,z366,z1,z2,z4,z5,z6]),(0,[z28,z7,z1,z2,z65,z5,z6]),(0,[z45,z7,z1,z2,z4,z5,z6])],[(1,[z7,z1,z2,z32,z4,z5]),(0,[z7,z1,z2,z367,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z368,z6]),(0,[z7,z369,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z370,z6]),(0,[z7,z1,z371,z2,z4,z5,z6])],[(0,[z372,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z373,z2,z4,z5,z6]),(1,[z7,z1,z2,z4,z5,z326]),(0,[z7,z1,z2,z4,z5,z113,z11]),(0,[z374,z7,z1,z2,z4,z5,z6]),(0,[z7,z375,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z376,z4,z5,z6]),(0,[z7,z1,z2,z377,z34,z4,z5]),(0,[z133,z7,z1,z2,z4,z5,z6]),(0,[z7,z29,z1,z2,z4,z56,z6])],[(0,[z7,z1,z99,z17,z2,z4,z6]),(0,[z7,z1,z2,z4,z5,z378,z6]),(0,[z13,z7,z80,z1,z4,z5,z6]),(0,[z91,z1,z2,z4,z174,z5,z6]),(0,[z7,z35,z1,z2,z4,z5,z379]),(0,[z380,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z381,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z56,z6,z11]),(0,[z7,z8,z1,z17,z2,z4,z6])],[(0,[z382,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z383,z5,z6]),(0,[z7,z1,z2,z4,z168,z5,z11]),(0,[z7,z1,z2,z4,z5,z11,z186]),(0,[z7,z1,z2,z384,z4,z5,z6])]],
   [[(0,[z7,z285,z1,z2,z3,z4,z5]),(0,[z7,z8,z1,z2,z3,z4,z5]),(0,[z7,z1,z2,z4,z5,z11,z175]),(0,[z74,z7,z1,z87,z4,z5,z6]),(0,[z7,z171,z1,z2,z4,z5,z6])],[(0,[z7,z1,z385,z2,z4,z5,z6]),(0,[z386,z7,z1,z2,z4,z5,z6]),(0,[z7,z185,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z78,z5,z259,z6]),(0,[z7,z1,z2,z387,z4,z5,z6]),(0,[z7,z1,z2,z4,z388,z5,z6]),(0,[z7,z132,z2,z4,z5,z81,z6]),(0,[z7,z2,z9,z4,z5,z6,z70]),(0,[z7,z1,z17,z2,z102,z4,z5]),(0,[z26,z7,z1,z2,z4,z5,z11])],[(0,[z7,z1,z2,z389,z4,z5,z6]),(0,[z7,z1,z2,z9,z4,z5,z11]),(0,[z7,z8,z1,z119,z2,z4,z5]),(0,[z10,z7,z1,z17,z2,z4,z6]),(0,[z7,z1,z390,z2,z4,z5,z6]),(0,[z7,z1,z391,z2,z4,z5,z6])],[(0,[z392,z7,z1,z2,z4,z5,z6]),(0,[z7,z136,z1,z2,z4,z5,z6]),(0,[z187,z7,z1,z2,z4,z5,z11])],[(0,[z7,z393,z1,z2,z4,z5,z6]),(0,[z165,z7,z1,z2,z4,z394,z6]),(0,[z163,z7,z1,z87,z2,z4,z5]),(0,[z26,z163,z7,z1,z2,z4,z5]),(0,[z7,z1,z2,z395,z4,z5,z6]),(0,[z7,z1,z2,z396,z4,z5,z6]),(1,[z7,z1,z87,z4,z56,z6])],[(1,[z397,z7,z1,z4,z5,z6]),(0,[z7,z398,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z399,z5,z6]),(0,[z91,z7,z1,z2,z4,z5,z270]),(0,[z7,z400,z1,z2,z4,z5,z6]),(0,[z7,z401,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z402,z6]),(0,[z7,z1,z119,z2,z5,z6,z11]),(0,[z7,z1,z2,z53,z4,z56,z6]),(0,[z7,z1,z2,z4,z5,z403,z6])],[(0,[z7,z1,z2,z4,z404,z5,z6]),(0,[z187,z163,z7,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z405,z5,z6]),(0,[z7,z1,z2,z406,z4,z5,z6]),(0,[z7,z407,z1,z2,z4,z5,z6]),(0,[z7,z408,z1,z2,z4,z5,z6])]],
   [[(0,[z79,z7,z8,z1,z2,z4,z5]),(0,[z7,z8,z164,z1,z2,z4,z5]),(0,[z7,z1,z119,z2,z4,z5,z11]),(1,[z7,z1,z17,z4,z56,z6]),(0,[z7,z1,z2,z4,z5,z316,z6])],[(0,[z7,z409,z1,z2,z4,z5,z6]),(0,[z7,z158,z1,z2,z4,z5,z6]),(0,[z83,z7,z1,z2,z4,z259,z6]),(0,[z410,z7,z1,z2,z4,z5,z6]),(0,[z7,z164,z1,z2,z4,z56,z6]),(0,[z187,z7,z1,z2,z9,z4,z5]),(0,[z28,z7,z1,z2,z4,z56,z6]),(0,[z317,z7,z1,z17,z2,z4,z6])],[(0,[z7,z1,z411,z2,z4,z5,z6]),(0,[z412,z7,z1,z2,z4,z5,z6]),(0,[z413,z7,z1,z2,z4,z5,z6]),(0,[z7,z132,z1,z2,z53,z4,z6]),(0,[z414,z7,z1,z2,z4,z5,z6]),(0,[z415,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z416,z4,z5,z6]),(0,[z7,z8,z1,z2,z4,z5,z186])],[(0,[z7,z1,z2,z417,z4,z5,z6]),(0,[z7,z8,z1,z2,z4,z5,z175]),(0,[z7,z185,z1,z87,z2,z4,z5]),(0,[z7,z418,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z419,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z420,z6]),(0,[z7,z1,z101,z2,z4,z5,z6]),(0,[z7,z29,z1,z2,z5,z6,z75])],[(0,[z7,z1,z2,z4,z421,z5,z6]),(0,[z165,z1,z2,z33,z4,z5,z6]),(0,[z77,z83,z1,z2,z4,z5,z6]),(0,[z7,z80,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z422,z5,z6]),(0,[z7,z1,z2,z4,z56,z6,z70])],[(0,[z7,z1,z2,z4,z78,z56,z6]),(0,[z7,z1,z2,z423,z4,z5,z6]),(0,[z7,z1,z17,z60,z2,z4,z6]),(0,[z7,z1,z359,z2,z4,z5,z6])],[(1,[z7,z1,z332,z2,z4,z6]),(0,[z0,z7,z1,z2,z174,z5,z6]),(0,[z7,z1,z2,z4,z424,z5,z6]),(0,[z0,z7,z136,z1,z2,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z15]),(0,[z425,z7,z1,z2,z4,z5,z6]),(0,[z7,z426,z1,z2,z4,z5,z6])]],
   [[(0,[z7,z1,z2,z4,z5,z427,z6]),(0,[z0,z7,z1,z2,z4,z56,z6]),(0,[z0,z7,z8,z1,z2,z4,z5]),(0,[z86,z1,z2,z4,z5,z140,z6])],[(0,[z230,z7,z99,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z428,z6]),(0,[z91,z7,z1,z17,z2,z4,z6]),(0,[z7,z136,z1,z2,z36,z5,z6])],[(0,[z7,z1,z2,z4,z5,z6,z429]),(0,[z7,z1,z430,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z330]),(0,[z431,z7,z1,z2,z4,z5,z11])],[(0,[z7,z1,z2,z4,z5,z6,z432]),(0,[z187,z7,z1,z2,z4,z5,z70]),(0,[z7,z1,z2,z433,z4,z5,z6])],[(0,[z7,z1,z434,z2,z4,z5,z6]),(0,[z7,z8,z1,z2,z4,z65,z5]),(0,[z7,z1,z17,z2,z344,z4,z6])],[(0,[z7,z435,z1,z2,z4,z5,z6]),(0,[z79,z7,z1,z2,z4,z5,z11]),(0,[z436,z7,z1,z2,z4,z5,z6]),(0,[z7,z29,z1,z2,z4,z5,z6])],[(0,[z397,z7,z1,z2,z4,z5,z6]),(0,[z7,z112,z1,z17,z2,z4,z6]),(0,[z91,z7,z136,z1,z2,z5,z6]),(0,[z7,z1,z2,z4,z437,z5,z6]),(0,[z438,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z186])],[(0,[z230,z7,z1,z2,z4,z5,z11]),(0,[z7,z1,z2,z4,z5,z270,z6]),(0,[z7,z1,z439,z2,z4,z5,z6]),(0,[z440,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z17,z27,z2,z4,z6]),(0,[z7,z1,z2,z441,z4,z5,z6])]],
   [[(0,[z7,z442,z1,z2,z4,z5,z6]),(0,[z443,z7,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z444,z4,z5,z6]),(0,[z187,z7,z1,z87,z2,z4,z5]),(0,[z7,z1,z2,z445,z4,z5,z6])],[(0,[z7,z1,z2,z4,z446,z5,z6]),(0,[z447,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z379]),(0,[z7,z1,z177,z2,z4,z5,z6]),(0,[z7,z448,z1,z2,z4,z5,z6]),(0,[z7,z1,z17,z292,z2,z4,z6])],[(0,[z7,z1,z2,z449,z4,z5,z6]),(0,[z7,z1,z2,z36,z4,z5,z293]),(0,[z7,z1,z2,z450,z4,z5,z6])],[(0,[z7,z1,z451,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z452,z6]),(0,[z7,z409,z1,z99,z2,z5,z6]),(0,[z7,z1,z2,z453,z4,z5,z6]),(0,[z7,z1,z2,z454,z4,z5,z6]),(0,[z7,z123,z1,z17,z2,z4,z6])],[(0,[z7,z1,z2,z4,z5,z394,z6]),(1,[z7,z1,z2,z4,z238,z6]),(1,[z7,z29,z1,z2,z5,z11]),(0,[z7,z8,z1,z2,z228,z4,z5]),(0,[z7,z455,z1,z2,z4,z5,z6])],[(0,[z7,z456,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z243,z6]),(1,[z7,z1,z2,z4,z242,z6]),(0,[z7,z1,z2,z53,z4,z5,z6]),(0,[z7,z84,z8,z1,z2,z4,z5])],[(0,[z7,z1,z2,z4,z457,z56,z6]),(0,[z458,z7,z1,z2,z4,z5,z6]),(0,[z45,z7,z1,z17,z2,z4,z6]),(0,[z28,z7,z8,z1,z2,z5,z6])]],
   [[(0,[z459,z7,z1,z2,z4,z5,z6]),(0,[z7,z274,z1,z2,z4,z5,z6])],[(0,[z7,z1,z460,z2,z4,z5,z6]),(0,[z7,z1,z461,z2,z4,z5,z6]),(0,[z7,z462,z1,z2,z4,z5,z6]),(0,[z7,z1,z463,z2,z4,z5,z6]),(0,[z7,z164,z1,z2,z4,z5,z6]),(0,[z74,z133,z7,z1,z4,z5,z6]),(0,[z28,z7,z1,z2,z4,z5,z6]),(0,[z464,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z228,z4,z5,z6])],[(0,[z7,z465,z1,z2,z4,z5,z6]),(0,[z133,z7,z1,z17,z2,z4,z6]),(0,[z7,z1,z119,z2,z4,z5,z466]),(0,[z7,z1,z2,z4,z56,z6,z18]),(1,[z7,z8,z1,z17,z2,z4]),(0,[z467,z7,z1,z2,z4,z5,z11])],[(0,[z7,z1,z2,z468,z4,z5,z6]),(0,[z7,z1,z2,z469,z4,z5,z6]),(0,[z77,z1,z2,z4,z78,z5,z6]),(0,[z7,z1,z60,z2,z4,z5,z11])],[(1,[z7,z1,z2,z4,z5,z15]),(1,[z7,z1,z2,z4,z470,z6]),(0,[z7,z471,z1,z2,z4,z5,z6])],[(0,[z472,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z473,z4,z5,z6]),(0,[z7,z1,z2,z33,z4,z56,z6]),(1,[z278,z7,z1,z2,z4,z5]),(1,[z7,z1,z2,z377,z4,z5]),(0,[z7,z1,z2,z4,z5,z6,z111]),(0,[z7,z474,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z475,z4,z5,z6]),(0,[z7,z1,z2,z4,z78,z5,z6]),(0,[z7,z476,z1,z2,z4,z5,z6]),(0,[z163,z7,z1,z2,z4,z56,z6]),(0,[z163,z7,z8,z1,z2,z4,z5]),(0,[z7,z1,z2,z477,z4,z5,z6]),(1,[z133,z7,z1,z4,z56,z6]),(0,[z26,z7,z1,z2,z4,z478,z6]),(0,[z7,z8,z474,z1,z2,z4,z5])],[(0,[z55,z112,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z479,z6]),(0,[z7,z1,z2,z4,z480,z5,z6]),(1,[z7,z1,z2,z4,z5,z330])]],
   [[(0,[z0,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z481,z2,z4,z5,z6])],[(0,[z230,z55,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z482,z5,z6]),(0,[z7,z136,z1,z17,z2,z4,z6]),(0,[z7,z1,z483,z2,z4,z5,z6])],[(1,[z77,z1,z2,z4,z78,z6]),(1,[z7,z132,z2,z4,z81,z6])],[(0,[z7,z35,z8,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z6,z466]),(0,[z7,z84,z1,z2,z4,z5,z11]),(0,[z7,z1,z2,z4,z5,z6,z484]),(0,[z45,z7,z185,z1,z2,z4,z6])],[(0,[z7,z35,z1,z2,z5,z113,z6]),(0,[z7,z185,z1,z2,z4,z56,z6]),(0,[z7,z1,z17,z2,z4,z5,z11])],[(0,[z7,z1,z1,z2,z4,z5,z6]),(0,[z7,z485,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z11,z486])],[(0,[z13,z7,z1,z14,z4,z5,z6]),(0,[z79,z13,z7,z1,z4,z5,z6]),(0,[z7,z8,z1,z2,z4,z174,z5]),(0,[z7,z1,z2,z4,z5,z487,z6]),(0,[z7,z1,z488,z2,z4,z5,z6]),(0,[z7,z1,z359,z87,z2,z5,z6]),(0,[z7,z1,z2,z4,z489,z5,z11])],[(0,[z7,z490,z1,z2,z4,z5,z6]),(0,[z7,z80,z1,z34,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z491]),(1,[z7,z1,z2,z4,z5,z379]),(0,[z7,z123,z132,z2,z4,z5,z6]),(0,[z7,z1,z292,z2,z4,z56,z6]),(0,[z7,z84,z29,z1,z2,z4,z6])]],
   [[(0,[z77,z7,z1,z2,z53,z4,z6]),(0,[z7,z1,z2,z492,z4,z5,z6]),(0,[z7,z1,z493,z2,z4,z5,z6]),(0,[z7,z62,z1,z2,z4,z5,z6])],[(0,[z7,z456,z1,z99,z2,z5,z6]),(0,[z165,z7,z1,z33,z4,z5,z6]),(0,[z165,z7,z8,z1,z2,z4,z5]),(0,[z494,z7,z1,z2,z4,z5,z6]),(0,[z91,z7,z1,z2,z4,z5,z326]),(0,[z495,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z496,z4,z5,z6]),(0,[z26,z7,z1,z27,z4,z5,z6]),(0,[z45,z7,z1,z2,z4,z168,z6])],[(0,[z7,z497,z1,z2,z4,z5,z6]),(0,[z7,z80,z1,z17,z2,z4,z6]),(0,[z7,z123,z1,z2,z4,z81,z6]),(0,[z7,z1,z2,z498,z4,z5,z6]),(0,[z7,z1,z2,z4,z499,z5,z6])],[(0,[z7,z500,z1,z2,z4,z5,z6]),(0,[z7,z1,z501,z2,z4,z5,z6]),(1,[z0,z1,z2,z3,z5,z6])],[(0,[z7,z1,z14,z2,z4,z5,z11]),(0,[z7,z1,z17,z2,z53,z4,z6])],[(0,[z7,z1,z502,z2,z4,z5,z6]),(0,[z503,z7,z1,z2,z4,z5,z6]),(0,[z504,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z168,z56,z6]),(0,[z7,z1,z505,z2,z4,z5,z11]),(0,[z7,z8,z1,z2,z506,z4,z5])],[(0,[z7,z1,z313,z99,z2,z4,z5]),(0,[z7,z507,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z508,z6]),(0,[z7,z1,z17,z2,z2,z4,z6]),(1,[z7,z1,z87,z4,z5,z18]),(0,[z7,z84,z1,z2,z4,z5,z6])],[(0,[z230,z7,z112,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z509,z6]),(0,[z7,z1,z2,z4,z457,z5,z6]),(0,[z510,z7,z1,z2,z4,z5,z6])]],
   [[(0,[z7,z35,z1,z2,z4,z5,z11]),(0,[z511,z7,z1,z2,z4,z5,z6]),(0,[z7,z132,z8,z1,z2,z4,z5]),(1,[z7,z1,z2,z4,z312,z6]),(0,[z26,z7,z1,z2,z4,z56,z6]),(0,[z74,z7,z1,z27,z4,z5,z6]),(0,[z26,z7,z8,z1,z2,z4,z5])],[(0,[z512,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z513,z6]),(1,[z7,z1,z2,z4,z314,z6]),(0,[z7,z1,z17,z2,z4,z6,z70]),(0,[z7,z1,z2,z9,z4,z56,z6]),(0,[z7,z1,z2,z4,z489,z5,z6])],[(0,[z354,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z514,z6]),(1,[z7,z136,z2,z36,z5,z6]),(0,[z515,z7,z1,z2,z4,z5,z6]),(0,[z187,z7,z1,z2,z4,z56,z6]),(0,[z7,z29,z1,z17,z2,z4,z6]),(0,[z7,z1,z27,z2,z4,z5,z11])],[(0,[z7,z516,z1,z2,z4,z5,z6]),(0,[z74,z7,z1,z292,z4,z5,z6]),(0,[z7,z1,z292,z4,z5,z56,z6]),(0,[z517,z7,z1,z2,z4,z5,z6]),(1,[z7,z1,z220,z2,z4,z5]),(0,[z7,z1,z518,z2,z4,z5,z6]),(0,[z519,z7,z8,z1,z2,z4,z5])],[(0,[z7,z1,z2,z4,z5,z520,z6]),(0,[z7,z1,z521,z2,z4,z5,z6]),(0,[z522,z7,z1,z2,z4,z5,z6]),(0,[z7,z523,z1,z2,z4,z5,z6]),(0,[z7,z524,z1,z2,z4,z5,z6]),(0,[z45,z7,z1,z58,z4,z5,z6])],[(0,[z7,z1,z2,z4,z174,z5,z11]),(0,[z7,z2,z157,z4,z5,z81,z6]),(1,[z7,z84,z29,z1,z2,z6]),(0,[z7,z1,z525,z2,z4,z5,z11]),(0,[z7,z1,z2,z4,z5,z11,z11]),(0,[z7,z8,z1,z2,z4,z316,z6])],[(0,[z55,z7,z112,z2,z4,z5,z6]),(0,[z165,z7,z1,z2,z4,z5,z11]),(0,[z163,z7,z1,z2,z4,z5,z6]),(0,[z86,z7,z1,z17,z2,z4,z6]),(0,[z7,z1,z119,z2,z4,z56,z6]),(0,[z7,z1,z2,z4,z5,z56,z11]),(0,[z7,z1,z2,z4,z5,z6,z328]),(0,[z7,z1,z17,z2,z4,z6,z111])],[(0,[z7,z1,z17,z2,z3,z4,z6]),(0,[z7,z1,z2,z4,z5,z6,z526]),(0,[z7,z1,z2,z527,z4,z5,z6]),(0,[z74,z7,z8,z1,z2,z4,z5]),(1,[z7,z1,z2,z102,z4,z5]),(0,[z7,z1,z2,z4,z528,z5,z6]),(0,[z7,z1,z2,z529,z4,z5,z6])]],
   [[(1,[z79,z7,z34,z4,z5,z6]),(0,[z7,z530,z1,z2,z4,z5,z6]),(1,[z7,z1,z2,z4,z5,z466]),(0,[z7,z1,z17,z2,z4,z5,z111]),(0,[z7,z1,z2,z4,z5,z531,z6])],[(0,[z7,z1,z2,z532,z4,z5,z6]),(0,[z7,z533,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z534,z4,z5,z6]),(0,[z535,z7,z1,z2,z4,z5,z6]),(0,[z7,z8,z1,z391,z2,z4,z5])],[(0,[z7,z536,z1,z2,z4,z5,z6]),(0,[z7,z537,z1,z2,z4,z5,z6]),(1,[z7,z1,z2,z65,z5,z11]),(1,[z7,z1,z334,z2,z4,z6]),(0,[z7,z1,z2,z4,z5,z12,z11])],[(0,[z83,z7,z8,z1,z2,z4,z5]),(0,[z7,z1,z2,z377,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z538,z6]),(0,[z539,z7,z1,z2,z4,z5,z6]),(1,[z7,z1,z59,z2,z4,z5]),(0,[z7,z1,z119,z2,z496,z4,z5])],[(1,[z7,z456,z1,z2,z5,z6]),(0,[z7,z1,z2,z540,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z486]),(0,[z254,z7,z1,z2,z4,z5,z6]),(0,[z541,z7,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z4,z542,z5,z6]),(0,[z335,z7,z1,z2,z4,z5,z6]),(0,[z7,z96,z1,z2,z4,z113,z6]),(0,[z7,z132,z1,z2,z4,z5,z11]),(0,[z543,z7,z1,z2,z4,z5,z6]),(1,[z254,z7,z1,z4,z5,z6]),(0,[z7,z544,z8,z1,z2,z4,z5])],[(0,[z545,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z546,z6]),(0,[z7,z1,z547,z2,z4,z5,z6]),(0,[z7,z1,z2,z548,z4,z5,z6]),(0,[z7,z1,z2,z4,z56,z81,z6]),(0,[z7,z164,z1,z17,z2,z4,z6]),(0,[z7,z1,z2,z4,z56,z6,z82]),(0,[z28,z7,z1,z17,z2,z4,z6]),(0,[z7,z8,z1,z2,z5,z6,z11])],[(0,[z7,z1,z214,z2,z4,z5,z6]),(0,[z7,z1,z292,z2,z4,z5,z6]),(0,[z7,z1,z87,z2,z4,z5,z186]),(1,[z7,z8,z1,z2,z4,z316])]],
   [[(0,[z86,z7,z164,z1,z2,z4,z5]),(0,[z549,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z550,z2,z4,z5,z6]),(0,[z7,z1,z551,z2,z4,z5,z6]),(0,[z7,z1,z552,z2,z4,z5,z6]),(0,[z54,z7,z1,z2,z4,z5,z11]),(0,[z7,z1,z525,z2,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z56,z6]),(0,[z7,z1,z53,z416,z4,z5,z6])],[(1,[z7,z1,z2,z173,z4,z6]),(0,[z7,z1,z2,z4,z5,z113,z6]),(0,[z7,z1,z60,z2,z65,z5,z6]),(0,[z7,z1,z46,z2,z4,z5,z6])],[(0,[z553,z7,z1,z2,z4,z5,z6]),(0,[z86,z7,z1,z2,z4,z5,z175]),(0,[z7,z1,z2,z4,z554,z5,z6]),(0,[z7,z1,z2,z555,z4,z5,z6]),(0,[z79,z7,z1,z2,z4,z56,z6]),(0,[z7,z1,z556,z2,z4,z5,z6]),(0,[z557,z7,z1,z2,z4,z5,z6])],[(0,[z7,z1,z332,z14,z2,z4,z6]),(0,[z7,z1,z2,z4,z5,z558,z6]),(0,[z7,z1,z2,z157,z4,z5,z11]),(0,[z7,z1,z2,z4,z5,z11,z70]),(0,[z74,z7,z1,z2,z4,z5,z11]),(0,[z559,z7,z1,z2,z4,z5,z6]),(0,[z28,z7,z1,z2,z43,z5,z6])],[(0,[z230,z7,z1,z2,z4,z56,z6]),(0,[z230,z7,z8,z1,z2,z4,z5]),(0,[z0,z7,z1,z17,z2,z4,z6]),(0,[z560,z7,z1,z2,z4,z5,z6]),(0,[z7,z561,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z562,z6]),(0,[z7,z1,z2,z4,z5,z563,z6]),(0,[z7,z1,z2,z4,z168,z5,z6])],[(0,[z564,z7,z1,z2,z4,z5,z6]),(0,[z565,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z81,z11])],[(0,[z7,z566,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z567]),(0,[z7,z1,z27,z87,z2,z4,z5])]],
   [[(0,[z7,z8,z1,z99,z2,z4,z5]),(0,[z83,z7,z1,z2,z4,z5,z11]),(0,[z7,z132,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z568]),(0,[z26,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z275,z4,z5,z6])],[(0,[z7,z1,z2,z569,z4,z5,z6]),(0,[z7,z1,z2,z4,z470,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z570]),(0,[z7,z1,z2,z9,z4,z5,z6]),(1,[z7,z1,z2,z4,z56,z11]),(0,[z7,z1,z17,z571,z2,z4,z6]),(0,[z7,z1,z572,z2,z4,z5,z6]),(1,[z7,z1,z46,z4,z5,z6])],[(0,[z7,z573,z1,z2,z4,z5,z6]),(0,[z163,z7,z1,z2,z4,z5,z140]),(0,[z187,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z574,z2,z4,z5,z6]),(0,[z7,z1,z575,z2,z4,z5,z6]),(0,[z7,z1,z2,z576,z4,z5,z6])],[(0,[z7,z1,z153,z2,z4,z314,z6]),(0,[z7,z1,z17,z2,z4,z65,z6]),(0,[z577,z7,z1,z2,z4,z5,z6]),(0,[z519,z7,z1,z2,z4,z5,z6])],[(0,[z578,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z579,z2,z4,z5,z6]),(0,[z580,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z11])],[(0,[z7,z1,z2,z2,z4,z5,z6]),(0,[z581,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z582,z6]),(0,[z7,z1,z583,z2,z4,z5,z6]),(0,[z7,z1,z2,z584,z4,z5,z6]),(0,[z585,z7,z1,z2,z4,z5,z6])],[(0,[z7,z1,z119,z2,z4,z5,z6]),(0,[z7,z586,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z4,z5,z11]),(1,[z7,z1,z2,z228,z4,z6])],[(0,[z7,z1,z2,z4,z5,z6,z587]),(0,[z7,z588,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z157,z4,z5,z6]),(0,[z7,z164,z2,z4,z5,z6,z70])]],
   [[(0,[z83,z7,z1,z2,z53,z4,z6]),(0,[z7,z1,z2,z589,z4,z5,z6]),(0,[z7,z1,z2,z53,z5,z6,z75]),(0,[z7,z590,z8,z1,z2,z4,z5])],[(1,[z207,z7,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z591,z6]),(0,[z7,z2,z36,z4,z5,z113,z6]),(0,[z7,z1,z60,z2,z4,z56,z6])],[(0,[z592,z7,z1,z2,z4,z5,z6]),(0,[z7,z593,z1,z2,z4,z56,z6]),(0,[z7,z594,z1,z2,z4,z5,z6])],[(0,[z55,z7,z99,z2,z4,z5,z6]),(0,[z595,z7,z1,z2,z4,z5,z6])],[(0,[z596,z7,z1,z2,z4,z5,z6]),(1,[z7,z8,z1,z2,z4,z5])],[(0,[z7,z1,z2,z4,z56,z140,z6]),(0,[z7,z1,z2,z4,z597,z5,z6]),(0,[z7,z544,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z4,z598,z5,z6]),(0,[z77,z7,z8,z1,z2,z4,z5]),(0,[z7,z1,z599,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z134,z5,z6]),(0,[z7,z600,z1,z2,z4,z56,z6]),(1,[z7,z1,z2,z4,z316,z6])],[(1,[z26,z7,z1,z27,z4,z5]),(0,[z7,z185,z1,z2,z275,z5,z6])]],
   [[(0,[z7,z8,z1,z17,z2,z4,z5]),(1,[z7,z1,z2,z4,z563,z6]),(0,[z7,z1,z2,z53,z4,z5,z320]),(0,[z431,z7,z1,z2,z4,z5,z6])],[(0,[z55,z7,z1,z2,z4,z5,z11]),(0,[z7,z1,z2,z4,z5,z5,z6]),(0,[z7,z8,z1,z2,z4,z78,z5]),(1,[z7,z1,z2,z4,z134,z6]),(1,[z7,z1,z2,z496,z4,z5]),(0,[z7,z84,z1,z2,z4,z56,z6])],[(0,[z7,z601,z1,z2,z4,z5,z6]),(0,[z7,z1,z602,z2,z4,z5,z6]),(0,[z7,z1,z17,z2,z4,z56,z6]),(1,[z7,z1,z2,z4,z168,z186])],[(0,[z7,z1,z2,z603,z4,z5,z6]),(0,[z604,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z605,z4,z5,z6]),(0,[z163,z7,z1,z17,z2,z4,z6]),(0,[z79,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z17,z2,z4,z113,z6]),(0,[z7,z1,z2,z4,z5,z6,z70]),(0,[z7,z1,z2,z606,z4,z56,z6])],[(0,[z7,z607,z1,z2,z4,z5,z6]),(0,[z7,z123,z2,z157,z4,z5,z6])],[(0,[z230,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z608,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z140,z11]),(0,[z7,z1,z2,z609,z4,z5,z6]),(0,[z7,z185,z1,z2,z232,z5,z6])],[(0,[z7,z610,z1,z2,z4,z5,z6]),(0,[z517,z7,z1,z2,z4,z56,z6]),(0,[z7,z1,z17,z2,z4,z562,z6]),(1,[z7,z1,z2,z53,z6,z75])],[(0,[z611,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z612,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z613,z6]),(0,[z7,z1,z2,z4,z5,z6,z614]),(0,[z7,z84,z132,z1,z2,z4,z6]),(0,[z7,z1,z2,z615,z4,z5,z6])]],
   [[(0,[z616,z7,z1,z2,z4,z5,z6]),(1,[z7,z1,z60,z65,z5,z6]),(0,[z7,z8,z1,z2,z43,z4,z5]),(0,[z7,z1,z617,z2,z4,z5,z6])],[(0,[z618,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z619,z4,z5,z6]),(0,[z187,z7,z164,z2,z4,z5,z6]),(0,[z7,z185,z1,z17,z2,z4,z6]),(0,[z26,z7,z1,z2,z4,z5,z18]),(1,[z7,z1,z2,z4,z5,z11])],[(0,[z620,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z14,z2,z4,z56,z6]),(0,[z7,z1,z2,z621,z4,z5,z6]),(0,[z622,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z623,z6]),(0,[z7,z1,z624,z2,z4,z5,z6])],[(0,[z625,z7,z1,z2,z4,z5,z6]),(0,[z77,z7,z1,z2,z4,z5,z11])],[(0,[z91,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z34,z4,z5,z11]),(1,[z7,z1,z416,z4,z5,z6])],[(0,[z7,z1,z17,z2,z4,z174,z6]),(0,[z7,z1,z2,z4,z626,z5,z6]),(0,[z7,z8,z80,z1,z2,z4,z5]),(0,[z7,z1,z17,z2,z4,z6,z11]),(0,[z7,z1,z2,z4,z5,z11,z627])],[(0,[z7,z1,z628,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z629,z6]),(0,[z7,z35,z1,z2,z4,z56,z6]),(0,[z630,z7,z1,z2,z4,z5,z6]),(0,[z7,z123,z1,z2,z157,z4,z6]),(0,[z7,z1,z17,z4,z5,z56,z6]),(0,[z7,z1,z2,z4,z195,z5,z6]),(0,[z45,z7,z1,z2,z4,z5,z186])],[(0,[z397,z7,z1,z99,z4,z5,z6]),(0,[z7,z8,z1,z2,z4,z5,z259]),(0,[z7,z631,z1,z2,z4,z5,z6]),(0,[z7,z8,z1,z2,z157,z4,z5]),(0,[z7,z1,z2,z4,z478,z5,z6]),(0,[z7,z1,z2,z4,z5,z632,z6]),(0,[z7,z1,z2,z4,z5,z11,z633])]],
   [[(0,[z13,z7,z1,z33,z4,z5,z6]),(0,[z13,z7,z8,z1,z2,z4,z5]),(1,[z7,z35,z2,z5,z113,z6]),(0,[z467,z7,z1,z2,z4,z5,z6]),(0,[z7,z634,z1,z2,z4,z5,z6]),(0,[z7,z1,z4,z65,z5,z56,z6]),(0,[z7,z1,z27,z2,z4,z56,z6]),(0,[z7,z1,z49,z2,z4,z5,z6]),(0,[z7,z590,z1,z2,z4,z5,z6])],[(0,[z7,z1,z287,z2,z4,z5,z6]),(0,[z7,z1,z60,z2,z4,z5,z6])],[(0,[z7,z635,z1,z2,z4,z5,z6]),(0,[z7,z1,z17,z2,z4,z81,z6]),(0,[z7,z1,z2,z4,z65,z5,z11]),(0,[z7,z593,z1,z2,z4,z5,z6]),(0,[z7,z8,z1,z2,z4,z168,z5]),(0,[z7,z1,z2,z636,z4,z5,z6])],[(1,[z7,z1,z2,z4,z394,z6]),(0,[z7,z1,z2,z4,z174,z56,z6]),(0,[z7,z637,z1,z2,z4,z5,z6]),(0,[z7,z8,z1,z2,z4,z5,z81]),(0,[z61,z7,z1,z2,z4,z5,z6]),(0,[z217,z7,z1,z2,z4,z5,z11]),(0,[z7,z1,z638,z2,z4,z5,z6])],[(0,[z165,z7,z1,z2,z4,z56,z6])],[(0,[z7,z639,z1,z2,z4,z5,z6]),(0,[z77,z7,z84,z1,z2,z4,z6]),(0,[z7,z1,z640,z2,z4,z5,z6]),(0,[z26,z7,z1,z17,z2,z4,z6])],[(0,[z165,z7,z1,z2,z4,z105,z6]),(0,[z77,z7,z1,z2,z4,z5,z6]),(1,[z83,z1,z2,z4,z259,z6]),(0,[z7,z1,z2,z4,z56,z259,z6]),(0,[z187,z7,z2,z9,z4,z5,z6]),(0,[z7,z600,z1,z2,z4,z5,z6]),(0,[z7,z641,z1,z2,z4,z5,z6])],[(0,[z642,z7,z1,z2,z4,z5,z6]),(0,[z7,z153,z2,z34,z4,z5,z6]),(0,[z187,z7,z1,z17,z2,z4,z6]),(0,[z7,z1,z2,z643,z4,z5,z6])]],
   [[(0,[z7,z1,z206,z2,z4,z5,z6]),(0,[z7,z1,z644,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z645,z6]),(0,[z7,z8,z1,z2,z4,z5,z113]),(0,[z7,z1,z2,z4,z646,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z18]),(0,[z7,z647,z1,z2,z4,z5,z6]),(0,[z648,z7,z1,z2,z4,z5,z6]),(0,[z7,z8,z1,z2,z228,z4,z6])],[(0,[z7,z7,z1,z2,z4,z5,z6]),(0,[z207,z7,z1,z99,z2,z4,z5]),(0,[z7,z649,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z650,z4,z5,z6])],[(0,[z7,z1,z2,z4,z651,z5,z6]),(0,[z652,z7,z1,z2,z4,z5,z6]),(0,[z7,z653,z1,z2,z4,z5,z6]),(0,[z7,z1,z654,z2,z4,z5,z6]),(0,[z7,z1,z17,z2,z4,z5,z6]),(0,[z24,z7,z1,z2,z4,z56,z6]),(0,[z7,z1,z2,z4,z25,z56,z6]),(0,[z7,z1,z2,z4,z655,z5,z6]),(0,[z7,z1,z583,z17,z2,z4,z6]),(0,[z7,z1,z2,z4,z656,z5,z6])],[(1,[z7,z98,z1,z2,z4,z6]),(0,[z657,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z658,z4,z5,z6]),(0,[z7,z132,z1,z2,z4,z56,z6]),(0,[z7,z1,z119,z17,z2,z4,z6]),(0,[z7,z1,z2,z606,z4,z5,z6])],[(0,[z7,z1,z313,z2,z4,z5,z6]),(0,[z7,z1,z2,z65,z5,z6,z11]),(0,[z7,z42,z1,z2,z4,z56,z6]),(0,[z7,z1,z27,z4,z5,z56,z6]),(0,[z7,z1,z87,z2,z4,z563,z6])],[(0,[z7,z1,z2,z4,z659,z5,z6]),(0,[z660,z7,z1,z2,z4,z5,z6]),(0,[z13,z7,z1,z2,z4,z5,z11]),(0,[z7,z1,z2,z4,z5,z6,z661]),(0,[z7,z1,z662,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z663,z5,z6]),(0,[z77,z7,z123,z1,z2,z4,z6]),(0,[z7,z1,z2,z664,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z665,z6]),(0,[z7,z1,z2,z4,z65,z5,z6]),(1,[z7,z1,z2,z4,z5,z111]),(0,[z7,z1,z2,z43,z5,z6,z11])],[(0,[z278,z7,z1,z2,z33,z4,z5]),(0,[z7,z1,z2,z4,z5,z259,z11]),(0,[z86,z26,z7,z1,z2,z4,z5]),(0,[z666,z7,z1,z2,z4,z5,z6]),(1,[z354,z7,z1,z2,z4,z5]),(0,[z7,z1,z119,z4,z65,z5,z6]),(0,[z133,z7,z1,z2,z4,z312,z6]),(0,[z7,z667,z1,z2,z4,z5,z6]),(0,[z7,z8,z8,z1,z2,z4,z5]),(0,[z7,z1,z155,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z168,z5,z186])],[(0,[z7,z1,z668,z2,z4,z5,z6]),(0,[z7,z1,z2,z43,z4,z5,z11])]],
   [[(0,[z7,z1,z2,z4,z105,z5,z6]),(0,[z7,z1,z2,z4,z5,z669,z6]),(0,[z7,z1,z2,z4,z5,z670,z6]),(0,[z133,z7,z1,z119,z2,z5,z6]),(0,[z7,z1,z2,z2,z4,z56,z6]),(1,[z7,z1,z27,z4,z56,z6]),(0,[z671,z7,z1,z2,z4,z5,z6]),(0,[z7,z8,z1,z2,z4,z4,z5]),(0,[z672,z7,z1,z2,z4,z5,z6])],[(0,[z673,z7,z1,z2,z4,z5,z6]),(0,[z83,z7,z1,z2,z4,z78,z6]),(0,[z7,z674,z1,z2,z4,z5,z6]),(0,[z675,z7,z1,z2,z4,z5,z6])],[(0,[z7,z1,z14,z2,z4,z5,z6]),(0,[z7,z8,z1,z2,z33,z4,z5]),(0,[z154,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z157,z4,z56,z6]),(0,[z7,z1,z2,z4,z5,z6,z676]),(0,[z74,z7,z1,z2,z4,z56,z6]),(0,[z7,z29,z1,z2,z5,z6,z11])],[(1,[z230,z99,z2,z4,z5,z6]),(0,[z7,z1,z2,z677,z4,z5,z6]),(0,[z7,z1,z678,z2,z4,z5,z6]),(0,[z679,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z153,z2,z4,z5,z11]),(0,[z7,z680,z1,z2,z4,z5,z6]),(1,[z7,z1,z292,z4,z56,z6]),(0,[z10,z7,z1,z2,z4,z56,z6]),(0,[z7,z681,z1,z2,z4,z5,z6]),(0,[z7,z1,z505,z2,z4,z5,z6]),(0,[z10,z7,z8,z1,z2,z4,z5])],[(1,[z7,z409,z1,z2,z5,z6]),(0,[z682,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z627]),(0,[z7,z1,z2,z4,z5,z683,z6]),(0,[z7,z1,z684,z2,z4,z5,z6])],[(0,[z79,z7,z1,z34,z4,z5,z6]),(0,[z685,z7,z1,z2,z4,z5,z6]),(1,[z7,z1,z2,z4,z308,z6]),(0,[z686,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z334,z2,z4,z5,z6]),(0,[z7,z1,z87,z2,z4,z5,z11]),(0,[z304,z7,z8,z1,z2,z4,z5])],[(0,[z7,z1,z2,z687,z4,z5,z6]),(1,[z91,z1,z2,z174,z5,z6]),(0,[z83,z7,z1,z2,z4,z56,z6]),(0,[z7,z35,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z688,z4,z5,z6]),(0,[z7,z92,z1,z2,z4,z56,z6]),(0,[z7,z1,z2,z4,z5,z6,z633]),(0,[z7,z1,z2,z4,z5,z11,z88])],[(0,[z7,z80,z1,z153,z4,z5,z6]),(0,[z7,z689,z1,z2,z4,z5,z6])]],
   [[(0,[z7,z1,z2,z4,z5,z6,z690]),(1,[z13,z1,z14,z4,z5,z6]),(0,[z7,z1,z2,z4,z691,z5,z6]),(1,[z7,z285,z1,z2,z4,z5]),(0,[z86,z7,z1,z2,z4,z5,z11]),(0,[z79,z7,z1,z17,z2,z4,z6]),(0,[z7,z1,z692,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z56,z6,z75]),(0,[z7,z1,z27,z2,z4,z5,z6]),(0,[z7,z693,z1,z2,z4,z5,z6]),(0,[z694,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z506,z4,z5,z6]),(0,[z7,z695,z1,z2,z4,z5,z6])],[(0,[z7,z696,z1,z2,z4,z5,z6]),(0,[z7,z1,z17,z2,z4,z140,z6]),(0,[z7,z1,z2,z697,z4,z5,z6])],[(0,[z698,z7,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z174,z5,z6]),(0,[z699,z7,z1,z2,z4,z5,z6]),(0,[z700,z7,z1,z2,z4,z5,z6])],[(0,[z7,z98,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z701]),(0,[z7,z1,z99,z2,z4,z5,z11]),(0,[z7,z1,z2,z4,z174,z5,z6]),(0,[z7,z132,z1,z2,z4,z81,z6]),(0,[z7,z8,z1,z2,z4,z5,z11])],[(0,[z165,z7,z1,z2,z4,z5,z6]),(0,[z702,z7,z1,z2,z4,z5,z6]),(1,[z7,z96,z1,z2,z4,z6])],[(0,[z7,z1,z2,z4,z5,z156,z6]),(0,[z79,z7,z1,z2,z4,z470,z6]),(0,[z7,z8,z1,z2,z36,z4,z5]),(1,[z7,z1,z2,z4,z478,z6]),(0,[z45,z7,z185,z1,z2,z4,z5])],[(0,[z7,z1,z206,z99,z4,z5,z6]),(0,[z7,z35,z1,z2,z4,z5,z202]),(1,[z7,z1,z17,z2,z4,z11]),(0,[z7,z1,z571,z2,z4,z5,z6]),(0,[z131,z7,z8,z1,z2,z4,z5]),(0,[z7,z703,z1,z2,z4,z5,z6])],[(0,[z704,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z705,z2,z4,z5,z6]),(1,[z7,z164,z2,z4,z5,z70]),(0,[z26,z7,z1,z2,z4,z103,z6]),(0,[z7,z706,z1,z2,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z7,z1,z2,z4,z5,z11]),(0,[z7,z1,z2,z351,z5,z11]),(0,[z7,z1,z707,z2,z4,z6]),(0,[z7,z1,z101,z2,z4,z6])],[(0,[z7,z1,z2,z708,z5,z6]),(0,[z7,z8,z1,z2,z4,z156]),(0,[z7,z80,z153,z4,z5,z6]),(0,[z79,z7,z34,z4,z470,z6]),(0,[z7,z709,z1,z2,z4,z6]),(0,[z7,z8,z1,z46,z4,z5])],[(0,[z230,z99,z2,z4,z56,z6]),(0,[z7,z8,z1,z2,z4,z314]),(0,[z7,z1,z710,z2,z5,z6]),(0,[z7,z136,z8,z2,z36,z5]),(0,[z1,z2,z4,z56,z711,z6]),(0,[z7,z1,z298,z4,z56,z6]),(0,[z7,z185,z1,z2,z4,z111]),(0,[z7,z1,z416,z4,z5,z320]),(0,[z7,z695,z8,z1,z2,z5])],[(0,[z7,z409,z1,z2,z56,z6]),(0,[z7,z1,z2,z4,z5,z712]),(0,[z7,z713,z1,z2,z4,z5]),(0,[z7,z1,z2,z198,z5,z11]),(0,[z7,z714,z1,z2,z4,z6]),(0,[z7,z1,z2,z496,z5,z11]),(0,[z7,z1,z715,z2,z4,z6]),(0,[z7,z1,z2,z333,z5,z11]),(0,[z254,z7,z1,z53,z5,z11]),(0,[z7,z1,z2,z4,z489,z186])],[(0,[z7,z1,z2,z4,z5,z716]),(0,[z7,z1,z2,z4,z5,z717]),(0,[z7,z1,z2,z718,z4,z6]),(0,[z7,z1,z719,z2,z4,z5])],[(0,[z7,z1,z2,z4,z5,z720]),(0,[z91,z1,z2,z174,z56,z6]),(0,[z74,z7,z1,z17,z4,z111]),(0,[z7,z1,z17,z2,z721,z4]),(0,[z26,z7,z1,z27,z4,z478]),(0,[z7,z1,z719,z2,z53,z5]),(0,[z722,z7,z1,z4,z5,z6])],[(0,[z7,z723,z1,z2,z4,z6]),(0,[z7,z1,z2,z4,z724,z6]),(0,[z7,z1,z2,z4,z725,z6]),(0,[z340,z7,z1,z4,z56,z6]),(0,[z7,z600,z1,z2,z5,z11]),(0,[z7,z185,z1,z2,z228,z4])],[(0,[z13,z1,z14,z4,z56,z6]),(0,[z7,z1,z2,z4,z5,z726]),(0,[z7,z1,z2,z4,z5,z727]),(0,[z7,z728,z34,z4,z5,z6]),(0,[z7,z1,z177,z2,z4,z5]),(0,[z7,z2,z729,z5,z113,z6]),(0,[z7,z1,z17,z2,z102,z4]),(0,[z256,z7,z1,z17,z4,z6]),(0,[z7,z1,z2,z697,z5,z11]),(0,[z7,z1,z58,z53,z4,z6]),(0,[z7,z1,z2,z730,z4,z6])]],
   [[(0,[z7,z1,z2,z731,z5,z6]),(0,[z7,z1,z2,z4,z5,z732]),(0,[z7,z1,z2,z4,z733,z5]),(0,[z7,z164,z17,z2,z4,z70]),(0,[z7,z62,z1,z2,z344,z6]),(0,[z7,z1,z2,z4,z168,z111]),(0,[z7,z1,z2,z232,z168,z5]),(1,[z7,z734,z1,z2,z4]),(0,[z7,z734,z1,z2,z4,z186])],[(0,[z7,z76,z1,z206,z4,z6]),(0,[z7,z735,z2,z4,z5,z6]),(0,[z91,z1,z17,z2,z174,z6]),(0,[z7,z1,z736,z4,z5,z6]),(0,[z131,z7,z8,z1,z4,z56]),(0,[z7,z8,z1,z737,z2,z4]),(0,[z7,z1,z17,z2,z4,z195]),(0,[z7,z1,z738,z2,z6,z75]),(0,[z1,z2,z4,z5,z739,z11])],[(0,[z397,z7,z98,z1,z4,z6]),(0,[z7,z740,z2,z4,z5,z6]),(1,[z7,z2,z741,z4,z5]),(0,[z7,z1,z525,z4,z56,z11]),(0,[z7,z1,z17,z742,z2,z4]),(0,[z7,z1,z334,z2,z4,z186]),(0,[z7,z1,z743,z4,z5,z6]),(0,[z28,z7,z744,z1,z2,z5])],[(0,[z7,z1,z2,z4,z5,z6]),(0,[z24,z1,z2,z4,z110,z6]),(0,[z7,z1,z205,z4,z56,z6]),(0,[z7,z745,z1,z2,z4,z5]),(0,[z7,z114,z1,z2,z5,z11]),(0,[z7,z84,z1,z738,z2,z6])],[(0,[z86,z1,z2,z4,z5,z140]),(0,[z7,z1,z2,z4,z5,z746]),(1,[z7,z2,z729,z5,z6])],[(0,[z7,z1,z2,z4,z747,z6]),(0,[z83,z1,z2,z4,z259,z6]),(0,[z7,z1,z2,z4,z5,z748]),(0,[z7,z171,z2,z4,z5,z70])],[(0,[z7,z1,z2,z4,z5,z749]),(0,[z7,z1,z2,z4,z750,z6])],[(0,[z751,z99,z2,z4,z5,z6]),(0,[z752,z7,z1,z2,z4,z5]),(0,[z7,z1,z719,z2,z5,z11])]],
   [[(0,[z207,z7,z409,z1,z2,z5]),(0,[z7,z1,z2,z4,z5,z753]),(0,[z1,z2,z4,z5,z754,z175]),(0,[z7,z1,z4,z65,z56,z11]),(0,[z26,z7,z1,z27,z4,z56]),(0,[z7,z1,z87,z4,z56,z186]),(0,[z7,z1,z17,z2,z275,z6]),(0,[z7,z1,z87,z506,z4,z5]),(0,[z755,z7,z1,z4,z5,z6])],[(0,[z7,z409,z76,z1,z2,z6]),(0,[z302,z7,z1,z4,z56,z6]),(0,[z756,z7,z1,z4,z5,z6])],[(0,[z7,z1,z2,z757,z5,z6]),(0,[z7,z1,z758,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z759]),(0,[z7,z1,z381,z4,z56,z6]),(0,[z7,z1,z2,z589,z5,z11]),(0,[z7,z1,z525,z4,z5,z486])],[(0,[z7,z1,z206,z4,z5,z6]),(0,[z77,z8,z1,z2,z4,z78]),(0,[z7,z1,z551,z4,z56,z6]),(0,[z7,z1,z498,z4,z56,z6]),(0,[z7,z1,z2,z43,z56,z11]),(0,[z28,z7,z8,z1,z17,z2]),(0,[z7,z1,z760,z2,z4,z6])],[(0,[z7,z1,z2,z761,z5,z6]),(0,[z7,z8,z1,z2,z4,z762])],[(0,[z7,z1,z2,z763,z4,z5]),(0,[z354,z7,z1,z2,z4,z5]),(0,[z7,z8,z1,z58,z4,z5])],[(0,[z7,z1,z2,z764,z4,z5]),(0,[z133,z7,z8,z1,z4,z56]),(0,[z7,z1,z30,z4,z56,z6]),(1,[z7,z8,z1,z730,z4])],[(0,[z7,z23,z8,z1,z2,z5]),(0,[z7,z1,z2,z636,z5,z11])]],
   [[(0,[z7,z1,z765,z2,z4,z5]),(0,[z7,z1,z2,z4,z766,z5]),(0,[z7,z1,z2,z4,z767,z6]),(0,[z7,z1,z768,z65,z5,z6]),(0,[z7,z1,z2,z496,z4,z769]),(0,[z7,z1,z119,z2,z770,z5]),(0,[z7,z1,z771,z87,z4,z6]),(0,[z26,z7,z1,z30,z4,z5]),(0,[z7,z8,z1,z2,z228,z4]),(0,[z7,z201,z1,z2,z5,z11])],[(0,[z7,z772,z456,z1,z2,z5]),(0,[z7,z1,z2,z773,z4,z6]),(0,[z7,z164,z1,z2,z198,z5]),(0,[z543,z7,z1,z4,z56,z6]),(0,[z7,z1,z572,z4,z56,z6]),(0,[z7,z1,z46,z4,z5,z186])],[(0,[z230,z99,z2,z4,z5,z6]),(0,[z7,z1,z2,z774,z5,z6]),(0,[z79,z7,z377,z34,z4,z5]),(0,[z7,z35,z2,z5,z202,z113]),(0,[z7,z1,z49,z4,z56,z6]),(0,[z517,z7,z42,z1,z2,z4])],[(0,[z7,z409,z1,z2,z5,z6]),(0,[z775,z7,z1,z2,z4,z5]),(0,[z165,z1,z33,z4,z5,z11]),(0,[z163,z1,z361,z2,z4,z5]),(0,[z7,z1,z776,z2,z4,z6]),(0,[z187,z7,z17,z2,z9,z4]),(0,[z154,z1,z2,z4,z25,z6]),(0,[z7,z8,z1,z2,z4,z103]),(0,[z7,z1,z2,z275,z5,z11])],[(0,[z7,z1,z2,z4,z777,z6]),(0,[z7,z1,z481,z4,z56,z6]),(0,[z1,z2,z778,z174,z5,z6]),(0,[z7,z241,z1,z2,z4,z6]),(0,[z7,z1,z2,z4,z56,z72]),(0,[z7,z1,z65,z5,z56,z11]),(0,[z7,z1,z779,z4,z5,z6])],[(0,[z7,z1,z2,z780,z4,z6]),(0,[z91,z1,z2,z174,z5,z6]),(0,[z781,z7,z1,z2,z4,z5]),(0,[z1,z2,z3,z778,z5,z6]),(0,[z7,z62,z1,z416,z4,z6]),(0,[z45,z7,z1,z2,z275,z6])],[(0,[z13,z1,z556,z4,z5,z6]),(0,[z7,z1,z782,z2,z4,z6]),(0,[z7,z1,z2,z621,z5,z11]),(0,[z7,z1,z518,z4,z56,z6]),(0,[z7,z1,z17,z416,z4,z6]),(0,[z26,z7,z1,z17,z27,z4]),(0,[z7,z8,z1,z17,z2,z11]),(0,[z26,z7,z1,z27,z4,z103]),(0,[z7,z1,z2,z53,z11,z186]),(0,[z7,z8,z1,z2,z4,z783])],[(0,[z13,z1,z14,z4,z5,z6]),(0,[z7,z1,z2,z399,z5,z11]),(0,[z7,z1,z2,z784,z4,z6]),(0,[z7,z1,z17,z2,z4,z785])]],
   [[(0,[z7,z1,z786,z2,z4,z5]),(0,[z7,z76,z1,z2,z4,z11]),(0,[z7,z1,z2,z4,z5,z787]),(0,[z7,z1,z2,z405,z5,z11]),(0,[z7,z1,z17,z692,z4,z6]),(0,[z7,z1,z788,z4,z5,z6]),(0,[z45,z7,z185,z1,z46,z4])],[(0,[z45,z7,z1,z220,z2,z4]),(0,[z7,z1,z2,z232,z5,z11])],[(0,[z7,z1,z2,z4,z789,z6]),(0,[z7,z1,z17,z4,z56,z111]),(0,[z7,z1,z2,z416,z5,z11]),(0,[z7,z8,z744,z1,z2,z5])],[(0,[z7,z1,z790,z4,z5,z6]),(0,[z7,z96,z1,z2,z4,z6]),(0,[z7,z132,z2,z4,z791,z6]),(0,[z133,z7,z1,z768,z5,z6]),(0,[z45,z7,z185,z1,z2,z275])],[(0,[z7,z76,z1,z313,z2,z4]),(0,[z792,z7,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z478,z6]),(0,[z431,z7,z1,z2,z53,z11])],[(0,[z7,z1,z2,z4,z5,z793]),(0,[z7,z1,z2,z4,z5,z270]),(0,[z7,z794,z1,z2,z4,z6]),(0,[z0,z465,z1,z2,z5,z6]),(0,[z77,z19,z1,z2,z4,z6]),(0,[z7,z1,z101,z59,z2,z4]),(0,[z7,z1,z95,z2,z5,z11]),(0,[z7,z1,z17,z2,z4,z11]),(0,[z7,z1,z2,z4,z795,z6])],[(0,[z7,z84,z1,z2,z480,z6]),(0,[z7,z8,z1,z2,z773,z4])],[(0,[z7,z8,z1,z2,z4,z105]),(0,[z7,z544,z1,z2,z5,z11]),(0,[z7,z1,z2,z198,z5,z18]),(1,[z7,z744,z1,z2,z5]),(0,[z7,z1,z2,z4,z796,z6])]],
   [[(0,[z7,z797,z2,z4,z5,z6]),(0,[z7,z164,z1,z87,z4,z56]),(1,[z7,z1,z768,z5,z6])],[(0,[z7,z1,z2,z798,z5,z6]),(0,[z7,z1,z2,z4,z799,z6]),(0,[z7,z1,z101,z2,z4,z72]),(0,[z7,z1,z2,z4,z800,z5]),(0,[z7,z8,z1,z801,z2,z4])],[(0,[z7,z35,z17,z2,z113,z6]),(0,[z7,z8,z1,z4,z65,z56]),(0,[z7,z211,z391,z2,z4,z5])],[(0,[z7,z409,z1,z313,z2,z5]),(0,[z7,z8,z1,z2,z4,z470]),(0,[z7,z1,z493,z4,z56,z6]),(0,[z7,z1,z27,z4,z103,z6]),(0,[z45,z7,z1,z416,z4,z6])],[(0,[z7,z1,z2,z4,z156,z11]),(0,[z7,z80,z153,z4,z56,z6]),(0,[z7,z84,z600,z1,z2,z6]),(0,[z7,z1,z17,z802,z2,z4]),(0,[z722,z7,z8,z1,z4,z5])],[(0,[z7,z1,z2,z4,z5,z803]),(0,[z7,z1,z2,z4,z5,z804]),(0,[z7,z1,z214,z2,z4,z11]),(0,[z7,z1,z102,z4,z5,z56]),(0,[z7,z1,z17,z226,z4,z6]),(0,[z7,z274,z29,z1,z2,z11])],[(0,[z7,z456,z1,z313,z2,z5]),(0,[z7,z805,z1,z2,z4,z5]),(0,[z7,z2,z36,z729,z5,z6]),(0,[z7,z1,z17,z60,z65,z6]),(0,[z7,z1,z2,z273,z5,z11])],[(0,[z7,z1,z2,z4,z5,z806]),(0,[z7,z1,z67,z4,z56,z6]),(0,[z28,z7,z1,z220,z2,z5]),(0,[z7,z29,z1,z2,z5,z330])]],
   [[(0,[z397,z7,z1,z4,z807,z6]),(0,[z7,z1,z808,z4,z5,z6]),(0,[z809,z1,z2,z4,z5,z6]),(0,[z7,z1,z810,z17,z2,z102]),(0,[z7,z1,z810,z2,z5,z6]),(0,[z7,z1,z2,z4,z811,z11])],[(0,[z7,z1,z2,z812,z5,z6]),(0,[z7,z1,z2,z4,z813,z5]),(0,[z165,z1,z17,z33,z4,z6]),(0,[z7,z132,z662,z2,z4,z6]),(0,[z7,z132,z8,z2,z4,z81]),(0,[z7,z1,z2,z252,z56,z11]),(0,[z74,z7,z1,z334,z4,z6])],[(0,[z7,z1,z814,z4,z5,z6]),(0,[z1,z2,z815,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z816]),(0,[z7,z1,z817,z2,z4,z6]),(0,[z133,z7,z1,z119,z56,z6]),(0,[z7,z1,z505,z4,z56,z6]),(0,[z7,z1,z17,z2,z4,z748]),(0,[z7,z1,z334,z2,z198,z6])],[(0,[z7,z1,z818,z2,z4,z6]),(0,[z83,z1,z2,z4,z819,z6]),(0,[z79,z7,z17,z34,z4,z6]),(0,[z7,z1,z2,z53,z5,z330]),(0,[z45,z7,z1,z2,z53,z11]),(0,[z28,z7,z8,z1,z2,z5])],[(0,[z230,z313,z99,z2,z4,z5]),(0,[z7,z1,z2,z4,z820,z6]),(0,[z77,z566,z1,z2,z4,z6]),(0,[z7,z1,z129,z2,z5,z11]),(0,[z7,z2,z4,z729,z5,z6]),(0,[z7,z1,z2,z4,z5,z72])],[(0,[z7,z1,z821,z4,z5,z6]),(0,[z7,z1,z822,z87,z4,z5])],[(0,[z7,z80,z17,z153,z4,z6]),(0,[z7,z1,z359,z2,z563,z6]),(0,[z7,z1,z2,z4,z195,z316])],[(0,[z7,z1,z313,z2,z4,z5]),(0,[z91,z1,z2,z174,z5,z270]),(0,[z0,z1,z2,z3,z5,z15]),(0,[z86,z1,z2,z4,z56,z140]),(0,[z79,z354,z7,z34,z4,z5]),(0,[z7,z1,z17,z2,z4,z759])]],
   [[(0,[z7,z1,z2,z4,z56,z326]),(0,[z54,z1,z2,z4,z5,z175]),(0,[z7,z1,z87,z4,z56,z328]),(0,[z7,z274,z29,z1,z2,z6])],[(0,[z7,z1,z2,z823,z5,z6]),(0,[z0,z1,z2,z3,z5,z11]),(0,[z7,z285,z1,z2,z4,z56]),(0,[z7,z1,z824,z2,z4,z6]),(0,[z7,z1,z2,z198,z56,z6])],[(0,[z517,z7,z1,z27,z4,z56]),(0,[z7,z185,z1,z2,z198,z5])],[(0,[z7,z409,z1,z17,z2,z6]),(0,[z7,z1,z2,z4,z5,z825]),(0,[z7,z1,z2,z4,z826,z6]),(0,[z7,z2,z4,z791,z5,z6]),(0,[z7,z8,z1,z2,z4,z827])],[(0,[z7,z35,z2,z5,z113,z379]),(0,[z133,z7,z1,z4,z242,z6]),(0,[z7,z1,z17,z2,z43,z11])],[(0,[z1,z751,z2,z4,z5,z6]),(0,[z79,z7,z34,z4,z238,z6]),(0,[z7,z1,z2,z4,z828,z6]),(0,[z74,z7,z1,z198,z5,z6]),(0,[z7,z1,z416,z4,z6,z75])],[(0,[z61,z1,z2,z4,z78,z6]),(0,[z79,z7,z8,z34,z4,z5]),(0,[z7,z80,z214,z153,z4,z6]),(0,[z7,z1,z2,z4,z56,z202]),(0,[z7,z1,z2,z4,z312,z11]),(0,[z7,z1,z17,z46,z4,z6])],[(0,[z230,z99,z17,z2,z4,z6]),(0,[z278,z7,z1,z17,z2,z4]),(0,[z7,z1,z2,z4,z829,z5]),(0,[z7,z1,z768,z4,z5,z6]),(0,[z74,z7,z1,z17,z4,z6]),(0,[z7,z1,z359,z2,z5,z11]),(0,[z304,z7,z590,z2,z4,z5])]],
   [[(0,[z7,z1,z2,z4,z5,z830]),(0,[z7,z831,z1,z206,z4,z6]),(0,[z7,z832,z1,z2,z4,z6]),(0,[z7,z136,z2,z36,z5,z11]),(0,[z7,z1,z2,z480,z5,z11])],[(0,[z7,z1,z2,z4,z833,z6]),(0,[z7,z834,z1,z2,z4,z5]),(0,[z0,z285,z1,z2,z3,z5]),(0,[z7,z8,z1,z2,z4,z238])],[(0,[z7,z76,z456,z1,z2,z6]),(0,[z835,z7,z1,z4,z5,z6]),(0,[z7,z8,z1,z2,z4,z394]),(0,[z7,z1,z2,z836,z5,z6]),(1,[z1,z815,z4,z5,z6]),(0,[z13,z8,z1,z14,z4,z5]),(0,[z7,z1,z550,z4,z56,z6]),(0,[z7,z1,z27,z822,z4,z5]),(0,[z7,z1,z58,z4,z5,z11])],[(0,[z7,z1,z2,z264,z5,z11]),(0,[z7,z1,z837,z4,z5,z6]),(0,[z7,z838,z1,z2,z4,z5]),(0,[z7,z1,z839,z2,z4,z6]),(0,[z7,z1,z2,z4,z840,z6]),(0,[z7,z1,z2,z4,z800,z56]),(0,[z7,z841,z1,z2,z4,z5])],[(0,[z7,z842,z1,z2,z5,z6]),(0,[z7,z84,z29,z1,z2,z330])],[(0,[z7,z772,z1,z2,z4,z5]),(0,[z7,z1,z843,z2,z4,z6]),(0,[z517,z7,z185,z1,z2,z4]),(0,[z7,z8,z1,z2,z4,z478])],[(0,[z7,z35,z96,z2,z113,z6]),(0,[z7,z164,z2,z162,z4,z5]),(0,[z7,z1,z525,z4,z5,z18]),(0,[z7,z1,z2,z650,z5,z11])],[(0,[z7,z1,z2,z4,z844,z6]),(0,[z845,z7,z1,z2,z4,z5]),(0,[z7,z1,z430,z2,z5,z11]),(0,[z7,z171,z2,z4,z5,z88]),(0,[z7,z8,z1,z760,z2,z4])]],
   [[(0,[z7,z1,z2,z4,z5,z846]),(0,[z163,z1,z2,z4,z5,z754]),(0,[z7,z1,z612,z4,z56,z6]),(0,[z7,z1,z847,z2,z4,z5]),(0,[z7,z1,z715,z2,z496,z4]),(1,[z7,z1,z17,z2,z848])],[(0,[z7,z1,z849,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z850]),(0,[z851,z7,z1,z2,z4,z5]),(0,[z1,z2,z4,z78,z819,z6]),(0,[z7,z1,z525,z65,z5,z6]),(0,[z7,z185,z1,z87,z4,z56]),(0,[z7,z1,z2,z252,z5,z11])],[(0,[z133,z7,z1,z119,z5,z6]),(0,[z7,z1,z359,z2,z5,z6]),(0,[z7,z1,z2,z4,z103,z6]),(0,[z7,z1,z17,z2,z4,z793]),(0,[z7,z1,z17,z2,z4,z848]),(0,[z7,z8,z1,z802,z2,z4]),(0,[z7,z1,z27,z155,z4,z5]),(0,[z7,z1,z2,z53,z320,z75]),(0,[z45,z7,z185,z1,z2,z4])],[(0,[z7,z1,z852,z2,z4,z6]),(0,[z13,z1,z14,z4,z156,z6]),(0,[z7,z1,z152,z4,z56,z6]),(0,[z7,z853,z1,z2,z4,z6]),(0,[z854,z7,z1,z2,z4,z5]),(0,[z187,z7,z2,z104,z4,z5]),(0,[z7,z1,z2,z4,z5,z855]),(0,[z7,z856,z1,z2,z56,z6]),(0,[z7,z1,z2,z4,z195,z5])],[(0,[z7,z857,z1,z2,z5,z6]),(0,[z7,z132,z2,z4,z623,z6]),(0,[z249,z7,z1,z2,z102,z4]),(0,[z7,z1,z2,z347,z5,z11])],[(0,[z207,z7,z1,z2,z4,z56]),(0,[z7,z1,z2,z4,z858,z6]),(0,[z26,z7,z1,z498,z4,z5]),(1,[z7,z1,z65,z56,z11]),(0,[z7,z1,z2,z4,z769,z6]),(0,[z7,z1,z58,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z320])],[(0,[z230,z98,z99,z2,z4,z6]),(0,[z7,z1,z859,z2,z4,z6]),(0,[z7,z1,z87,z4,z56,z11])],[(0,[z397,z7,z1,z4,z5,z11]),(0,[z7,z1,z2,z32,z4,z5]),(0,[z7,z860,z1,z2,z4,z5]),(0,[z1,z2,z4,z819,z259,z6]),(0,[z163,z474,z1,z2,z4,z5]),(0,[z190,z1,z2,z4,z5,z140]),(0,[z7,z1,z861,z2,z4,z5]),(0,[z7,z1,z862,z2,z4,z5]),(0,[z7,z8,z1,z2,z4,z242]),(0,[z7,z1,z4,z56,z345,z6]),(1,[z7,z1,z802,z2,z4]),(0,[z335,z474,z1,z2,z4,z5])]],
   [[(0,[z7,z1,z2,z4,z5,z326]),(0,[z7,z1,z2,z4,z56,z270]),(0,[z7,z863,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z864,z6]),(0,[z7,z1,z2,z4,z5,z865]),(0,[z7,z1,z2,z65,z5,z72]),(0,[z7,z8,z1,z2,z4,z56]),(0,[z7,z8,z1,z27,z4,z56]),(0,[z7,z1,z87,z4,z5,z328]),(0,[z7,z1,z810,z17,z2,z6]),(0,[z866,z1,z2,z4,z5,z11])],[(0,[z7,z1,z867,z4,z5,z6]),(0,[z165,z1,z33,z4,z56,z6]),(0,[z7,z1,z868,z4,z5,z6]),(0,[z79,z7,z728,z4,z5,z6]),(0,[z7,z1,z2,z198,z5,z6]),(0,[z7,z1,z17,z4,z56,z11]),(0,[z7,z1,z178,z4,z56,z6]),(0,[z7,z1,z2,z275,z56,z6]),(0,[z722,z7,z8,z1,z228,z4])],[(0,[z7,z1,z2,z4,z869,z6]),(0,[z870,z7,z1,z2,z4,z5]),(0,[z7,z8,z1,z2,z450,z5])],[(0,[z165,z1,z33,z4,z105,z6]),(0,[z7,z1,z2,z871,z4,z6]),(0,[z7,z1,z17,z2,z872,z4]),(0,[z7,z1,z49,z58,z4,z6])],[(1,[z7,z1,z738,z2,z6])],[(0,[z7,z873,z1,z2,z4,z6]),(0,[z7,z2,z728,z4,z5,z6]),(0,[z7,z1,z2,z4,z874,z6]),(0,[z7,z1,z2,z4,z5,z875]),(0,[z187,z7,z1,z2,z198,z5]),(0,[z7,z1,z17,z59,z2,z4]),(0,[z7,z1,z2,z496,z4,z56]),(0,[z7,z1,z220,z17,z2,z4])],[(0,[z7,z1,z815,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z876]),(0,[z7,z1,z2,z4,z877,z6]),(0,[z7,z1,z2,z4,z5,z202]),(0,[z7,z1,z102,z4,z56,z6]),(0,[z7,z2,z878,z4,z5,z11]),(0,[z7,z8,z1,z2,z5,z321])],[(0,[z230,z409,z99,z2,z5,z6]),(0,[z7,z1,z2,z4,z5,z879]),(0,[z7,z8,z1,z2,z318,z5]),(0,[z1,z2,z4,z5,z739,z6]),(0,[z7,z1,z2,z4,z880,z6]),(0,[z7,z1,z2,z232,z56,z6]),(0,[z45,z7,z1,z2,z102,z4]),(0,[z7,z44,z1,z2,z5,z11])]],
   [[(0,[z7,z1,z332,z2,z4,z11]),(0,[z0,z8,z1,z2,z3,z5]),(0,[z7,z1,z881,z4,z5,z6]),(0,[z7,z296,z1,z2,z5,z11]),(0,[z1,z2,z4,z5,z711,z6]),(0,[z7,z1,z196,z4,z56,z6]),(0,[z187,z7,z2,z9,z4,z5]),(0,[z7,z1,z525,z4,z56,z6]),(0,[z7,z1,z2,z4,z882,z6])],[(0,[z7,z1,z17,z2,z4,z72]),(0,[z7,z1,z17,z102,z4,z56]),(0,[z7,z29,z1,z2,z56,z11]),(0,[z45,z7,z1,z2,z4,z195]),(0,[z7,z1,z883,z2,z4,z11])],[(0,[z230,z456,z99,z2,z5,z6]),(0,[z7,z1,z233,z2,z5,z11]),(0,[z7,z1,z2,z884,z4,z6]),(0,[z7,z885,z1,z2,z4,z6]),(0,[z7,z1,z2,z886,z4,z6]),(0,[z26,z7,z1,z2,z232,z5])],[(0,[z7,z1,z206,z17,z4,z6]),(0,[z7,z1,z2,z4,z5,z887]),(0,[z1,z2,z4,z5,z888,z6]),(0,[z7,z35,z2,z308,z113,z6]),(0,[z7,z600,z1,z65,z56,z6]),(0,[z26,z7,z1,z2,z4,z316])],[(0,[z7,z889,z1,z2,z4,z6]),(0,[z163,z7,z1,z2,z198,z5]),(0,[z7,z1,z2,z4,z890,z6]),(0,[z7,z1,z17,z4,z56,z6]),(0,[z7,z1,z2,z4,z56,z891]),(0,[z7,z1,z822,z4,z5,z18])],[(0,[z7,z1,z2,z892,z4,z6]),(0,[z7,z1,z2,z53,z56,z11]),(0,[z7,z1,z802,z2,z4,z6]),(0,[z115,z7,z1,z2,z53,z6]),(0,[z7,z1,z2,z4,z5,z893]),(0,[z7,z1,z2,z4,z195,z186])],[(0,[z845,z7,z456,z1,z2,z5]),(0,[z7,z1,z4,z65,z56,z6])],[(0,[z165,z278,z1,z33,z4,z5]),(0,[z1,z14,z815,z4,z5,z6]),(0,[z7,z1,z894,z2,z4,z5]),(0,[z163,z1,z2,z4,z56,z175]),(0,[z7,z1,z2,z895,z5,z6]),(0,[z7,z1,z2,z4,z896,z6]),(0,[z7,z8,z1,z359,z2,z5]),(0,[z7,z8,z1,z2,z5,z345]),(0,[z7,z1,z2,z53,z531,z6]),(0,[z7,z84,z8,z29,z1,z2])]],
   [[(0,[z7,z409,z98,z1,z2,z6]),(0,[z7,z1,z2,z897,z5,z6])],[(0,[z83,z1,z2,z529,z4,z6]),(0,[z7,z1,z2,z4,z5,z898]),(0,[z7,z1,z810,z2,z102,z5]),(0,[z7,z1,z2,z4,z899,z11]),(0,[z7,z1,z2,z228,z4,z186])],[(0,[z7,z1,z2,z4,z5,z900]),(0,[z7,z1,z2,z4,z901,z6]),(0,[z91,z1,z2,z174,z5,z326]),(0,[z7,z1,z2,z902,z5,z6]),(0,[z7,z1,z903,z2,z4,z6])],[(0,[z7,z1,z2,z904,z5,z6]),(0,[z7,z856,z1,z2,z5,z6]),(0,[z851,z7,z1,z2,z4,z56]),(0,[z7,z744,z1,z2,z4,z5])],[(0,[z7,z1,z2,z905,z4,z6]),(0,[z7,z1,z2,z4,z906,z6]),(0,[z7,z1,z177,z2,z4,z56]),(0,[z7,z1,z2,z4,z5,z907]),(0,[z7,z1,z362,z4,z56,z6]),(0,[z187,z7,z1,z87,z4,z56]),(0,[z7,z1,z2,z4,z316,z11])],[(0,[z7,z1,z2,z4,z908,z6]),(0,[z7,z1,z2,z4,z5,z909]),(0,[z7,z8,z1,z2,z4,z134]),(0,[z7,z1,z119,z768,z5,z6]),(0,[z7,z1,z4,z239,z56,z6]),(0,[z7,z1,z17,z2,z848,z6]),(0,[z26,z7,z1,z822,z4,z5]),(0,[z7,z84,z201,z1,z2,z6])],[(0,[z7,z910,z1,z2,z4,z6]),(0,[z26,z7,z1,z423,z4,z5]),(0,[z7,z1,z2,z4,z238,z11]),(0,[z7,z80,z728,z4,z5,z6]),(0,[z7,z1,z911,z2,z4,z6]),(0,[z7,z1,z912,z2,z4,z5]),(0,[z7,z1,z60,z65,z242,z6]),(0,[z7,z1,z4,z56,z402,z6]),(0,[z7,z1,z17,z913,z4,z6])],[(0,[z7,z1,z2,z914,z4,z5]),(0,[z77,z7,z1,z2,z53,z11]),(0,[z915,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z242,z11]),(0,[z131,z7,z1,z506,z4,z5])]],
   [[(0,[z7,z1,z2,z4,z916,z6]),(0,[z7,z8,z1,z2,z664,z5])],[(0,[z7,z917,z1,z2,z5,z6]),(0,[z165,z1,z33,z4,z5,z6]),(0,[z918,z7,z1,z2,z4,z5]),(0,[z7,z1,z2,z275,z5,z6])],[(0,[z7,z98,z1,z206,z4,z6]),(0,[z7,z1,z2,z919,z4,z6]),(0,[z920,z7,z1,z2,z4,z5]),(0,[z7,z1,z359,z17,z2,z6]),(0,[z7,z1,z220,z2,z53,z75]),(0,[z7,z84,z29,z1,z2,z195])],[(0,[z7,z921,z1,z2,z5,z6]),(0,[z163,z7,z1,z87,z4,z56]),(0,[z7,z1,z119,z2,z56,z11]),(0,[z922,z7,z1,z17,z2,z4]),(0,[z7,z1,z2,z344,z4,z111])],[(0,[z165,z357,z1,z4,z5,z6]),(0,[z7,z923,z2,z4,z5,z6]),(0,[z7,z1,z924,z2,z4,z6]),(0,[z7,z1,z2,z4,z5,z925]),(0,[z7,z1,z2,z53,z562,z6]),(0,[z467,z7,z2,z104,z4,z5]),(0,[z7,z8,z1,z2,z4,z916])],[(0,[z7,z926,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z470,z11]),(0,[z7,z927,z1,z2,z4,z5]),(0,[z7,z1,z334,z2,z102,z4]),(0,[z431,z7,z274,z1,z2,z4])],[(0,[z230,z397,z99,z4,z5,z6]),(0,[z7,z76,z1,z2,z4,z6]),(0,[z7,z1,z2,z4,z5,z928]),(0,[z0,z1,z2,z778,z5,z6]),(0,[z7,z1,z2,z4,z929,z6]),(0,[z7,z35,z2,z56,z113,z6]),(0,[z7,z744,z1,z2,z5,z11])],[(0,[z0,z1,z2,z3,z56,z6]),(0,[z133,z7,z1,z4,z56,z11]),(0,[z7,z1,z220,z2,z275,z5]),(0,[z7,z1,z2,z232,z5,z6]),(0,[z7,z84,z1,z58,z4,z6])]],
   [[(0,[z930,z7,z1,z4,z5,z6]),(0,[z7,z1,z2,z4,z56,z293]),(0,[z7,z593,z600,z1,z2,z6]),(0,[z7,z1,z17,z2,z4,z855]),(0,[z7,z1,z416,z5,z6,z11])],[(0,[z7,z1,z2,z4,z931,z6]),(0,[z7,z1,z2,z4,z238,z6]),(0,[z932,z7,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z933]),(0,[z7,z1,z252,z65,z5,z6]),(0,[z7,z934,z1,z2,z4,z5]),(0,[z7,z1,z364,z4,z56,z6]),(0,[z7,z29,z1,z2,z5,z11]),(0,[z7,z8,z1,z228,z730,z4])],[(0,[z230,z8,z99,z2,z4,z5]),(0,[z7,z1,z2,z778,z5,z6]),(0,[z7,z1,z2,z4,z5,z935]),(0,[z354,z7,z1,z2,z4,z56]),(0,[z187,z7,z2,z9,z4,z56]),(0,[z7,z1,z416,z4,z5,z11])],[(0,[z7,z1,z17,z2,z4,z6]),(0,[z7,z1,z2,z4,z936,z6]),(0,[z77,z1,z2,z4,z78,z11]),(0,[z7,z132,z2,z4,z81,z11]),(0,[z7,z1,z937,z2,z4,z5]),(0,[z7,z1,z53,z416,z6,z75]),(0,[z7,z1,z2,z4,z489,z633])],[(0,[z7,z98,z8,z1,z2,z4]),(0,[z7,z1,z2,z4,z938,z6]),(0,[z7,z1,z2,z4,z5,z939]),(0,[z7,z1,z2,z4,z5,z940]),(0,[z86,z1,z17,z2,z4,z140]),(0,[z7,z1,z2,z4,z941,z6]),(0,[z7,z1,z2,z4,z5,z891])],[(0,[z942,z7,z1,z2,z4,z5]),(0,[z7,z1,z17,z2,z4,z326]),(0,[z7,z1,z2,z4,z5,z943]),(0,[z7,z1,z944,z2,z4,z6]),(0,[z7,z1,z2,z4,z945,z5]),(0,[z7,z1,z17,z2,z496,z4]),(0,[z7,z1,z359,z2,z56,z6]),(0,[z7,z1,z17,z189,z4,z6]),(0,[z7,z544,z1,z2,z198,z5]),(0,[z7,z1,z416,z4,z6,z186]),(0,[z7,z1,z2,z53,z5,z11]),(0,[z7,z1,z2,z4,z946,z11])],[(0,[z7,z1,z2,z4,z947,z6]),(0,[z7,z456,z1,z206,z5,z6]),(0,[z7,z1,z2,z4,z5,z948]),(0,[z447,z7,z8,z1,z2,z5]),(0,[z7,z1,z2,z597,z5,z11]),(0,[z7,z136,z2,z36,z56,z6]),(0,[z7,z2,z4,z791,z81,z6]),(0,[z7,z1,z87,z4,z563,z18]),(0,[z28,z7,z8,z1,z2,z228])],[(0,[z7,z1,z2,z598,z5,z11]),(0,[z91,z1,z2,z173,z174,z6]),(0,[z163,z1,z2,z4,z5,z175]),(0,[z7,z1,z2,z4,z949,z6])]],
   [[(0,[z7,z1,z2,z126,z5,z11]),(0,[z7,z1,z2,z4,z950,z6]),(0,[z7,z1,z2,z4,z470,z6]),(0,[z7,z277,z2,z4,z81,z6]),(0,[z7,z1,z2,z741,z4,z5]),(0,[z7,z1,z2,z341,z5,z11]),(0,[z7,z1,z58,z4,z56,z6]),(0,[z7,z1,z2,z4,z56,z320])],[(0,[z83,z1,z571,z2,z4,z6]),(0,[z7,z1,z2,z377,z4,z5]),(0,[z7,z1,z951,z2,z4,z6]),(0,[z7,z1,z2,z130,z5,z11]),(0,[z7,z1,z87,z2,z232,z5])],[(0,[z7,z1,z2,z952,z5,z6]),(0,[z79,z7,z237,z4,z5,z6]),(0,[z7,z1,z2,z4,z156,z6]),(0,[z7,z1,z2,z729,z5,z6]),(0,[z7,z1,z89,z4,z56,z6]),(0,[z7,z744,z1,z2,z43,z5]),(0,[z7,z8,z1,z2,z4,z953])],[(0,[z7,z1,z2,z4,z5,z954]),(0,[z83,z8,z1,z2,z4,z259]),(0,[z7,z1,z214,z2,z4,z6]),(0,[z955,z1,z2,z4,z5,z6]),(0,[z7,z1,z17,z2,z4,z202]),(0,[z7,z1,z2,z956,z5,z6]),(0,[z7,z1,z2,z4,z5,z330])],[(0,[z7,z1,z2,z957,z5,z6]),(0,[z7,z1,z2,z958,z5,z6]),(0,[z7,z959,z1,z2,z4,z5]),(0,[z7,z123,z547,z2,z4,z6]),(1,[z7,z728,z4,z5,z6]),(0,[z960,z7,z1,z2,z4,z5]),(1,[z7,z1,z102,z4,z56]),(0,[z45,z7,z274,z1,z2,z4])],[(0,[z7,z1,z2,z4,z5,z961]),(0,[z7,z1,z2,z962,z4,z5]),(0,[z7,z1,z742,z2,z4,z5]),(0,[z7,z1,z220,z416,z4,z5])],[(0,[z7,z1,z963,z2,z4,z6]),(0,[z7,z964,z1,z2,z4,z6]),(0,[z7,z132,z2,z4,z81,z6]),(0,[z28,z7,z1,z65,z56,z6]),(0,[z7,z1,z2,z4,z811,z6])],[(0,[z7,z2,z965,z4,z5,z6]),(0,[z7,z1,z2,z4,z966,z6]),(0,[z7,z1,z2,z4,z56,z967]),(0,[z74,z7,z1,z102,z4,z5])]],
   [[(0,[z7,z968,z1,z2,z4,z5]),(1,[z1,z2,z4,z5,z754]),(0,[z7,z1,z359,z87,z56,z6])],[(0,[z397,z7,z8,z1,z4,z5]),(0,[z7,z98,z1,z2,z4,z11]),(0,[z7,z1,z2,z4,z5,z969]),(0,[z86,z1,z2,z4,z5,z754]),(0,[z7,z1,z2,z970,z4,z5]),(0,[z7,z1,z2,z971,z56,z6]),(0,[z254,z7,z1,z4,z56,z6])],[(0,[z7,z1,z972,z2,z4,z5]),(0,[z7,z1,z973,z4,z5,z6]),(0,[z7,z1,z2,z4,z974,z6]),(0,[z7,z1,z2,z4,z314,z11]),(0,[z7,z734,z1,z2,z4,z168])],[(0,[z397,z7,z1,z4,z820,z6]),(0,[z7,z653,z1,z2,z5,z11]),(0,[z7,z1,z2,z4,z5,z379]),(0,[z7,z1,z119,z2,z5,z11])],[(0,[z7,z1,z2,z975,z4,z5]),(0,[z7,z1,z2,z4,z976,z6]),(0,[z7,z1,z977,z2,z4,z5]),(0,[z7,z1,z978,z2,z5,z6]),(0,[z7,z1,z2,z53,z263,z6]),(0,[z7,z1,z58,z4,z168,z6])],[(0,[z397,z7,z1,z4,z56,z6]),(0,[z979,z7,z1,z4,z5,z6]),(0,[z7,z1,z2,z4,z980,z6]),(0,[z7,z96,z8,z1,z2,z4])],[(0,[z397,z207,z7,z1,z4,z5]),(0,[z7,z1,z2,z981,z4,z6]),(0,[z254,z7,z1,z4,z134,z6]),(0,[z7,z1,z2,z982,z4,z5]),(0,[z7,z1,z2,z4,z5,z983]),(0,[z7,z1,z822,z4,z5,z6]),(0,[z7,z84,z29,z1,z2,z11])],[(0,[z0,z1,z2,z3,z5,z6]),(0,[z7,z1,z984,z4,z5,z6]),(0,[z7,z1,z985,z4,z5,z6])]],
   [[(0,[z7,z1,z986,z2,z4,z6]),(1,[z1,z2,z4,z819,z6]),(0,[z7,z1,z2,z987,z4,z5]),(0,[z7,z1,z2,z4,z5,z293]),(0,[z7,z1,z4,z333,z56,z6]),(0,[z7,z1,z4,z198,z56,z6])],[(0,[z7,z751,z2,z4,z5,z6]),(0,[z7,z988,z1,z2,z5,z6]),(0,[z91,z8,z1,z2,z174,z5]),(0,[z79,z7,z34,z4,z5,z11]),(1,[z7,z1,z913,z4,z6]),(0,[z7,z1,z292,z4,z56,z11]),(0,[z7,z1,z989,z4,z5,z11]),(0,[z45,z7,z1,z2,z232,z5])],[(0,[z7,z1,z135,z4,z56,z6]),(0,[z7,z1,z990,z4,z5,z6]),(0,[z7,z1,z2,z4,z991,z6]),(0,[z7,z516,z1,z2,z5,z11]),(0,[z7,z164,z391,z2,z4,z5]),(0,[z133,z7,z1,z119,z17,z6]),(0,[z992,z1,z2,z4,z56,z6]),(0,[z7,z1,z2,z4,z56,z993]),(0,[z7,z1,z87,z4,z5,z18])],[(0,[z207,z7,z1,z206,z4,z5]),(0,[z7,z1,z2,z4,z994,z6]),(0,[z7,z1,z2,z4,z308,z11]),(0,[z7,z136,z177,z2,z36,z5]),(0,[z7,z1,z2,z53,z4,z111]),(0,[z7,z1,z334,z2,z4,z11]),(0,[z254,z7,z1,z53,z6,z75]),(0,[z7,z8,z1,z2,z53,z75])],[(0,[z7,z995,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z312,z6]),(0,[z7,z1,z341,z4,z56,z6]),(0,[z7,z996,z1,z2,z56,z6]),(0,[z7,z1,z2,z4,z827,z6]),(0,[z7,z1,z198,z5,z56,z6]),(0,[z7,z1,z997,z4,z5,z11])],[(0,[z7,z456,z1,z2,z5,z11]),(0,[z7,z1,z17,z2,z4,z270]),(0,[z7,z1,z640,z4,z56,z6]),(0,[z7,z1,z2,z4,z314,z6]),(0,[z7,z35,z2,z729,z5,z6]),(0,[z7,z1,z2,z998,z56,z6])],[(0,[z7,z8,z1,z206,z4,z5]),(0,[z7,z153,z728,z4,z5,z6]),(0,[z7,z136,z2,z36,z5,z6]),(0,[z7,z1,z999,z2,z4,z6]),(0,[z254,z7,z1,z4,z5,z11]),(0,[z7,z1,z2,z53,z11,z633]),(0,[z7,z8,z1,z2,z730,z4]),(0,[z7,z8,z1,z730,z4,z6])],[(0,[z7,z1000,z1,z206,z4,z6]),(0,[z7,z1,z2,z4,z1001,z6]),(0,[z91,z462,z1,z2,z5,z6]),(0,[z7,z1,z2,z4,z1002,z6]),(0,[z7,z1,z2,z4,z1003,z6]),(0,[z7,z164,z2,z741,z4,z5]),(0,[z7,z1,z913,z2,z4,z6]),(0,[z7,z8,z1,z2,z198,z5]),(0,[z7,z1,z2,z4,z168,z316]),(0,[z7,z1,z730,z4,z5,z6])]],
   [[(0,[z7,z1,z2,z4,z5,z1004]),(0,[z7,z1,z17,z2,z377,z4]),(0,[z7,z1,z2,z4,z5,z1005]),(0,[z7,z1,z2,z53,z487,z6]),(0,[z7,z1,z1006,z4,z5,z6]),(0,[z28,z7,z8,z1,z2,z56]),(0,[z7,z8,z1,z2,z275,z5])],[(0,[z1007,z7,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z1008,z6]),(0,[z1009,z7,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z1010]),(0,[z7,z29,z1,z17,z2,z11]),(0,[z7,z84,z29,z1,z2,z6])],[(0,[z7,z1,z17,z323,z4,z6])],[(0,[z7,z1,z2,z4,z1011,z6]),(0,[z7,z1,z2,z173,z4,z11]),(0,[z7,z1,z2,z213,z5,z11]),(0,[z7,z8,z1,z2,z4,z308]),(0,[z1012,z7,z1,z2,z4,z5]),(0,[z7,z1,z2,z655,z5,z11]),(0,[z7,z1,z2,z656,z5,z11]),(0,[z7,z8,z1,z2,z4,z1013]),(1,[z7,z1,z730,z4,z6])],[(0,[z7,z1,z313,z2,z4,z56]),(0,[z7,z1,z2,z4,z5,z754]),(0,[z79,z7,z34,z4,z5,z6]),(0,[z7,z734,z1,z2,z4,z6])],[(0,[z0,z1,z17,z2,z3,z6]),(0,[z86,z7,z1,z2,z198,z5]),(0,[z7,z1,z59,z60,z65,z5]),(0,[z7,z1,z17,z58,z4,z6])],[(0,[z7,z1,z1014,z4,z5,z6]),(0,[z133,z7,z1,z65,z56,z6]),(0,[z7,z1,z334,z2,z4,z6]),(0,[z7,z1,z2,z4,z1015,z6])],[(0,[z7,z1016,z1,z2,z4,z6]),(0,[z7,z456,z8,z1,z2,z5]),(0,[z7,z35,z501,z2,z5,z6]),(0,[z7,z1,z2,z4,z5,z1017]),(0,[z86,z634,z1,z2,z4,z5]),(0,[z7,z1,z59,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z967]),(0,[z7,z1,z17,z87,z4,z18])]],
   [[(0,[z7,z1,z17,z4,z167,z6]),(0,[z7,z1018,z1,z2,z4,z6]),(0,[z7,z1,z1019,z2,z4,z5]),(0,[z7,z1,z17,z2,z4,z1020]),(0,[z7,z1,z2,z4,z478,z186]),(0,[z7,z1,z2,z4,z1021,z5]),(0,[z7,z1,z1022,z4,z5,z11])],[(0,[z7,z1,z2,z4,z5,z1023]),(0,[z397,z7,z456,z1,z5,z6]),(0,[z7,z1,z2,z4,z5,z1024]),(0,[z254,z7,z1,z4,z5,z6]),(0,[z7,z8,z1,z17,z4,z56]),(0,[z7,z1,z2,z971,z5,z6]),(0,[z7,z185,z1,z334,z2,z4]),(0,[z7,z1,z2,z4,z1025,z11])],[(0,[z7,z8,z1,z332,z2,z4]),(0,[z7,z1,z2,z4,z1026,z6]),(0,[z7,z29,z1,z2,z344,z6]),(0,[z7,z1,z1027,z4,z5,z11]),(0,[z7,z1,z46,z4,z5,z11]),(0,[z7,z8,z1,z2,z232,z5])],[(0,[z7,z1,z2,z1028,z4,z5]),(0,[z1,z2,z4,z5,z754,z6]),(0,[z7,z1,z2,z4,z242,z72]),(0,[z7,z1,z1029,z2,z4,z6]),(0,[z7,z1,z390,z4,z56,z6]),(0,[z7,z8,z1,z2,z4,z316]),(0,[z7,z1,z2,z228,z6,z11])],[(0,[z7,z1,z2,z4,z819,z6]),(0,[z163,z1,z17,z2,z4,z175]),(0,[z7,z2,z9,z741,z4,z5]),(0,[z7,z1,z252,z65,z56,z6]),(0,[z7,z1,z87,z4,z56,z6])],[(0,[z397,z7,z1,z4,z5,z6]),(0,[z7,z1030,z1,z2,z4,z6]),(0,[z91,z1,z2,z778,z5,z6]),(0,[z7,z1,z1031,z2,z4,z6]),(0,[z7,z1032,z1,z2,z4,z6]),(0,[z7,z1,z2,z228,z5,z11])],[(0,[z7,z1,z2,z4,z1033,z6]),(0,[z7,z1,z2,z173,z4,z6]),(0,[z7,z1,z1034,z2,z4,z6]),(0,[z866,z1,z2,z4,z5,z6]),(0,[z7,z62,z1,z4,z56,z6]),(0,[z7,z8,z1,z87,z4,z56]),(0,[z7,z8,z1,z416,z4,z5])],[(0,[z7,z1035,z1,z2,z4,z6]),(0,[z7,z1,z1036,z2,z4,z6]),(0,[z1037,z7,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z1038]),(0,[z7,z2,z741,z4,z5,z70]),(0,[z7,z1,z87,z198,z56,z6]),(0,[z7,z1,z359,z334,z2,z6]),(0,[z7,z1,z2,z228,z4,z11])]],
   [[(0,[z7,z1,z1039,z2,z4,z5]),(0,[z7,z1,z2,z4,z1040,z6]),(0,[z7,z1041,z1,z2,z4,z6]),(0,[z7,z1,z2,z1042,z4,z6]),(0,[z7,z1,z2,z1043,z5,z6]),(0,[z7,z1,z1044,z4,z5,z6]),(0,[z7,z934,z1,z2,z4,z134])],[(0,[z7,z1,z2,z4,z1045,z6]),(1,[z1,z2,z778,z5,z6]),(0,[z7,z1,z2,z1046,z4,z6]),(0,[z7,z1,z2,z1047,z4,z5]),(0,[z7,z1,z220,z2,z4,z186]),(0,[z7,z185,z1,z58,z4,z6])],[(0,[z7,z8,z1,z2,z173,z4]),(0,[z7,z285,z1,z17,z2,z4]),(0,[z77,z7,z1,z416,z4,z6]),(0,[z992,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z993]),(0,[z7,z8,z1,z2,z5,z183]),(0,[z7,z1,z119,z65,z5,z11]),(0,[z7,z1,z2,z4,z457,z186])],[(0,[z7,z1,z1048,z2,z4,z6]),(0,[z7,z98,z456,z1,z2,z6]),(0,[z7,z1,z2,z4,z56,z15]),(0,[z7,z544,z1,z4,z56,z6]),(0,[z7,z1,z119,z17,z2,z11])],[(0,[z7,z2,z878,z4,z5,z6]),(0,[z86,z7,z1,z87,z4,z56]),(0,[z1049,z7,z1,z2,z4,z5]),(0,[z7,z996,z1,z2,z5,z6]),(0,[z7,z1,z2,z4,z1050,z6]),(0,[z7,z1,z2,z4,z848,z5]),(0,[z7,z1,z334,z46,z4,z6])],[(0,[z7,z831,z1,z2,z4,z6]),(0,[z7,z1,z2,z998,z5,z6]),(0,[z7,z1,z2,z1051,z4,z5]),(0,[z7,z1,z2,z4,z1052,z5]),(0,[z7,z132,z66,z2,z4,z6]),(0,[z7,z1,z2,z1053,z5,z6]),(0,[z7,z1,z17,z203,z4,z6]),(0,[z133,z7,z8,z1,z119,z5]),(0,[z7,z1,z46,z4,z5,z6]),(0,[z7,z1,z2,z102,z4,z186]),(0,[z7,z8,z1,z483,z2,z5]),(0,[z7,z1,z2,z53,z6,z633]),(0,[z7,z8,z1,z2,z316,z11])],[(0,[z7,z1,z332,z2,z4,z6]),(0,[z7,z1,z2,z4,z5,z1054]),(0,[z7,z1,z2,z4,z1055,z6]),(0,[z133,z7,z1,z119,z496,z5]),(0,[z7,z8,z1,z292,z4,z56]),(0,[z7,z1,z2,z4,z56,z330]),(0,[z7,z1,z17,z2,z4,z969]),(0,[z7,z375,z1,z87,z4,z5]),(0,[z7,z8,z1,z2,z892,z4])],[(0,[z7,z1,z451,z4,z56,z6]),(0,[z7,z1,z2,z554,z5,z11]),(0,[z7,z1,z2,z4,z1056,z6]),(0,[z7,z1057,z1,z2,z4,z6]),(0,[z7,z1,z2,z4,z5,z1058]),(0,[z7,z1,z2,z4,z478,z111]),(0,[z7,z1,z883,z2,z4,z6])]],
   [[(0,[z7,z1059,z1,z2,z4,z6]),(0,[z7,z1,z2,z1060,z4,z5]),(0,[z7,z1,z1061,z2,z5,z6]),(0,[z7,z1062,z1,z2,z4,z5]),(0,[z7,z1,z416,z4,z56,z6]),(0,[z7,z1,z2,z1063,z56,z6]),(0,[z7,z1,z2,z4,z195,z56])],[(0,[z7,z1,z1064,z4,z5,z6]),(0,[z230,z751,z2,z4,z5,z6]),(0,[z83,z7,z1,z416,z4,z6]),(0,[z7,z1,z2,z4,z563,z11])],[(0,[z7,z1,z87,z534,z4,z5]),(0,[z7,z1,z2,z4,z5,z1065]),(0,[z7,z1,z419,z4,z56,z6]),(0,[z7,z1,z2,z4,z134,z11]),(1,[z7,z1,z822,z4,z5])],[(0,[z7,z1,z2,z1066,z5,z6]),(0,[z7,z1,z17,z2,z4,z983]),(0,[z7,z8,z1,z334,z2,z4])],[(0,[z7,z1,z2,z4,z5,z1067]),(0,[z7,z1,z2,z32,z4,z56]),(0,[z26,z7,z1,z505,z4,z5]),(0,[z7,z185,z1,z46,z4,z5])],[(0,[z7,z1,z17,z2,z4,z293]),(0,[z7,z1,z4,z56,z562,z6])],[(0,[z7,z1068,z1,z2,z4,z6]),(0,[z7,z1,z2,z1069,z5,z6]),(0,[z7,z1,z2,z4,z1070,z6]),(0,[z7,z1,z2,z4,z56,z379]),(0,[z7,z8,z1,z60,z65,z5]),(1,[z7,z1,z416,z5,z11]),(0,[z190,z158,z1,z2,z4,z5]),(0,[z7,z185,z734,z1,z2,z4])],[(0,[z7,z1,z2,z1071,z4,z6]),(0,[z7,z1,z2,z4,z1072,z6]),(0,[z7,z1,z2,z4,z899,z6]),(0,[z7,z1,z2,z1073,z4,z6]),(0,[z7,z1,z2,z1074,z4,z5]),(0,[z7,z29,z1,z416,z4,z6]),(0,[z7,z471,z1,z2,z5,z11])]],
   [[(0,[z7,z1,z2,z1075,z4,z6]),(0,[z7,z1,z2,z4,z1076,z6]),(0,[z7,z1,z2,z1077,z4,z6]),(0,[z131,z7,z1,z4,z56,z6]),(0,[z7,z1,z87,z4,z103,z6]),(0,[z7,z8,z1,z2,z4,z890])],[(0,[z7,z1078,z1,z2,z4,z6]),(0,[z83,z7,z1,z2,z53,z11]),(0,[z7,z1,z434,z4,z56,z6]),(0,[z7,z1,z60,z65,z5,z11]),(0,[z7,z1,z359,z87,z5,z18])],[(0,[z7,z1,z2,z4,z1079,z6]),(0,[z7,z1,z119,z89,z5,z6]),(0,[z7,z42,z1,z87,z4,z56]),(0,[z7,z1,z2,z4,z316,z6])],[(0,[z7,z1,z2,z4,z5,z1080]),(0,[z7,z1,z4,z273,z56,z6]),(0,[z7,z1,z17,z2,z4,z1052]),(0,[z26,z7,z1,z27,z4,z5]),(0,[z7,z709,z1,z2,z4,z11]),(0,[z120,z7,z1,z505,z4,z5])],[(0,[z7,z1081,z2,z4,z5,z6]),(0,[z7,z1,z644,z4,z56,z6]),(0,[z7,z1,z2,z4,z5,z1082]),(0,[z7,z136,z17,z2,z36,z6]),(0,[z7,z1,z2,z1083,z5,z6]),(0,[z7,z1,z49,z2,z4,z111])],[(0,[z7,z1,z2,z4,z5,z1084]),(0,[z7,z1,z2,z4,z242,z6]),(0,[z7,z1,z87,z4,z56,z18]),(0,[z7,z1,z17,z2,z4,z320]),(0,[z7,z1,z1085,z2,z4,z5]),(0,[z7,z1,z2,z506,z5,z11]),(0,[z7,z8,z1,z2,z4,z1086])],[(0,[z1087,z7,z1,z2,z4,z5]),(0,[z7,z409,z1,z206,z5,z6]),(0,[z7,z1,z2,z4,z1088,z6]),(0,[z207,z7,z1,z17,z2,z4]),(0,[z7,z1,z1089,z2,z4,z6]),(0,[z595,z7,z1,z4,z56,z6]),(0,[z7,z1,z2,z4,z168,z186])],[(0,[z7,z1,z2,z4,z5,z785]),(0,[z7,z1,z119,z2,z5,z72]),(0,[z7,z29,z1,z2,z53,z11])]],
   [[(0,[z7,z2,z1090,z4,z5,z6]),(0,[z7,z1,z2,z4,z1091,z6]),(0,[z7,z1,z93,z4,z56,z6]),(0,[z7,z1,z48,z2,z562,z6]),(0,[z217,z1,z2,z4,z5,z12]),(0,[z7,z1,z1092,z4,z5,z11])],[(0,[z7,z1,z1093,z4,z5,z6]),(0,[z7,z35,z2,z5,z113,z11]),(0,[z7,z1,z2,z4,z1094,z6]),(0,[z7,z1,z2,z454,z5,z11]),(0,[z7,z1,z17,z2,z65,z11]),(0,[z7,z8,z1,z17,z2,z4]),(0,[z7,z1,z2,z4,z56,z111]),(0,[z317,z1,z571,z2,z4,z6])],[(0,[z7,z164,z608,z2,z4,z5])],[(0,[z397,z7,z76,z1,z4,z6]),(0,[z7,z1,z2,z4,z5,z15]),(0,[z1095,z1,z2,z4,z5,z6]),(0,[z7,z1,z101,z60,z65,z6]),(0,[z7,z1,z2,z4,z1020,z5]),(0,[z7,z1,z2,z4,z5,z1096]),(0,[z7,z1,z913,z4,z56,z6])],[(0,[z7,z1,z2,z4,z394,z11]),(0,[z278,z7,z1,z2,z4,z5]),(0,[z86,z1,z2,z4,z5,z12]),(0,[z1097,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z1098,z6]),(0,[z7,z8,z1,z101,z2,z4]),(0,[z254,z7,z1,z220,z4,z5]),(0,[z7,z1,z2,z189,z5,z11]),(0,[z7,z744,z1,z2,z5,z6])],[(0,[z7,z1,z2,z4,z1099,z6]),(0,[z7,z1,z1100,z4,z5,z6]),(0,[z7,z1,z2,z4,z1101,z6]),(0,[z7,z123,z1,z416,z4,z6]),(0,[z7,z223,z1,z2,z5,z11]),(0,[z133,z7,z1,z4,z56,z6]),(0,[z7,z1,z17,z4,z143,z6]),(0,[z7,z1,z87,z2,z4,z316])],[(0,[z7,z1,z2,z1102,z4,z5]),(0,[z133,z7,z1,z305,z5,z6])],[(0,[z165,z1,z32,z33,z4,z5]),(0,[z83,z1,z2,z4,z259,z11]),(0,[z7,z1,z2,z4,z1103,z6]),(0,[z7,z1,z678,z4,z56,z6]),(0,[z79,z7,z34,z4,z56,z6]),(0,[z7,z1,z2,z4,z56,z466]),(0,[z7,z1,z802,z2,z4,z5])]],
   [[(0,[z1,z815,z33,z4,z5,z6]),(0,[z7,z1,z416,z4,z5,z6]),(0,[z7,z1,z2,z4,z134,z1104]),(0,[z7,z1,z2,z4,z1105,z6]),(0,[z7,z1,z2,z1063,z5,z6]),(0,[z7,z1,z2,z4,z5,z1106]),(0,[z254,z7,z8,z1,z4,z5]),(0,[z7,z8,z1,z2,z228,z11])],[(0,[z7,z1,z1107,z4,z5,z6]),(0,[z7,z1108,z1,z2,z4,z6]),(0,[z7,z241,z8,z1,z2,z4]),(0,[z7,z1,z469,z4,z56,z6]),(0,[z77,z1,z2,z4,z78,z6]),(0,[z7,z1,z2,z65,z56,z11]),(0,[z7,z1,z48,z2,z5,z11]),(0,[z7,z1,z2,z4,z56,z1109]),(0,[z74,z7,z8,z1,z17,z4]),(0,[z7,z1,z1110,z4,z5,z6])],[(0,[z7,z1,z2,z4,z1111,z6]),(0,[z7,z1,z2,z1112,z4,z6]),(0,[z7,z1,z2,z4,z5,z1113]),(0,[z7,z1,z2,z4,z5,z1114]),(0,[z13,z1,z17,z14,z4,z6]),(0,[z7,z1,z2,z4,z1115,z6]),(0,[z7,z1,z2,z1116,z5,z6]),(0,[z7,z1,z334,z4,z56,z6]),(0,[z7,z29,z1,z738,z2,z6])],[(0,[z7,z456,z1,z2,z56,z6]),(0,[z7,z1,z2,z4,z5,z1117]),(0,[z7,z1,z2,z1118,z4,z5]),(0,[z7,z1,z2,z4,z5,z1119]),(0,[z7,z1,z2,z1120,z4,z5]),(0,[z7,z1,z1092,z4,z5,z6]),(0,[z410,z7,z1,z17,z4,z6]),(0,[z7,z1,z2,z4,z946,z6])],[(0,[z207,z7,z456,z1,z2,z5]),(0,[z13,z1,z815,z4,z5,z6]),(0,[z7,z35,z2,z5,z113,z6]),(0,[z187,z7,z575,z2,z4,z5])],[(0,[z7,z1,z206,z4,z5,z11]),(0,[z7,z123,z1,z2,z53,z11]),(0,[z74,z7,z1,z65,z5,z11]),(1,[z7,z1,z198,z56,z6]),(0,[z7,z1,z2,z198,z5,z186]),(1,[z7,z1,z2,z228,z11])],[(0,[z7,z1121,z2,z4,z5,z6]),(0,[z7,z1,z1122,z2,z4,z5]),(0,[z7,z80,z153,z4,z314,z6])],[(0,[z7,z1,z2,z4,z394,z6]),(0,[z83,z355,z1,z2,z4,z6]),(0,[z7,z1,z17,z2,z848,z5])]],
   [[(0,[z7,z409,z1,z2,z1123,z5]),(0,[z7,z98,z1,z313,z2,z4]),(0,[z7,z136,z2,z36,z5,z293]),(0,[z7,z8,z1,z2,z71,z5]),(0,[z7,z1,z2,z102,z848,z5])],[(0,[z7,z1,z2,z4,z1124,z6]),(0,[z7,z1,z2,z4,z1125,z5]),(0,[z7,z8,z1,z214,z2,z4]),(0,[z7,z1,z27,z4,z56,z11]),(0,[z7,z1,z17,z2,z914,z4])],[(0,[z7,z1,z2,z406,z5,z11]),(0,[z7,z1,z771,z2,z4,z6]),(0,[z7,z1,z2,z4,z457,z328]),(0,[z7,z1,z155,z2,z4,z316])],[(0,[z230,z207,z99,z2,z4,z5]),(0,[z7,z1,z2,z53,z663,z6]),(0,[z7,z1,z2,z170,z5,z11]),(0,[z7,z164,z2,z4,z56,z70]),(0,[z187,z7,z2,z741,z4,z5]),(0,[z133,z7,z1,z119,z312,z6]),(0,[z7,z1,z2,z1043,z56,z6])],[(0,[z7,z1126,z1,z2,z4,z5]),(0,[z230,z99,z2,z4,z5,z11]),(0,[z165,z1,z815,z4,z5,z6]),(0,[z7,z1,z2,z4,z1086,z6]),(0,[z7,z1,z349,z4,z56,z6]),(0,[z7,z1,z2,z1127,z5,z6]),(0,[z7,z35,z8,z2,z5,z113]),(0,[z7,z1,z17,z2,z198,z6]),(0,[z7,z1,z801,z2,z4,z6])],[(0,[z7,z409,z1,z2,z5,z11]),(0,[z7,z1,z1128,z2,z4,z6]),(0,[z7,z1,z17,z322,z4,z6]),(0,[z7,z1,z177,z17,z2,z4]),(0,[z7,z1,z2,z4,z1129,z6]),(0,[z45,z7,z1,z2,z4,z316])],[(0,[z7,z1,z2,z4,z1130,z6]),(0,[z7,z1,z1131,z2,z4,z5]),(0,[z7,z241,z1,z2,z4,z11]),(0,[z1,z2,z4,z5,z140,z754]),(0,[z7,z1,z2,z872,z4,z5]),(0,[z7,z1,z27,z4,z457,z56]),(0,[z7,z8,z1,z2,z4,z1105])],[(0,[z7,z1,z2,z4,z1132,z6]),(0,[z230,z206,z99,z4,z5,z6]),(0,[z7,z98,z1,z2,z4,z6]),(0,[z207,z7,z76,z1,z2,z4]),(0,[z91,z1,z2,z174,z5,z11]),(0,[z7,z136,z276,z2,z5,z6]),(0,[z7,z1,z738,z2,z5,z6])]],
   [[(0,[z7,z1,z1133,z4,z5,z6]),(0,[z7,z76,z8,z1,z2,z4]),(0,[z7,z1,z2,z4,z5,z1134]),(0,[z7,z1,z124,z4,z56,z6]),(0,[z7,z1,z4,z896,z56,z6]),(0,[z7,z1,z46,z4,z56,z6]),(0,[z7,z84,z1,z2,z4,z111]),(0,[z7,z1,z87,z198,z5,z18])],[(0,[z13,z1,z14,z4,z5,z11]),(0,[z7,z1,z1135,z2,z4,z5]),(0,[z7,z1,z1136,z2,z4,z6]),(0,[z7,z1,z2,z4,z5,z111]),(0,[z7,z1,z2,z252,z6,z75]),(0,[z7,z745,z1,z17,z2,z4]),(0,[z7,z1,z738,z2,z4,z6]),(0,[z7,z1,z2,z384,z5,z11]),(0,[z131,z7,z1,z2,z4,z316])],[(0,[z7,z1,z1137,z4,z5,z6]),(0,[z7,z1,z313,z206,z4,z5]),(0,[z7,z80,z373,z4,z5,z6]),(0,[z7,z1138,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z953,z6]),(0,[z7,z1,z2,z252,z6,z82]),(0,[z7,z1,z220,z2,z4,z5]),(0,[z7,z1,z738,z2,z53,z6])],[(0,[z7,z1,z2,z4,z1139,z6]),(0,[z7,z1,z2,z4,z5,z1104]),(0,[z133,z7,z1,z119,z5,z466]),(0,[z28,z7,z1,z2,z496,z5]),(0,[z7,z1,z913,z4,z5,z6]),(0,[z74,z7,z1,z17,z102,z4]),(0,[z7,z1,z228,z730,z4,z6])],[(0,[z7,z1,z2,z4,z5,z1140]),(0,[z7,z1,z87,z69,z4,z5]),(0,[z7,z1,z2,z646,z5,z11]),(0,[z7,z1,z2,z770,z4,z5]),(0,[z7,z1,z27,z4,z56,z6]),(0,[z7,z1,z17,z2,z102,z848])],[(0,[z397,z7,z1,z313,z4,z5]),(0,[z7,z409,z1,z2,z5,z732]),(0,[z7,z1,z2,z4,z5,z1141]),(0,[z7,z96,z1,z2,z4,z11]),(0,[z7,z1,z2,z1142,z5,z6]),(0,[z7,z1,z505,z65,z5,z11]),(0,[z7,z1,z790,z4,z5,z11])],[(0,[z278,z7,z1,z2,z4,z56]),(0,[z7,z1,z2,z377,z4,z56]),(0,[z7,z1,z2,z4,z5,z1143]),(0,[z7,z1,z2,z102,z4,z5]),(0,[z7,z1,z2,z4,z478,z11]),(0,[z7,z544,z1,z155,z4,z5])],[(0,[z7,z409,z8,z1,z2,z5]),(0,[z7,z590,z2,z9,z4,z5]),(0,[z7,z1,z2,z4,z5,z466]),(0,[z7,z1,z2,z4,z1144,z6]),(0,[z7,z1,z292,z4,z56,z6]),(0,[z7,z1,z48,z2,z4,z111]),(0,[z7,z1,z17,z2,z232,z6]),(0,[z7,z1,z989,z4,z5,z6]),(0,[z7,z794,z1,z2,z4,z11])]],
   [[(0,[z7,z261,z66,z2,z4,z6])],[(0,[z7,z1,z2,z659,z5,z11]),(0,[z7,z1,z2,z4,z5,z1109]),(0,[z7,z1,z2,z4,z308,z6]),(0,[z7,z1,z2,z65,z5,z11]),(0,[z7,z1145,z2,z4,z56,z6]),(0,[z960,z7,z1,z2,z4,z56]),(0,[z7,z1,z2,z4,z5,z1146]),(0,[z7,z8,z1,z2,z4,z1147])],[(0,[z7,z1,z2,z4,z1148,z6]),(0,[z7,z1,z997,z4,z5,z6]),(0,[z7,z797,z2,z4,z5,z11])],[(0,[z7,z1,z1149,z4,z5,z6]),(0,[z7,z456,z1,z2,z5,z6]),(0,[z207,z7,z98,z1,z2,z4]),(0,[z187,z7,z599,z2,z4,z5]),(0,[z1150,z1,z2,z4,z5,z6]),(0,[z354,z7,z1,z17,z2,z4]),(0,[z1151,z7,z1,z4,z5,z6]),(0,[z7,z1,z2,z721,z4,z5]),(0,[z254,z7,z1,z4,z5,z320]),(0,[z28,z7,z8,z1,z2,z316]),(0,[z7,z1,z2,z275,z6,z186])],[(0,[z7,z1,z2,z4,z1152,z6]),(0,[z7,z1153,z2,z4,z5,z6]),(0,[z1154,z7,z1,z2,z4,z5]),(0,[z7,z285,z1,z2,z4,z5]),(0,[z1155,z7,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z1156]),(0,[z7,z1,z65,z56,z6,z11]),(0,[z7,z1,z87,z4,z5,z253])],[(0,[z7,z1,z1157,z2,z5,z6]),(0,[z7,z1,z4,z65,z242,z6]),(0,[z7,z1,z768,z60,z5,z6]),(0,[z517,z7,z1,z27,z4,z5]),(0,[z7,z1,z220,z2,z5,z11])],[(0,[z7,z1,z2,z4,z5,z1158]),(0,[z7,z1,z2,z4,z5,z1159]),(0,[z7,z1,z2,z4,z5,z1160]),(0,[z7,z2,z741,z4,z5,z6]),(0,[z7,z8,z1,z2,z4,z1050])],[(0,[z7,z1,z532,z4,z56,z6]),(0,[z24,z1,z2,z4,z259,z6]),(0,[z7,z62,z1,z2,z5,z11]),(0,[z7,z1,z2,z770,z5,z11]),(0,[z7,z1,z2,z848,z5,z6]),(0,[z28,z7,z1,z416,z5,z6])]],
   [[(0,[z7,z1,z2,z4,z1161,z6]),(0,[z1,z2,z4,z778,z5,z6]),(0,[z7,z1,z17,z2,z4,z15]),(0,[z1162,z7,z1,z2,z4,z6]),(0,[z7,z1,z737,z2,z4,z6]),(0,[z7,z1,z2,z239,z5,z11])],[(0,[z7,z1,z2,z4,z5,z1163]),(0,[z7,z1,z2,z4,z807,z6]),(0,[z7,z1,z1164,z4,z5,z6]),(0,[z7,z1165,z1,z2,z4,z6]),(0,[z7,z1,z2,z1166,z5,z6]),(0,[z7,z1,z48,z17,z2,z11]),(0,[z254,z7,z1,z17,z4,z6]),(0,[z7,z1,z2,z329,z5,z11])],[(0,[z165,z1,z33,z4,z394,z6]),(0,[z7,z1,z2,z387,z5,z11])],[(0,[z7,z164,z2,z4,z5,z70]),(0,[z7,z2,z1090,z4,z56,z6]),(0,[z7,z1,z17,z2,z53,z11]),(0,[z7,z1,z17,z2,z4,z330])],[(0,[z1,z2,z4,z819,z5,z6]),(0,[z7,z1,z2,z4,z1167,z6]),(0,[z74,z7,z1,z4,z134,z6]),(0,[z7,z1,z505,z4,z56,z11])],[(0,[z397,z7,z409,z1,z5,z6]),(0,[z397,z7,z1,z17,z4,z6]),(0,[z7,z1,z1168,z4,z5,z6]),(0,[z7,z1,z60,z65,z5,z72]),(0,[z1169,z7,z1,z2,z4,z5]),(0,[z7,z1,z913,z292,z4,z6]),(0,[z7,z1,z17,z2,z4,z1106]),(0,[z7,z8,z1,z2,z4,z563]),(0,[z7,z1,z2,z263,z5,z11]),(0,[z7,z1,z2,z4,z1013,z6])],[(0,[z7,z1,z2,z4,z5,z1170]),(0,[z7,z1,z1022,z4,z5,z6]),(0,[z133,z7,z1,z4,z896,z6]),(0,[z7,z8,z1,z2,z56,z11]),(0,[z7,z1,z2,z53,z11,z75])],[(0,[z7,z1,z2,z1171,z4,z6]),(0,[z7,z1,z2,z4,z1025,z6]),(0,[z7,z132,z1,z416,z4,z6]),(0,[z7,z1,z60,z65,z56,z6]),(0,[z7,z1,z822,z2,z4,z5]),(0,[z722,z7,z1,z228,z4,z6])]],
   [[(0,[z7,z1,z1027,z4,z5,z6]),(0,[z7,z1,z2,z4,z56,z11]),(0,[z922,z7,z1,z2,z4,z5]),(0,[z7,z1,z2,z43,z5,z11]),(0,[z54,z1,z2,z4,z5,z627])],[(0,[z77,z1,z2,z4,z819,z6]),(0,[z7,z1,z359,z2,z496,z5]),(0,[z7,z1,z2,z305,z5,z11]),(0,[z74,z7,z1,z913,z4,z6]),(0,[z7,z1,z27,z2,z198,z5]),(0,[z45,z7,z185,z1,z58,z4])],[(0,[z1172,z7,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z105,z11]),(0,[z7,z1,z2,z4,z5,z1173]),(0,[z7,z1,z728,z4,z5,z6]),(0,[z7,z1,z2,z4,z1174,z6]),(1,[z7,z1,z2,z848,z5])],[(0,[z7,z1,z2,z4,z5,z1175]),(0,[z7,z1,z1176,z2,z4,z6]),(0,[z7,z1,z17,z2,z4,z379]),(0,[z7,z1,z2,z4,z1177,z6]),(0,[z7,z1,z2,z4,z762,z6]),(0,[z7,z1,z2,z4,z791,z6]),(0,[z7,z1,z53,z416,z5,z11])],[(0,[z7,z1,z2,z1178,z5,z6]),(0,[z86,z523,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z1179,z6]),(0,[z7,z1,z220,z2,z4,z56])],[(0,[z230,z76,z99,z2,z4,z6]),(0,[z77,z1,z2,z4,z25,z6]),(0,[z7,z1,z2,z228,z4,z6])],[(0,[z7,z1,z2,z555,z5,z11]),(0,[z7,z1,z17,z389,z4,z6]),(0,[z7,z1,z1180,z2,z4,z6]),(0,[z7,z600,z1,z2,z56,z11]),(0,[z7,z1,z87,z576,z4,z5])],[(0,[z7,z1,z423,z4,z56,z6]),(0,[z1181,z1,z2,z4,z5,z6]),(0,[z7,z1182,z1,z2,z4,z6]),(0,[z7,z132,z1,z2,z53,z11])]],
   [[(0,[z207,z7,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z1183]),(0,[z7,z1,z2,z1184,z4,z6]),(0,[z7,z136,z2,z729,z5,z6]),(0,[z7,z1,z2,z102,z4,z56]),(0,[z7,z1,z576,z4,z56,z6]),(0,[z61,z1,z287,z2,z4,z6]),(0,[z7,z185,z1,z2,z4,z478]),(0,[z7,z8,z1,z730,z4,z5])],[(0,[z7,z1145,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z1147,z6]),(0,[z7,z1,z2,z4,z1185,z6]),(0,[z74,z7,z1,z17,z4,z11])],[(0,[z7,z8,z1,z2,z718,z4]),(0,[z45,z7,z734,z1,z2,z4]),(0,[z45,z7,z185,z1,z2,z232])],[(0,[z7,z1,z2,z4,z56,z6]),(0,[z7,z8,z1,z2,z4,z5]),(0,[z7,z1,z2,z1186,z5,z6]),(0,[z7,z1,z2,z4,z5,z1187]),(0,[z7,z1188,z1,z2,z4,z6]),(0,[z7,z1,z59,z2,z4,z242]),(0,[z7,z44,z1,z2,z232,z5])],[(0,[z7,z1000,z1,z2,z4,z6]),(0,[z7,z1,z1189,z4,z5,z6]),(0,[z165,z8,z1,z33,z4,z5]),(0,[z7,z1,z2,z1190,z4,z5]),(0,[z7,z1,z59,z2,z4,z56]),(0,[z7,z8,z1,z2,z4,z312]),(0,[z133,z7,z1,z119,z134,z6]),(0,[z7,z44,z1,z2,z4,z316])],[(0,[z7,z1,z2,z4,z105,z6]),(0,[z7,z1,z2,z4,z1191,z5]),(0,[z13,z1,z332,z14,z4,z6]),(0,[z7,z1,z1192,z2,z4,z5]),(0,[z91,z241,z1,z2,z174,z6]),(0,[z7,z1,z1193,z2,z4,z5]),(0,[z7,z84,z1,z2,z170,z6]),(0,[z7,z1,z101,z2,z4,z11]),(0,[z7,z1,z1194,z2,z4,z5]),(0,[z7,z1,z1019,z2,z4,z56]),(0,[z7,z29,z1,z2,z489,z11]),(0,[z7,z1,z2,z4,z840,z11])],[(0,[z7,z1195,z1,z2,z4,z6]),(0,[z7,z80,z153,z4,z5,z11]),(0,[z7,z1,z17,z2,z4,z111]),(0,[z7,z1,z771,z4,z56,z6]),(0,[z28,z7,z1,z2,z228,z6]),(0,[z7,z734,z1,z2,z4,z5])],[(0,[z7,z1,z2,z1196,z5,z6]),(0,[z7,z1,z2,z4,z1197,z6]),(0,[z7,z8,z80,z153,z4,z5]),(0,[z7,z1,z2,z4,z563,z6]),(0,[z7,z1,z2,z102,z4,z111]),(0,[z7,z1,z220,z2,z228,z4]),(0,[z7,z1,z2,z228,z4,z316])]],
   [[(0,[z7,z1,z2,z4,z1198,z6]),(0,[z7,z8,z1,z2,z5,z479]),(0,[z7,z1199,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z134,z6]),(0,[z7,z1,z2,z496,z4,z5]),(0,[z7,z1,z27,z87,z4,z56]),(0,[z7,z1,z441,z4,z56,z6])],[(0,[z7,z1,z1200,z2,z4,z5]),(0,[z7,z1,z17,z2,z32,z4]),(0,[z7,z1,z768,z2,z5,z6]),(0,[z7,z1,z17,z2,z4,z1010])],[(0,[z7,z1,z2,z4,z1201,z6]),(0,[z7,z1202,z1,z2,z4,z6]),(0,[z7,z1,z2,z477,z5,z11]),(0,[z7,z1,z2,z4,z1203,z6]),(0,[z7,z1,z1204,z2,z4,z6]),(0,[z7,z277,z2,z4,z243,z6]),(0,[z7,z1,z17,z2,z982,z4]),(0,[z7,z1,z2,z198,z563,z6])],[(0,[z7,z1,z206,z4,z56,z6]),(0,[z7,z1,z2,z4,z1123,z5]),(0,[z7,z456,z1,z17,z2,z6]),(0,[z7,z1,z1205,z4,z5,z6]),(0,[z7,z1,z525,z65,z5,z11])],[(0,[z7,z1,z2,z4,z1206,z6]),(0,[z7,z1,z4,z134,z56,z6]),(0,[z133,z7,z1,z119,z5,z11]),(0,[z7,z1,z17,z2,z4,z466]),(0,[z7,z544,z8,z1,z4,z56]),(0,[z7,z1,z2,z4,z103,z11])],[(0,[z7,z1,z2,z4,z5,z1207]),(0,[z7,z1,z313,z17,z2,z4]),(0,[z7,z1,z2,z1208,z5,z6]),(0,[z7,z1,z2,z4,z783,z6]),(0,[z7,z1,z334,z87,z4,z18]),(0,[z7,z1,z2,z53,z6,z75])],[(0,[z7,z1,z1209,z2,z4,z5]),(0,[z7,z1,z139,z4,z56,z6]),(0,[z7,z8,z1,z2,z5,z11]),(0,[z7,z8,z1,z2,z1073,z4])],[(0,[z7,z1,z2,z4,z5,z1210]),(0,[z7,z1211,z1,z2,z4,z5]),(0,[z7,z1,z1212,z2,z4,z5]),(0,[z578,z7,z1,z17,z4,z6]),(0,[z163,z1,z2,z283,z4,z5]),(0,[z7,z1,z2,z4,z1213,z6]),(0,[z7,z1,z2,z4,z5,z1214]),(0,[z7,z1,z60,z65,z5,z6]),(0,[z7,z1,z602,z4,z56,z6]),(0,[z7,z62,z1,z17,z2,z11]),(0,[z519,z7,z1,z2,z228,z4])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 8 256 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 8 256 bkB c

def parents : List (ℕ × List W) := expandN 0 (level0 8 rows)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem gf : allGoalFree 0 (level0 8 rows) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa0 : chunkB SA 2 ((parents.drop 0).take 1) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem paend : ((parents.drop 1)).isEmpty = true := by
  decide +kernel

theorem windowsA : windowsG (chunkB SA 2) parents 0 [1] = true :=
  windowsG_cons pa0 (windowsG_nil paend)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 508) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 508).take 509) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1017).take 339) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1356)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [508, 509, 339] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 71).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 71).take 66).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 137).take 62).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 199).take 57).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [71, 66, 62, 57] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_nil pcend))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 8) (nb2 := 256) (by norm_num) gf windowsC windowsB windowsA

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 256, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

theorem solve (s : ℕ) (hs : HasCircuitSize 6 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  obtain ⟨C, fits, size, computes⟩ := hs
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, mem, op⟩ := hasNot
    have short : binaryCost C.gates < C.size :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr
        ⟨g, mem, by simp [isBinary, op]⟩
    have bound := bound_from_search rows rfl (by decide) reject sample_ok C.gates C.output fits computes
    refine ⟨witness, by simp [Monotone2, witness], ?_, witness_ok⟩
    change 10 ≤ s
    omega
  · refine ⟨C, ?_, size, computes⟩
    intro g mem
    obtain ⟨op, cap⟩ := fits g mem
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
    exact ⟨op.elim Or.inl (fun h => h.elim Or.inr (fun eq => (hasNot ⟨g, mem, eq⟩).elim)), cap⟩

end PEqualNP.Outside.L_meta_85817

theorem PEqualNP.Outside.L_meta_85817 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241384 * 2 ^ 32 + 4001949824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241384 * 2 ^ 32 + 4001949824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_85817.solve