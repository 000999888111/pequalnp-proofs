import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86007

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
  Nat.testBit (4008241832 * 2 ^ 32 + 4008239232) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x204282cd90c370d8#64 ++ 0x04085059b2186e1b#64 ++ 0x68c78fffb1c7f1fd#64 ++ 0xed18f1fff638fe3f#64 : BitVec 256),
   (0x431936229618b628#64 ++ 0x086326c452c316c5#64 ++ 0xf739f623de38fe3f#64 ++ 0xfee73ec47bc71fc7#64 : BitVec 256),
   (0x982c5834602d0b70#64 ++ 0x33058b068c05a16e#64 ++ 0xb83e783c603f1ffe#64 ++ 0xf707cf078c07e3ff#64 : BitVec 256),
   (0x1d806f407b401d80#64 ++ 0x83b00de80f6803b0#64 ++ 0xdfc07fc07fc01fc7#64 ++ 0xbbf80ff80ff803f8#64 : BitVec 256),
   (0x1ef780006db6c001#64 ++ 0x43def0000db6d800#64 ++ 0xffff80007fffe007#64 ++ 0xdffff0000ffffc00#64 : BitVec 256),
   (0x1ffffdbb00000002#64 ++ 0x63ffffb760000000#64 ++ 0x1fffffff80000007#64 ++ 0x63fffffff0000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [13, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x01006d0000000000 0x00200da000000000 0x00007fc000000000 0x20000ff800000000

def z1 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0xdfc07fc07fc01fc7 0xbbf80ff80ff803f8

def z2 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0xffff80007fffe007 0xdffff0000ffffc00

def z3 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x1fffffff80000007 0x63fffffff0000000

def z4 : W := mkw 0x204282cd90c370d8 0x04085059b2186e1b 0x68c78fffb1c7f1fd 0xed18f1fff638fe3f

def z5 : W := mkw 0x431936229618b628 0x086326c452c316c5 0xf739f623de38fe3f 0xfee73ec47bc71fc7

def z6 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0xb83e783c603f1ffe 0xf707cf078c07e3ff

def z7 : W := mkw 0x1ffffdbb04b6c003 0x63ffffb76096d800 0x3fffffff803fe007 0x67fffffff007fc00

def z8 : W := mkw 0x0000000060000900 0x000000000c000120 0x8000000060001fc0 0x900000000c0003f8

def z9 : W := mkw 0x0000024010401080 0x0000004802080210 0x48c00fc031c011c5 0xa91801f806380238

def z10 : W := mkw 0x1d806d006b000d00 0x83b00da00d6001a0 0x970070004e000e02 0x12e00e0009c001c0

def z11 : W := mkw 0x1ffffdbb6db6c003 0x63ffffb76db6d800 0xffffffffffffe007 0xfffffffffffffc00

def z12 : W := mkw 0x3ef782cdfdf7f0d9 0x47def059bfbefe1b 0xffff8ffffffff1ff 0xfffff1fffffffe3f

def z13 : W := mkw 0x01087dbb00000002 0x20210fb760000000 0x00007fff80000000 0x20000ffff0000000

def z14 : W := mkw 0x5fffffbb9618b62a 0x6bfffff772c316c5 0xffffffffde38fe3f 0xfffffffffbc71fc7

def z15 : W := mkw 0x1eb500006d348001 0x43d6a0000da69000 0x973800004e380002 0x12e7000009c70000

def z16 : W := mkw 0x200002cd904130d8 0x04000059b208261b 0x00000fff800011f8 0x200001fff000023f

def z17 : W := mkw 0x2000024490c370d8 0x0400004892186e1b 0x68c00fc031c7f1fd 0xad1801f80638fe3f

def z18 : W := mkw 0x0100260012001400 0x002004c002400280 0xd70076005e001e07 0xbae00ec00bc003c0

def z19 : W := mkw 0x2000024490c370d8 0x0400004892186e1b 0x6000000031c7f1f8 0x8c0000000638fe3f

def z20 : W := mkw 0x4319342206188620 0x0863268440c310c4 0x973870004e380e02 0x12e70e0009c701c0

def z21 : W := mkw 0x5f997f62ff58bfa8 0x8bf32fec5feb17f5 0xfff9ffe3fff8ffff 0xffff3ffc7fff1fff

def z22 : W := mkw 0x204282c990c27088 0x0408505932184e11 0x40c187c391c0e001 0x081830f872381c00

def z23 : W := mkw 0x982c5830602c0b20 0x33058b060c058164 0x9038700040380e02 0x12070e00080701c0

def z24 : W := mkw 0x07d3a58b00000002 0x40fa74b160000000 0x0fc78fff80000005 0x61f8f1fff0000000

def z25 : W := mkw 0x25c2a7cd9bc374d8 0x84b854f9b3786e9b 0x6fc78fffbfc7f1fd 0xedf8f1fff7f8fe3f

def z26 : W := mkw 0x1d806f4012401d80 0x83b00de8024803b0 0x1fc07fc000001fc7 0x23f80ff8000003f8

def z27 : W := mkw 0x9824481460250950 0x330489028c04a12a 0x0806081c200701c0 0x0100c1038400e038

def z28 : W := mkw 0x9ffffdbf602d0b72 0x73ffffb7ec05a16e 0xbfffffffe03f1fff 0xf7fffffffc07e3ff

def z29 : W := mkw 0x5b3d3622f63cb628 0x0b67a6c45ec796c5 0xff3ff623fe3ffe3f 0xffe7fec47fc7ffc7

def z30 : W := mkw 0x1ce6c99900000002 0x639cd93320000000 0x08c609dc00000000 0x0118c13b80000000

def z31 : W := mkw 0x1ef7c9996db6c003 0x63def9332db6d800 0xffff89dc7fffe007 0xdffff13b8ffffc00

def z32 : W := mkw 0x6353a6cb96d2f488 0x0c6a74d972da5e91 0x47c187c39fc0e001 0x08f830f873f81c00

def z33 : W := mkw 0x3dc2efcdfbc37dd8 0x87b85df9bf786fbb 0xffc7ffffffc7ffff 0xfff8fffffff8ffff

def z34 : W := mkw 0x1ffffdbb6b000d02 0xe3ffffb76d6001a0 0x9fffffffce000e07 0x73fffffff9c001c0

def z35 : W := mkw 0x0000000400010050 0x000000008000200a 0x2806083c200711fc 0xe500c1078400e23f

def z36 : W := mkw 0x0211000004108000 0x0042200000821000 0xf73980005e38e007 0xdee730000bc71c00

def z37 : W := mkw 0x204282c990c27088 0x0408505932184e11 0x68c787c3b1c7e005 0xcd18f0f87638fc00

def z38 : W := mkw 0xb82c5a74f0ef7bf8 0x37058b4e9e1def7f 0xf83e783c71fffffe 0xff07cf078e3fffff

def z39 : W := mkw 0x0066800000a64001 0x400cd0000014c800 0x0006000000070000 0x0000c0000000e000

def z40 : W := mkw 0x1ef782407ff6dd81 0xc3def0480ffedbb0 0xffff80007fffffc7 0xdffff0000ffffff8

def z41 : W := mkw 0x1824000060240000 0x030480000c048000 0xb83e0000603f0006 0xd707c0000c07e000

def z42 : W := mkw 0x06d380000d92c001 0x40da700001b25800 0x47c180001fc0e001 0x08f8300003f81c00

def z43 : W := mkw 0x0000020090003008 0x0000004012000601 0x600186239000f03d 0xec0030c472001e07

def z44 : W := mkw 0x0042808900000000 0x0008501120000000 0x08c78fff80000005 0x6118f1fff0000000

def z45 : W := mkw 0x3fffffff90c370da 0x67fffffff2186e1b 0x7fffffffb1c7f1ff 0xeffffffff638fe3f

def z46 : W := mkw 0x20000244904130d8 0x040000489208261b 0x00000000000011f8 0x000000000000023f

def z47 : W := mkw 0xa0000244f0ef7bf8 0x140000489e1def7f 0xe000000071fffff8 0x9c0000000e3fffff

def z48 : W := mkw 0x0277800004b6c001 0x404ef0000096d800 0x203f8000003fe000 0x4407f0000007fc00

def z49 : W := mkw 0x000002407b401d80 0x800000480f6803b0 0xc00000007fc01fc0 0x980000000ff803f8

def z50 : W := mkw 0x8008583400090b70 0x30010b068001216e 0x0000783c00001ff8 0x20000f07800003ff

def z51 : W := mkw 0x1ca4000069240001 0x439480000d248000 0x0000000000000000 0x0000000000000000

def z52 : W := mkw 0x5f997f627f589fa0 0x8bf32fec4feb13f4 0xdff87fc07ff81fc7 0xbbff0ff80fff03f8

def z53 : W := mkw 0x204282c990c27088 0x0408505932184e11 0x60c187e391c0f03d 0xec1830fc72381e07

def z54 : W := mkw 0x400000008418a228 0x0800000010831445 0x200000000038e038 0x0400000000071c07

def z55 : W := mkw 0x1ce6800069a64001 0x439cd0000d34c800 0x08c6000021c70000 0x0118c0000438e000

def z56 : W := mkw 0xb86edafdf0ef7bf8 0x370ddb5fbe1def7f 0xf8fffffff1ffffff 0xff1ffffffe3fffff

def z57 : W := mkw 0x400002009618b628 0x0800004012c316c5 0xe00000005e38fe38 0x9c0000000bc71fc7

def z58 : W := mkw 0xdb3d7e32f63cbf28 0x3b67afc65ec797e5 0xf739f623de38fe3f 0xfee73ec47bc71fc7

def z59 : W := mkw 0x0008102000080220 0x0001020400010044 0xb038702040381e3e 0xf6070e04080703c7

def z60 : W := mkw 0xdb3d7e36f63dbf78 0x3b67afc6dec7b7ef 0xff3ffe3ffe3fffff 0xffe7ffc7ffc7ffff

def z61 : W := mkw 0x1ffffffb7b401d82 0xe3ffffff6f6803b0 0xdfffffffffc01fc7 0xfbfffffffff803f8

def z62 : W := mkw 0x1deefdbb00000002 0x63bddfb760000000 0x08c67fff80000000 0x2118cffff0000000

def z63 : W := mkw 0xbeffdafdfdfffbf9 0x77dffb5fbfbfff7f 0xffffffffffffffff 0xffffffffffffffff

def z64 : W := mkw 0x431936229618b628 0x086326c452c316c5 0xf73870005e38fe3a 0x9ee70e000bc71fc7

def z65 : W := mkw 0x3dc2efc9fbc27d88 0x87b85df93f784fb1 0xdfc1ffc3ffc0ffc7 0xbbf83ff87ff81ff8

def z66 : W := mkw 0x410026009618b628 0x082004c012c316c5 0xf70076005e38fe3f 0xbee00ec00bc71fc7

def z67 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0x97007fc04e001fc2 0x32e00ff809c003f8

def z68 : W := mkw 0xd92c7e36f22d3f78 0x3b258fc6de45a7ef 0xb83e7e3fe03f1ffe 0xf707cfc7fc07e3ff

def z69 : W := mkw 0x204280cd00c340d0 0x04085019a018681a 0x08c609dc21c701c0 0x0118c13b8438e038

def z70 : W := mkw 0x0100260092003408 0x002004c012400681 0xf701f623de00fe3f 0xfee03ec47bc01fc7

def z71 : W := mkw 0x0277800004b6c001 0x404ef0000096d800 0x68ff800031ffe005 0xcd1ff000063ffc00

def z72 : W := mkw 0x07ffb5bb00000002 0x60fff6b760000000 0x07ff87ff80000001 0x40fff0fff0000000

def z73 : W := mkw 0x1800480060000900 0x030009000c000120 0x9800780060001fc6 0xb3000f000c0003f8

def z74 : W := mkw 0x058027401b401480 0x80b004e803680290 0x47c007c01fc00001 0x08f800f803f80000

def z75 : W := mkw 0x802c1034002d0270 0x300582068005a04e 0x203e003c003f0038 0x4407c0078007e007

def z76 : W := mkw 0x0042808900824000 0x0008501120104800 0x68c78fffb1c7e005 0xed18f1fff638fc00

def z77 : W := mkw 0x0000000060240000 0x000000000c048000 0xa0000000603f0000 0x940000000c07e000

def z78 : W := mkw 0x635bb6ef96dbf6f8 0x0c6b76ddf2db7edf 0xffffffffffffffff 0xffffffffffffffff

def z79 : W := mkw 0x1ce6800069a64001 0x439cd0000d34c800 0xb8fe000061ff0006 0xd71fc0000c3fe000

def z80 : W := mkw 0x1ff7ef407ff6dd81 0xc3fefde80ffedbb0 0xffffffc07fffffc7 0xfffffff80ffffff8

def z81 : W := mkw 0x1ef7800004b6c001 0x43def0000096d800 0x3fff8000003fe007 0x47fff0000007fc00

def z82 : W := mkw 0x27d3a7cb90c2708a 0x44fa74f972184e11 0x47c187c391c0e001 0x08f830f872381c00

def z83 : W := mkw 0x1c80494069400980 0x839009280d280130 0x98c079c061c01fc6 0xb3180f380c3803f8

def z84 : W := mkw 0x2042808d80836058 0x04085011b0106c0b 0x68c7803fb1c7e03d 0xcd18f007f638fc07

def z85 : W := mkw 0x000000006b000d00 0x800000000d6001a0 0x800000004e000e00 0x1000000009c001c0

def z86 : W := mkw 0x5fffffbbffbef62b 0x6bfffff77ff7dec5 0xfffffffffffffe3f 0xffffffffffffffc7

def z87 : W := mkw 0x0042800000824000 0x0008500000104800 0x68c7800031c7e005 0xcd18f0000638fc00

def z88 : W := mkw 0x1ffffdbb00824002 0x63ffffb760104800 0x7fffffffb1c7e007 0xeffffffff638fc00

def z89 : W := mkw 0x6353a6cf96d3f4d8 0x0c6a74d9f2da7e9b 0x6fc78fffbfc7f1fd 0xedf8f1fff7f8fe3f

def z90 : W := mkw 0x81087f7412491ff0 0xb0210fee824923fe 0x00007ffc00001ff8 0x20000fff800003ff

def z91 : W := mkw 0x1ef780896db6c001 0x43def0112db6d800 0xffff8fffffffe007 0xfffff1fffffffc00

def z92 : W := mkw 0x982c5830602c0b20 0x33058b060c058164 0xb83e7000603f0e06 0xd707ce000c07e1c0

def z93 : W := mkw 0x1fbd7d3200000002 0x63f7afa640000000 0x1738700000000002 0x02e70e0000000000

def z94 : W := mkw 0x431936269619b678 0x086326c4d2c336cf 0xff3ffe3ffe3fffff 0xffe7ffc7ffc7ffff

def z95 : W := mkw 0x1ffffffb7ff6dd83 0xe3ffffff6ffedbb0 0xffffffffffffffc7 0xfffffffffffffff8

def z96 : W := mkw 0x9ffffdbf6dbfcb73 0x73ffffb7edb7f96e 0xffffffffffffffff 0xffffffffffffffff

def z97 : W := mkw 0x1ef7800000824000 0x43def00000104800 0x7fff800031c7e007 0xcffff0000638fc00

def z98 : W := mkw 0x2000024490c370d8 0x0400004892186e1b 0x60018623b1c7f1fd 0xec0030c47638fe3f

def z99 : W := mkw 0x06d380006db6c001 0x40da70000db6d800 0xe7c180007fffe001 0x9cf830000ffffc00

def z100 : W := mkw 0x1ce6c99900000002 0x639cd93320000000 0x08c78fff80000005 0x6118f1fff0000000

def z101 : W := mkw 0x0211000004108000 0x0042200000821000 0x203980000038e000 0x4407300000071c00

def z102 : W := mkw 0x027780006db6c001 0x404ef0000db6d800 0xe03f80007fffe000 0xdc07f0000ffffc00

def z103 : W := mkw 0x410836229618b628 0x082106c452c316c5 0xe0007623de38fe38 0xbc000ec47bc71fc7

def z104 : W := mkw 0x1eb500006db6c001 0x43d6a0000db6d800 0xf73800007fffe002 0x9ee700000ffffc00

def z105 : W := mkw 0xc3197e369619bf78 0x38632fc6d2c337ef 0xf739fe3fde38ffff 0xfee73fc7fbc71fff

def z106 : W := mkw 0x1d806f4010401080 0x03b00de802080210 0x5fc07fc031c011c7 0xabf80ff806380238

def z107 : W := mkw 0x027f90bb00000002 0x604ff21760000000 0x003f803f80000000 0x4007f007f0000000

def z108 : W := mkw 0x0100260012001400 0x002004c002400280 0x470006001e000001 0x08e000c003c00000

def z109 : W := mkw 0x9ce6c99d60250952 0x739cd933ac04a12a 0x08c609dc200701c0 0x0118c13b8400e038

def z110 : W := mkw 0x9824481060240900 0x330489020c048120 0x0000000000000000 0x0000000000000000

def z111 : W := mkw 0xb86ed8fd60ef4bf0 0x370ddb1fac1de97e 0xb8fe79fc61ff1ffe 0xf71fcf3f8c3fe3ff

def z112 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0x28ff800021ffe000 0x451ff000043ffc00

def z113 : W := mkw 0x000000006db6c001 0x000000000db6d800 0xe00000007fffe000 0x9c0000000ffffc00

def z114 : W := mkw 0x4108362292083628 0x082106c4524106c5 0x0000762380001e38 0x20000ec4700003c7

def z115 : W := mkw 0x2000004400c340d0 0x040000088018681a 0x0000000021c701c0 0x000000000438e038

def z116 : W := mkw 0x80000004602d0b70 0x100000008c05a16e 0xa0000000603f1ff8 0x940000000c07e3ff

def z117 : W := mkw 0x1ffffdbb00080222 0x63ffffb760010044 0xbfffffffc0381e3f 0xf7fffffff80703c7

def z118 : W := mkw 0x1c80494069400980 0x839009280d280130 0x08c009c021c001c0 0x0118013804380038

def z119 : W := mkw 0x0066809900000002 0x600cd01320000000 0x0006001c00000000 0x0000c00380000000

def z120 : W := mkw 0x1ca4000069240000 0x039480000d248000 0xfffe00007fff0007 0xdfffc0000fffe000

def z121 : W := mkw 0x982c583400090b70 0x33058b068001216e 0x183e783c00001ffe 0x6307cf07800003ff

def z122 : W := mkw 0x0042820090827008 0x0008504012104e01 0x68c78623b1c7f03d 0xed18f0c47638fe07

def z123 : W := mkw 0x0042808900000000 0x0008501120000000 0x08c609dc00000000 0x0118c13b80000000

def z124 : W := mkw 0x07d3a58b00000002 0x40fa74b160000000 0x07c187c380000001 0x00f830f870000000

def z125 : W := mkw 0x635bb6af969bf678 0x0c6b76d5f2d37ecf 0xf73ff63fde3ffe3f 0xfee7fec7fbc7ffc7

def z126 : W := mkw 0xda3d5836e43dab78 0x3b47ab06dc87b56f 0xb83ff83fe03ffffe 0xf707ff07fc07ffff

def z127 : W := mkw 0x421910228418a228 0x0843220450831445 0x203980238038e038 0x4407300470071c07

def z128 : W := mkw 0x5b197e22f618bf28 0x0b632fc45ec317e5 0xff39fe23fe38ffff 0xffe73fc47fc71fff

def z129 : W := mkw 0x0008102400090270 0x000102048001204e 0xb83e783c603f1ffe 0xf707cf078c07e3ff

def z130 : W := mkw 0x1c80000069000000 0x039000000d200000 0xdfc000007fc00007 0x9bf800000ff80000

def z131 : W := mkw 0x182c583060000900 0x23058b060c000120 0x983e783c60001fc6 0xf307cf078c0003f8

def z132 : W := mkw 0x2042808d80836058 0x04085011b0106c0b 0x2007803f8007e038 0x4400f007f000fc07

def z133 : W := mkw 0x98244814602d0b70 0x330489028c05a16e 0xa806081c603f1ff8 0x9500c1038c07e3ff

def z134 : W := mkw 0x1b3d7c3200000000 0x2367af8640000000 0x1f3ffe3f80000007 0x63e7ffc7f0000000

def z135 : W := mkw 0x0580250000000000 0x00b004a000000000 0x07c007c000000001 0x00f800f800000000

def z136 : W := mkw 0x625b92ef94dbf2f8 0x0c4b725df29b7e5f 0x68ff8fffb1fff1fd 0xed1ff1fff63ffe3f

def z137 : W := mkw 0x9dac7f747b6d1ff0 0xb3b58fee8f6da3fe 0xfffe7ffc7fff1fff 0xffffcfff8fffe3ff

def z138 : W := mkw 0x204282cd90c370d8 0x04085059b2186e1b 0x08c60fffa1c711f8 0x2118c1fff438e23f

def z139 : W := mkw 0x43197fbb9618b62a 0x28632ff772c316c5 0xf739ffffde38fe3f 0xfee73ffffbc71fc7

def z140 : W := mkw 0x1effd83000000000 0x63dffb0600000000 0x1ffff83c00000007 0x63ffff0780000000

def z141 : W := mkw 0x1824480060240900 0x030489000c048120 0xb83e7800603f1fc6 0xf707cf000c07e3f8

def z142 : W := mkw 0x06f780000db6c001 0x40def00001b6d800 0x67ff80001fffe001 0x4cfff00003fffc00

def z143 : W := mkw 0x8000000400090b70 0x100000008001216e 0x0000000000001ff8 0x00000000000003ff

def z144 : W := mkw 0x014afdbb00000002 0x20295fb760000000 0x08c7ffff80000005 0x6118fffff0000000

def z145 : W := mkw 0x7fffffff96dbf6fa 0x6ffffffff2db7edf 0xffffffffffffffff 0xffffffffffffffff

def z146 : W := mkw 0x1ffffdfb69400982 0xe3ffffbf6d280130 0x1fffffffa1c001c7 0x63fffffff4380038

def z147 : W := mkw 0x8000481400010950 0x300009028000212a 0x0000081c000001c0 0x0000010380000038

def z148 : W := mkw 0x5d887f62fb483fa8 0x8bb10fec5f6907f5 0xdfc07fe3ffc01fff 0xbbf80ffc7ff803ff

def z149 : W := mkw 0x1eb500006d348001 0x43d6a0000da69000 0xf73980005e38e007 0xdee730000bc71c00

def z150 : W := mkw 0x1ff7a58b00000002 0x43fef4b160000000 0x1fff87c380000007 0x43fff0f870000000

def z151 : W := mkw 0x3fffffff904130da 0x67fffffff208261b 0x1fffffff800011ff 0x63fffffff000023f

def z152 : W := mkw 0x5fffb622ffbef629 0x4bfff6c45ff7dec5 0xfffff623fffffe3f 0xfffffec47fffffc7

def z153 : W := mkw 0x1ff7ed9b00000002 0x63fefdb360000000 0x0fc78fdf80000001 0x01f8f1fbf0000000

def z154 : W := mkw 0x1800480000000000 0x0300090000000000 0x1800780000000006 0x23000f0000000000

def z155 : W := mkw 0x05806f401b401d80 0x80b00de8036803b0 0x47c07fc01fc01fc1 0x28f80ff803f803f8

def z156 : W := mkw 0x1d806f447b411dd0 0x83b00de88f6823ba 0xffc67ffc7fc71fff 0xfff8cfff8ff8e3ff

def z157 : W := mkw 0x802c5834002d0b70 0x30058b068005a16e 0x203e783c003f1ff8 0x6407cf078007e3ff

def z158 : W := mkw 0x431126029610b408 0x086224c052c21681 0x470186039e00e001 0x08e030c073c01c00

def z159 : W := mkw 0x9effd8346dbfcb71 0x73dffb068db7f96e 0xfffff83c7fffffff 0xffffff078fffffff

def z160 : W := mkw 0x182c583060240000 0x23058b060c048000 0xb83e783c603f0006 0xf707cf078c07e000

def z161 : W := mkw 0x03197dbb00000002 0x20632fb760000000 0x1739ffff80000007 0x62e73ffff0000000

def z162 : W := mkw 0x204282cd90c370d8 0x04085059b2186e1b 0x68c609dc31c7f1f8 0x8d18c13b8638fe3f

def z163 : W := mkw 0xc1087e3692093f78 0x38210fc6d24127ef 0x00007e3f80001ff8 0x20000fc7f00003ff

def z164 : W := mkw 0x1ef7800000000000 0x43def00000000000 0x1fff800000000007 0x43fff00000000000

def z165 : W := mkw 0x1de6efd97b401d82 0xe3bcddfb2f6803b0 0xdfc67fdc7fc01fc7 0xbbf8cffb8ff803f8

def z166 : W := mkw 0x06d380000d92c001 0x40da700001b25800 0xf7f980005ff8e007 0xdeff30000bff1c00

def z167 : W := mkw 0x3ffffffffdf7f0db 0x67ffffffffbefe1b 0xfffffffffffff1ff 0xfffffffffffffe3f

def z168 : W := mkw 0x800000046dbfcb71 0x100000008db7f96e 0xe00000007ffffff8 0x9c0000000fffffff

def z169 : W := mkw 0x982c5a34f02d3b78 0x33058b469e05a76f 0xf83ffe3ff03fffff 0xff07ffc7fe07ffff

def z170 : W := mkw 0x982c5830602c0b20 0x33058b060c058164 0x9838780060381fc6 0xb3070f000c0703f8

def z171 : W := mkw 0x1ffffdbb60000902 0x63ffffb76c000120 0x9fffffffe0001fc7 0xf3fffffffc0003f8

def z172 : W := mkw 0x1824000060240000 0x030480000c048000 0x9038000040380002 0x1207000008070000

def z173 : W := mkw 0x9fffffff7b6d1ff2 0xf3ffffffef6da3fe 0xffffffffffff1fff 0xffffffffffffe3ff

def z174 : W := mkw 0x9ebd58346d3d8b71 0x73d7ab068da7b16e 0xbf3e783c6e3f1ffe 0xf7e7cf078dc7e3ff

def z175 : W := mkw 0x9824481460250950 0x330489028c04a12a 0x2806083c200711fc 0xe500c1078400e23f

def z176 : W := mkw 0x06d380000d92c001 0x40da700001b25800 0x6fc780003fc7e005 0xcdf8f00007f8fc00

def z177 : W := mkw 0x4000020092083628 0x08000040124106c5 0x0000000000001e38 0x00000000000003c7

def z178 : W := mkw 0x1d8026007b001400 0x03b004c00f600280 0xdfc076007fc01e07 0xbbf80ec00ff803c0

def z179 : W := mkw 0x000810bb00000002 0x2001021760000000 0x0000003f80000000 0x00000007f0000000

def z180 : W := mkw 0x1ce6c99969a64003 0x639cd9332d34c800 0x08c609dc21c70000 0x0118c13b8438e000

def z181 : W := mkw 0x0000008900000000 0x0000001120000000 0x00000fff80000000 0x200001fff0000000

def z182 : W := mkw 0x1824000060240000 0x030480000c048000 0x0806000020070000 0x0100c0000400e000

def z183 : W := mkw 0xb866caddf0e779d8 0x370cd95bbe1cef3b 0x68c78fffb1c7f1fd 0xed18f1fff638fe3f

def z184 : W := mkw 0x2000008d80012058 0x04000011b000240b 0x0000003f80000038 0x00000007f0000007

def z185 : W := mkw 0x1fbd7dbb00000002 0x63f7afb760000000 0x17387fff80000002 0x22e70ffff0000000

def z186 : W := mkw 0x1d887ffb7b401d82 0xa3b10fff6f6803b0 0xdfc07fffffc01fc7 0xbbf80ffffff803f8

def z187 : W := mkw 0x058027401b401480 0x80b004e803680290 0xd7c077c05fc01e07 0xbaf80ef80bf803c0

def z188 : W := mkw 0x01006f4012401d80 0x80200de8024803b0 0x00007fc000001fc0 0x20000ff8000003f8

def z189 : W := mkw 0x3ffffdff00c340d2 0x67ffffbfe018681a 0x1fffffffa1c701c7 0x63fffffff438e038

def z190 : W := mkw 0xa06e90bd80af6278 0x340dd217b015ec4f 0x203f803f803fe038 0x4407f007f007fc07

def z191 : W := mkw 0x1d806d0000000000 0x03b00da000000000 0x1fc07fc000000007 0x23f80ff800000000

def z192 : W := mkw 0x1c80494069400980 0x839009280d280130 0xdfc009c07fc001c7 0x9bf801380ff80038

def z193 : W := mkw 0x21087fff904130da 0x24210ffff208261b 0x00007fff800011f8 0x20000ffff000023f

def z194 : W := mkw 0x025380000492c000 0x004a700000925800 0xffff80007fffe007 0xdffff0000ffffc00

def z195 : W := mkw 0x0000000000000000 0x0000000000000000 0x9000700040001e06 0xb2000e00080003c0

def z196 : W := mkw 0x20000244fdf7f0d9 0x040000489fbefe1b 0xe00000007ffff1f8 0x9c0000000ffffe3f

def z197 : W := mkw 0xdffffe36ffbfff79 0x7bffffc6dff7ffef 0xfffffe3fffffffff 0xffffffc7ffffffff

def z198 : W := mkw 0x192c7dbb00000002 0x23258fb760000000 0x183e7fff80000006 0x6307cffff0000000

def z199 : W := mkw 0x431934228618a628 0x0863268450c314c5 0xb739f023ce38ee3a 0x56e73e0479c71dc7

def z200 : W := mkw 0xa04adafd90cb7bf8 0x34095b5fb2196f7f 0x68c7ffffb1c7fffd 0xed18fffff638ffff

def z201 : W := mkw 0x4311240206108400 0x0862248040c21080 0x070000000e000000 0x00e0000001c00000

def z202 : W := mkw 0x5f997d226f188f20 0x8bf32fa44de311e4 0x973870004e380e02 0x12e70e0009c701c0

def z203 : W := mkw 0x07d3a58b0d92c003 0x40fa74b161b25800 0x47c187c39fc0e001 0x08f830f873f81c00

def z204 : W := mkw 0x4108362292083628 0x082106c4524106c5 0xb0387623c0381e3e 0xf6070ec4780703c7

def z205 : W := mkw 0x182c583000000000 0x23058b0600000000 0x1038700000000002 0x02070e0000000000

def z206 : W := mkw 0x07d3a7401fd2d481 0xc0fa74e803fa5a90 0x47c187c01fc0e001 0x08f830f803f81c00

def z207 : W := mkw 0x3ffffdbf8083605a 0x67ffffb7f0106c0b 0x3fffffff8007e03f 0x67fffffff000fc07

def z208 : W := mkw 0x1d806f40fb403d88 0x83b00de81f6807b1 0xffc1ffe3ffc0ffff 0xfff83ffc7ff81fff

def z209 : W := mkw 0x1d806d406b400d80 0x83b00da80d6801b0 0x9fc079c06fc00fc2 0x13f80f380df801f8

def z210 : W := mkw 0x1fd3ed8b00000002 0x43fa7db160000000 0x1fc1ffc380000007 0x23f83ff870000000

def z211 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0x9038783c40381ffa 0x32070f07880703ff

def z212 : W := mkw 0x986ed8bd602d0b70 0x330ddb17ac05a16e 0xb8ffffffe03f1fff 0xf71ffffffc07e3ff

def z213 : W := mkw 0x227f90bf8083605a 0x644ff217f0106c0b 0x203f803f8007e038 0x4407f007f000fc07

def z214 : W := mkw 0x431936629658b6a8 0x086326cc52cb16d5 0xfff9ffe3fff8ffff 0xffff3ffc7fff1fff

def z215 : W := mkw 0x6000024496dbf6f8 0x0c00004892db7edf 0xe00000007ffffff8 0x9c0000000fffffff

def z216 : W := mkw 0x200000cd004100d0 0x04000019a008201a 0x000009dc000001c0 0x0000013b80000038

def z217 : W := mkw 0x025380000492c001 0x404a700000925800 0x000180000000e000 0x0000300000001c00

def z218 : W := mkw 0x1808582060080b20 0x03010b040c010164 0xb838782060381ffe 0xf7070f040c0703ff

def z219 : W := mkw 0xc0000204f63dbf78 0x180000409ec7b7ef 0xe00000007e3ffff8 0x9c0000000fc7ffff

def z220 : W := mkw 0x9ca44954696509d0 0xb394892a8d2ca13a 0x08c609dc21c701c0 0x0118c13b8438e038

def z221 : W := mkw 0x1d806d0069000000 0x03b00da00d200000 0xdfc07fc07fc00007 0xbbf80ff80ff80000

def z222 : W := mkw 0x1fbd7d326d348003 0x63f7afa64da69000 0x973870004e380002 0x12e70e0009c70000

def z223 : W := mkw 0x000000000d92c001 0x0000000001b25800 0x400000001fc0e000 0x0800000003f81c00

def z224 : W := mkw 0x802c1030002c0220 0x3005820600058044 0x0038000000380000 0x0007000000070000

def z225 : W := mkw 0x1c80000000000000 0x0390000000000000 0x1fc0000000000007 0x03f8000000000000

def z226 : W := mkw 0x1ffffdbb69000002 0x63ffffb76d200000 0xdfffffffffc00007 0xfbfffffffff80000

def z227 : W := mkw 0x1800480060000900 0x030009000c000120 0x9000700040000e02 0x12000e00080001c0

def z228 : W := mkw 0x1eb500006d348001 0x43d6a0000da69000 0xdff800007ff80007 0x9bff00000fff0000

def z229 : W := mkw 0x1ce6800069a64001 0x439cd0000d34c800 0xdfc600007fc70007 0x9bf8c0000ff8e000

def z230 : W := mkw 0x1fffb42200000000 0x43fff68440000000 0x1ffff62380000007 0x63fffec470000000

def z231 : W := mkw 0x1824000000000000 0x0304800000000000 0x183e000000000006 0x4307c00000000000

def z232 : W := mkw 0x1ffffd326db6c003 0x63ffffa64db6d800 0xfffff0007fffe007 0xdffffe000ffffc00

def z233 : W := mkw 0x0311240200000000 0x0062248040000000 0x0701860380000001 0x00e030c070000000

def z234 : W := mkw 0x1ff7ed006db6c001 0x43fefda00db6d800 0xffffffc07fffe007 0xfffffff80ffffc00

def z235 : W := mkw 0x5fffb6229618b628 0x4bfff6c452c316c5 0xfffff623de38fe3f 0xfffffec47bc71fc7

def z236 : W := mkw 0x214affff90c370da 0x24295ffff2186e1b 0x68c7ffffb1c7f1fd 0xed18fffff638fe3f

def z237 : W := mkw 0xd82c5a34f63dbf78 0x3b058b469ec7b7ef 0xf83e783c7e3ffffe 0xff07cf078fc7ffff

def z238 : W := mkw 0x0000000000000000 0x0000000000000000 0x0001862380000005 0x600030c470000000

def z239 : W := mkw 0x27d3a7cf90c370da 0x44fa74f9f2186e1b 0x6fc78fffb1c7f1fd 0xedf8f1fff638fe3f

def z240 : W := mkw 0x1c80000069000000 0x039000000d200000 0x970000004e000002 0x12e0000009c00000

def z241 : W := mkw 0x2142a6cd92c374d8 0x042854d9b2586e9b 0xffc7ffffffc7ffff 0xfff8fffffff8ffff

def z242 : W := mkw 0x0211000004108000 0x0042200000821000 0x470180001e00e001 0x08e0300003c01c00

def z243 : W := mkw 0x1dc2efc97b401d80 0x83b85df92f6803b0 0xdfc7ffffffc01fc7 0xfbf8fffffff803f8

def z244 : W := mkw 0x80081024602d0b70 0x100102048c05a16e 0xb0387020603f1ffe 0xf6070e040c07e3ff

def z245 : W := mkw 0x0319342200000000 0x0063268440000000 0x1739f62380000007 0x62e73ec470000000

def z246 : W := mkw 0x1fd3efcb7b401d82 0xc3fa7df96f6803b0 0xdfc1ffc3ffc01fc7 0xbbf83ff87ff803f8

def z247 : W := mkw 0x000002407ff6dd81 0x800000480ffedbb0 0xe00000007fffffc0 0x9c0000000ffffff8

def z248 : W := mkw 0x431126029610b408 0x086224c052c21681 0x670186239e00f03d 0xece030c473c01e07

def z249 : W := mkw 0x1ffffdbb0d92c003 0x63ffffb761b25800 0x5fffffff9fc0e007 0x6bfffffff3f81c00

def z250 : W := mkw 0x0008583000000000 0x20010b0600000000 0x0000783c00000000 0x20000f0780000000

def z251 : W := mkw 0x0319362290003008 0x006326c452000601 0x7739f6239000f03f 0xeee73ec472001e07

def z252 : W := mkw 0xfb7ffefff6fffff8 0x3f6fffdffedfffff 0xffffffffffffffff 0xffffffffffffffff

def z253 : W := mkw 0x0000024010401080 0x0000004802080210 0x40c007c011c00001 0x081800f802380000

def z254 : W := mkw 0x40000240ff58bfa8 0x880000481feb17f5 0xe00000007ff8fff8 0x9c0000000fff1fff

def z255 : W := mkw 0x98004804602d0b70 0x130009008c05a16e 0xb8007800603f1ffe 0xb7000f000c07e3ff

def z256 : W := mkw 0x431936229618b628 0x086326c452c316c5 0x4701f6239e00fe39 0x28e03ec473c01fc7

def z257 : W := mkw 0x98240004602d0b70 0x130480008c05a16e 0xb83e0000603f1ffe 0xd707c0000c07e3ff

def z258 : W := mkw 0x435bb6ab9618b628 0x086b76d572c316c5 0xffffffffde38fe3f 0xfffffffffbc71fc7

def z259 : W := mkw 0x80000000602c0b20 0x100000000c058164 0x8000000040380e00 0x10000000080701c0

def z260 : W := mkw 0x182c583000000000 0x23058b0600000000 0x183e783c00000006 0x6307cf0780000000

def z261 : W := mkw 0x1eff90bb6db6c003 0x63dff2176db6d800 0xffff803fffffe007 0xdffff007fffffc00

def z262 : W := mkw 0x023d103200000002 0x6047a20640000000 0x0038000000000000 0x0007000000000000

def z263 : W := mkw 0x1fbd7d3200000002 0x63f7afa640000000 0x1ff87fc000000007 0x23ff0ff800000000

def z264 : W := mkw 0x5fbd34226f3c8621 0x4bf7a6844de790c4 0x973870004e380e02 0x12e70e0009c701c0

def z265 : W := mkw 0x021102009410b008 0x0042204012821601 0xf7398623de38f03f 0xfee730c47bc71e07

def z266 : W := mkw 0x9b3d7c36602d0b70 0x3367af86cc05a16e 0xbf3ffe3fe03f1fff 0xf7e7ffc7fc07e3ff

def z267 : W := mkw 0x204280cd00c340d0 0x04085019a018681a 0x08c78fffa1c701c5 0x6118f1fff438e038

def z268 : W := mkw 0x1dc2ed8900000000 0x03b85db120000000 0x1fc7ffff80000007 0x63f8fffff0000000

def z269 : W := mkw 0x802c1034002d0270 0x300582068005a04e 0x283e083c203f11fc 0xe507c1078407e23f

def z270 : W := mkw 0x1ffffdbb69a64003 0x63ffffb76d34c800 0x1fffffffa1c70007 0x63fffffff438e000

def z271 : W := mkw 0x07dbfdbb00000002 0x60fb7fb760000000 0x07c1ffff80000001 0x20f83ffff0000000

def z272 : W := mkw 0x0000020090003008 0x0000004012000601 0x600000001000f038 0x8c00000002001e07

def z273 : W := mkw 0x3d806fcdfb413dd8 0x87b00df9bf6827bb 0xdfc07fffffc01fff 0xbbf80ffffff803ff

def z274 : W := mkw 0x04c2800009824001 0x4098500001304800 0x00c0000001c00000 0x0018000000380000

def z275 : W := mkw 0x5fffffbb9208362a 0x6bfffff7724106c5 0x1fffffff80001e3f 0x63fffffff00003c7

def z276 : W := mkw 0x0000004069400980 0x800000080d280130 0x0000000021c001c0 0x0000000004380038

def z277 : W := mkw 0x204282cdfdf7f0d9 0x04085059bfbefe1b 0xe8c78ffffffff1fd 0xfd18f1fffffffe3f

def z278 : W := mkw 0x0000000000000000 0x0000000000000000 0xd70000005e000007 0x9ae000000bc00000

def z279 : W := mkw 0x21006fcd92413dd8 0x84200df9b24827bb 0x00007fff80001ff8 0x20000ffff00003ff

def z280 : W := mkw 0x200002cd90c370d8 0x04000059b2186e1b 0x60000fffb1c7f1f8 0xac0001fff638fe3f

def z281 : W := mkw 0x0000024012401d80 0x80000048024803b0 0x0000000000001fc0 0x00000000000003f8

def z282 : W := mkw 0x1ffffdbf00010052 0x63ffffb7e000200a 0x3fffffffa00711ff 0xe7fffffff400e23f

def z283 : W := mkw 0x19006e0072001d00 0x03200dc00e4003a0 0xdf007e007e001fc7 0xbbe00fc00fc003f8

def z284 : W := mkw 0x1c80490069000900 0x839009200d200120 0x0000000000000000 0x0000000000000000

def z285 : W := mkw 0x3ef7808dedb7e059 0x47def011bdb6fc0b 0xffff803fffffe03f 0xdffff007fffffc07

def z286 : W := mkw 0x800002447b6d1ff0 0x900000488f6da3fe 0xe00000007fff1ff8 0x9c0000000fffe3ff

def z287 : W := mkw 0x8008583000080b20 0x30010b0600010164 0x0000700000000e00 0x00000e00000001c0

def z288 : W := mkw 0x1824481000000000 0x2304890200000000 0x0806081c00000000 0x0100c10380000000

def z289 : W := mkw 0x186ed8b900000000 0x230ddb1720000000 0x18ffffff80000007 0x631ffffff0000000

def z290 : W := mkw 0xc23d1036843da278 0x3847a206d087b44f 0x203f803f803fe038 0x4407f007f007fc07

def z291 : W := mkw 0x0042800000824000 0x0008500000104800 0x200780000007e000 0x4400f0000000fc00

def z292 : W := mkw 0x0000004000400080 0x0000000800080010 0x08c009c021c001c0 0x0118013804380038

def z293 : W := mkw 0x2042824490c370d8 0x0408504892186e1b 0x68c7800031c7f1fd 0xcd18f0000638fe3f

def z294 : W := mkw 0x204282cdfbc37dd8 0x84085059bf786fbb 0xe8c78fffffc7fffd 0xfd18f1fffff8ffff

def z295 : W := mkw 0x2277808d84b7e059 0x444ef011b096fc0b 0x203f803f803fe038 0x4407f007f007fc07

def z296 : W := mkw 0x01006f4012401d80 0x80200de8024803b0 0xd7007fc05e001fc7 0xbae00ff80bc003f8

def z297 : W := mkw 0x1da46f407b641d80 0x83b48de80f6c83b0 0xfffe7fc07fff1fc7 0xffffcff80fffe3f8

def z298 : W := mkw 0x0008102000000000 0x0001020400000000 0x1038702000000006 0x62070e0400000000

def z299 : W := mkw 0x1c80490000000000 0x0390092000000000 0x08c009c000000000 0x0118013800000000

def z300 : W := mkw 0x9a7fd8bf602d0b72 0x734ffb17ec05a16e 0xb83ff83fe03f1ffe 0xf707ff07fc07e3ff

def z301 : W := mkw 0x986ed83460af4b70 0x330ddb068c15e96e 0xf8fff83c71ffffff 0xff1fff078e3fffff

def z302 : W := mkw 0x5fbd3622ff3cb629 0x4bf7a6c45fe796c5 0xf739f623de38fe3f 0xfee73ec47bc71fc7

def z303 : W := mkw 0x204280cd00c340d0 0x04085019a018681a 0x68c789dc31c7e1c5 0xcd18f13b8638fc38

def z304 : W := mkw 0x1ca4491000000002 0x6394892200000000 0x0000000000000000 0x0000000000000000

def z305 : W := mkw 0x2000024490c370d8 0x0400004892186e1b 0x6806083c31c7f1fc 0xed00c1078638fe3f

def z306 : W := mkw 0x204282cd90c370d8 0x04085059b2186e1b 0x20078fff8007f1f8 0x6400f1fff000fe3f

def z307 : W := mkw 0x0000024010401080 0x0000004802080210 0x00000fc0000011c0 0x200001f800000238

def z308 : W := mkw 0x437fb62296bef629 0x486ff6c452d7dec5 0xf73ff623de3ffe3f 0xfee7fec47bc7ffc7

def z309 : W := mkw 0x0108362012081620 0x002106c4024102c4 0xf73876205e381e3f 0xfee70ec40bc703c7

def z310 : W := mkw 0x000002407b401d80 0x800000480f6803b0 0xc8c00fc07fc01fc5 0xb91801f80ff803f8

def z311 : W := mkw 0x225382cd94d3f0d8 0x044a7059b29a7e1b 0xffff8ffffffff1ff 0xfffff1fffffffe3f

def z312 : W := mkw 0x4319342206188620 0x0863268440c310c4 0x9739f623ce380e07 0x72e73ec479c701c0

def z313 : W := mkw 0x0000499900000002 0x2000093320000000 0x000009dc00000000 0x0000013b80000000

def z314 : W := mkw 0x3cc282cdf9c370d8 0x07985059bf386e1b 0xffc78fffffc7f1ff 0xfff8f1fffff8fe3f

def z315 : W := mkw 0x5f993622ff18b628 0x0bf326c45fe316c5 0xfff9f623fff8fe3f 0xffff3ec47fff1fc7

def z316 : W := mkw 0x0000020012001400 0x0000004002400280 0xc00000005e001e00 0x980000000bc003c0

def z317 : W := mkw 0x06d3800000000000 0x40da700000000000 0x07c1800000000001 0x00f8300000000000

def z318 : W := mkw 0x000000006d348001 0x000000000da69000 0x800000004e380000 0x1000000009c70000

def z319 : W := mkw 0x0008102000080220 0x0001020400010044 0x9038700040380e02 0x12070e00080701c0

def z320 : W := mkw 0x1ef7c9406df6c981 0xc3def9280dbed930 0xffff89c07fffe1c7 0xdffff1380ffffc38

def z321 : W := mkw 0x204282cd90c370d8 0x04085059b2186e1b 0x40c18fff91c0f1f9 0x281831fff2381e3f

def z322 : W := mkw 0x0480000009000000 0x0090000001200000 0x47c000001fc00001 0x08f8000003f80000

def z323 : W := mkw 0x027f90bb04b6c003 0x604ff2176096d800 0x203f803f803fe000 0x4407f007f007fc00

def z324 : W := mkw 0x992c7dbf602d0b72 0x33258fb7ec05a16e 0xb83e7fffe03f1ffe 0xf707cffffc07e3ff

def z325 : W := mkw 0x435bb622969af628 0x086b76c452d35ec5 0xfffff623fffffe3f 0xfffffec47fffffc7

def z326 : W := mkw 0x0000000000000000 0x0000000000000000 0xb038000040380006 0xd607000008070000

def z327 : W := mkw 0x41087f6292483fa8 0x88210fec524907f5 0x00007fe380001ff8 0x20000ffc700003ff

def z328 : W := mkw 0x021100006db6c001 0x004220000db6d800 0xf73980007fffe007 0xdee730000ffffc00

def z329 : W := mkw 0x604282cd96dbf6f8 0x0c085059b2db7edf 0xe8c78ffffffffffd 0xfd18f1ffffffffff

def z330 : W := mkw 0x80000004002d0270 0x100000008005a04e 0x20000000003f0038 0x040000000007e007

def z331 : W := mkw 0x1fbd7f727b401d82 0xe3f7afee4f6803b0 0xdff87fc07fc01fc7 0xbbff0ff80ff803f8

def z332 : W := mkw 0x0000000000000000 0x0000000000000000 0x2806000020070004 0xc500c0000400e000

def z333 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0x983e781c603f0fc2 0x1307cf038c07e1f8

def z334 : W := mkw 0x204280c900c24080 0x0408501920184810 0x00c001c001c00000 0x0018003800380000

def z335 : W := mkw 0x431936229618b628 0x086326c452c316c5 0x2039f6238038fe38 0x64073ec470071fc7

def z336 : W := mkw 0x427f902284bee229 0x484ff2045097dc45 0x203f8023803fe038 0x4407f0047007fc07

def z337 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0xb73f80004e3fe002 0x56e7f00009c7fc00

def z338 : W := mkw 0x4000000006188620 0x0800000000c310c4 0x800000004e380e00 0x1000000009c701c0

def z339 : W := mkw 0xa06e92fd90ef72f8 0x340dd25fb21dee5f 0x68ff8fffb1fff1fd 0xed1ff1fff63ffe3f

def z340 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z341 : W := mkw 0x9dac7f707b6c1fa0 0xb3b58fee0f6d83f4 0xdff87fc07ff81fc7 0xbbff0ff80fff03f8

def z342 : W := mkw 0x0000480000000900 0x0000090000000120 0x0000780000001fc0 0x20000f00000003f8

def z343 : W := mkw 0x1ffffdbb6d348003 0x63ffffb76da69000 0x9fffffffce380007 0x73fffffff9c70000

def z344 : W := mkw 0x631936ef9659b6f8 0x0c6326ddf2cb36df 0xf739ffffde38ffff 0xfee73ffffbc71fff

def z345 : W := mkw 0x625b90af849be278 0x0c4b7215f0937c4f 0x203f803f803fe038 0x4407f007f007fc07

def z346 : W := mkw 0x5ffffffbff58bfaa 0xebffffff7feb17f5 0xfffffffffff8ffff 0xffffffffffff1fff

def z347 : W := mkw 0x0000020490013058 0x000000409200260b 0x68078e3fb007f1fd 0xed00f1c7f600fe3f

def z348 : W := mkw 0x5f997f229618b628 0x0bf32fe452c316c5 0xfff9ffe3de38fe3f 0xffff3ffc7bc71fc7

def z349 : W := mkw 0x3cc2c9cd69c349d0 0x87985939ad38693a 0x08c609dc21c701c0 0x0118c13b8438e038

def z350 : W := mkw 0x9ffffdbf002d0272 0x73ffffb7e005a04e 0x3fffffff803f003f 0x67fffffff007e007

def z351 : W := mkw 0x1fb56f407f749d81 0xc3f6ade80fee93b0 0xdff87fc07ff81fc7 0xbbff0ff80fff03f8

def z352 : W := mkw 0x0000000004b6c001 0x000000000096d800 0x20000000003fe000 0x040000000007fc00

def z353 : W := mkw 0x4319342206188620 0x0863268440c310c4 0xb73870204e381e3e 0xf6e70e0409c703c7

def z354 : W := mkw 0x2042828d90837058 0x04085051b2106e0b 0x6007863f9007f03d 0xec00f0c7f200fe07

def z355 : W := mkw 0x421100028410a008 0x0842200050821401 0x000180038000e000 0x0000300070001c00

def z356 : W := mkw 0x614ab6ef92cb76f8 0x0c2956ddf2596edf 0x68c7ffffb1c7fffd 0xed18fffff638ffff

def z357 : W := mkw 0x1d806d006b000d00 0x83b00da00d6001a0 0x9fc07fc04e000e07 0x33f80ff809c001c0

def z358 : W := mkw 0xdb3d7c36663d8f70 0x3b67af86ccc7b1ee 0xbf3e783c6e3f1ffe 0xf7e7cf078dc7e3ff

def z359 : W := mkw 0x027f90bb00000002 0x604ff21760000000 0x08ff8fff80000005 0x611ff1fff0000000

def z360 : W := mkw 0x0100240002000400 0x0020048000400080 0x970070004e000e02 0x12e00e0009c001c0

def z361 : W := mkw 0x8008583400090b70 0x30010b068001216e 0x2806783c20071ffc 0xe500cf078400e3ff

def z362 : W := mkw 0x3dc2efcd90c370d8 0x07b85df9b2186e1b 0x7fc7ffffb1c7f1ff 0xeff8fffff638fe3f

def z363 : W := mkw 0x0100274012401480 0x802004e802480290 0x000007c000000000 0x000000f800000000

def z364 : W := mkw 0x1ff7a7407ff6d481 0xc3fef4e80ffeda90 0xffff87c07fffe007 0xdffff0f80ffffc00

def z365 : W := mkw 0x26d382c99dd2f089 0x44da705933ba5e11 0x47c187c39fc0e001 0x08f830f873f81c00

def z366 : W := mkw 0x0100264012401480 0x002004c802480290 0xdfc07fc07fc01fc7 0xbbf80ff80ff803f8

def z367 : W := mkw 0x035bb4ab00000000 0x006b769560000000 0x1fffffff80000007 0x63fffffff0000000

def z368 : W := mkw 0x0319342204108000 0x0063268440821000 0xf739f623de38e007 0xfee73ec47bc71c00

def z369 : W := mkw 0x4319362292083628 0x086326c4524106c5 0x1739f62380001e3f 0x62e73ec4700003c7

def z370 : W := mkw 0x9cac5834692d0b70 0x33958b068d25a16e 0xfffe783c7fff1fff 0xffffcf078fffe3ff

def z371 : W := mkw 0x0235000004348001 0x4046a00000869000 0x0038000000380000 0x0007000000070000

def z372 : W := mkw 0x9dac7d34602d0b70 0x33b58fa68c05a16e 0xbffe7ffc603f1fff 0xf7ffcfff8c07e3ff

def z373 : W := mkw 0xbdeefffdfbef7ff8 0xb7bddfffbf7defff 0xffffffffffffffff 0xffffffffffffffff

def z374 : W := mkw 0x0000000400010050 0x000000008000200a 0x2006003c00070038 0x4400c0078000e007

def z375 : W := mkw 0x9ef7c8146db7c951 0x73def9028db6f92a 0xffff881c7fffe1c7 0xdffff1038ffffc38

def z376 : W := mkw 0x000002401b401480 0x8000004803680290 0x400000001fc00000 0x0800000003f80000

def z377 : W := mkw 0x421102009618b628 0x0842204012c316c5 0xf73980005e38fe3f 0xdee730000bc71fc7

def z378 : W := mkw 0x182c1020602c0220 0x030582040c058044 0xb83e7020603f1e3e 0xf707ce040c07e3c7

def z379 : W := mkw 0x0000024010401080 0x0000004802080210 0x4000000031c011c0 0x8800000006380238

def z380 : W := mkw 0x5ffffdbb8418a22a 0x6bffffb770831445 0x3fffffff8038e03f 0x67fffffff0071c07

def z381 : W := mkw 0x431936229618b628 0x086326c452c316c5 0x97387623ce381e3a 0x32e70ec479c703c7

def z382 : W := mkw 0x1dac7f707b401d80 0xa3b58fee0f6803b0 0xdffe7ffc7fc01fc7 0xfbffcfff8ff803f8

def z383 : W := mkw 0x431936229610b408 0x086326c452c21681 0x5739f6239e00e007 0x6ae73ec473c01c00

def z384 : W := mkw 0x1866800060a64000 0x030cd0000c14c800 0xf8ff800071ffe007 0xdf1ff0000e3ffc00

def z385 : W := mkw 0x0311260016109400 0x006224c002c21280 0xf739f6005e38fe07 0xfee73ec00bc71fc0

def z386 : W := mkw 0xbffffffff0ef7bfa 0x77fffffffe1def7f 0xfffffffff1ffffff 0xfffffffffe3fffff

def z387 : W := mkw 0x47dbb7ab9618b62a 0x48fb76f572c316c5 0xf7f9f7e3de38fe3f 0xfeff3efc7bc71fc7

def z388 : W := mkw 0x9d806f447b6d1ff0 0x93b00de88f6da3fe 0xffc07fc07fff1fff 0xbff80ff80fffe3ff

def z389 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x1ffe79dc00000002 0x03ffcf3b80000000

def z390 : W := mkw 0x3ce6c9dd00c340d2 0x679cd93ba018681a 0x08c609dc21c701c0 0x0118c13b8438e038

def z391 : W := mkw 0x9ebd58306d3c8b21 0x73d7ab060da79164 0x973870004e380e02 0x12e70e0009c701c0

def z392 : W := mkw 0x8000000460250950 0x100000008c04a12a 0x00000000200701c0 0x000000000400e038

def z393 : W := mkw 0x0042800000824000 0x0008500000104800 0x08c6000021c70000 0x0118c0000438e000

def z394 : W := mkw 0x1fbd7d3200000002 0x63f7afa640000000 0x1f3e783c00000006 0x63e7cf0780000000

def z395 : W := mkw 0x037ffdbb00000002 0x606fffb760000000 0x003fffff80000000 0x6007fffff0000000

def z396 : W := mkw 0x0042808900000000 0x0008501120000000 0x0007803f80000000 0x4000f007f0000000

def z397 : W := mkw 0x1e9100006d108000 0x03d220000da21000 0xfff980007ff8e007 0xdfff30000fff1c00

def z398 : W := mkw 0x6319366696dbf6f8 0x0c6326ccd2db7edf 0xf739f623ffffffff 0xfee73ec47fffffff

def z399 : W := mkw 0x421912229618b628 0x0843224452c316c5 0xe0398023de38fe38 0xdc0730047bc71fc7

def z400 : W := mkw 0x3ffffffffbc37dda 0xe7ffffffff786fbb 0xffffffffffc7ffff 0xfffffffffff8ffff

def z401 : W := mkw 0x992c7e34722d1f70 0x33258fc68e45a3ee 0xff3e7e3c7e3f1fff 0xffe7cfc78fc7e3ff

def z402 : W := mkw 0x204282cd10c350d0 0x04085059a2186a1a 0x48c60fdc31c711c5 0xa918c1fb8638e238

def z403 : W := mkw 0x9eff90346dbfc271 0x73dff2068db7f84e 0xffff803c7fffe03f 0xdffff0078ffffc07

def z404 : W := mkw 0x0000000000000000 0x0000000000000000 0x0806083c00000004 0x6100c10780000000

def z405 : W := mkw 0x9ceed9bd602d0b72 0x739ddb37ac05a16e 0xb8fe79fc603f1ffe 0xf71fcf3f8c07e3ff

def z406 : W := mkw 0x0042808900000000 0x0008501120000000 0x00c187c380000001 0x001830f870000000

def z407 : W := mkw 0x400002009618b628 0x0800004012c316c5 0xe0018623de38fe3d 0xfc0030c47bc71fc7

def z408 : W := mkw 0x01006d0002000d00 0x80200da0004001a0 0x0000700000000e00 0x00000e00000001c0

def z409 : W := mkw 0x0000000000000000 0x0000000000000000 0x08c00fc000000005 0x211801f800000000

def z410 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0x08c07fc021c01fc0 0x21180ff8043803f8

def z411 : W := mkw 0x1ef780006d348001 0x43def0000da69000 0x9fff80004e380007 0x53fff00009c70000

def z412 : W := mkw 0x5f997f22ff18bf28 0x8bf32fe45fe317e5 0xf739f623de38fe3f 0xfee73ec47bc71fc7

def z413 : W := mkw 0x0042800400834050 0x000850008010680a 0x68c7883c31c7f1fd 0xed18f1078638fe3f

def z414 : W := mkw 0x1c8002407b401d80 0x839000480f6803b0 0xdfc000007fc01fc7 0x9bf800000ff803f8

def z415 : W := mkw 0x058025000b000400 0x80b004a001600080 0x070000000e000000 0x00e0000001c00000

def z416 : W := mkw 0x2042808980826008 0x0408501130104c01 0x000180038000e000 0x0000300070001c00

def z417 : W := mkw 0x43193662ff58bfa8 0x886326cc5feb17f5 0xf739f623fff8ffff 0xfee73ec47fff1fff

def z418 : W := mkw 0x0042800000000000 0x0008500000000000 0x08c7800000000005 0x4118f00000000000

def z419 : W := mkw 0x1de6ed9900000002 0x63bcddb320000000 0x1fc67fdc00000007 0x23f8cffb80000000

def z420 : W := mkw 0x9ce6c81469a74951 0x739cd9028d34e92a 0x08c6081c21c701c0 0x0118c1038438e038

def z421 : W := mkw 0x1eff90206dbec221 0x43dff2040db7d844 0xfffff0207ffffe3f 0xfffffe040fffffc7

def z422 : W := mkw 0x1effd9bb00000002 0x63dffb3760000000 0x08ff89ff80000000 0x411ff13ff0000000

def z423 : W := mkw 0x982c5830602c0b20 0x33058b060c058164 0x983e783c40380e06 0x7307cf07880701c0

def z424 : W := mkw 0x01087d3200000002 0x20210fa640000000 0x0000700000000000 0x00000e0000000000

def z425 : W := mkw 0x0319342200080220 0x0063268440010044 0xb739f623c0381e3f 0xf6e73ec4780703c7

def z426 : W := mkw 0x9da46f547b651dd0 0xb3b48dea8f6ca3ba 0xdfc67fdc7fc71fc7 0xbbf8cffb8ff8e3f8

def z427 : W := mkw 0x992c7f74726d1ff0 0xb3258fee8e4da3fe 0xb83e7ffc603f1ffe 0xf707cfff8c07e3ff

def z428 : W := mkw 0x1fbd7d326b000d02 0xe3f7afa64d6001a0 0x973870004e000e02 0x12e70e0009c001c0

def z429 : W := mkw 0x982c5a74706d1bf0 0x33058b4e8e0da37e 0xf8fe7ffc71ff1fff 0xff1fcfff8e3fe3ff

def z430 : W := mkw 0x0277800004b6c001 0x404ef0000096d800 0xf73f80005e3fe007 0xdee7f0000bc7fc00

def z431 : W := mkw 0x80085834602d0b70 0x30010b068c05a16e 0xa000783c603f1ff8 0xb4000f078c07e3ff

def z432 : W := mkw 0x200002cd904130d8 0x04000059b208261b 0x28060fffa00711fc 0xe500c1fff400e23f

def z433 : W := mkw 0x3ce6cbdd90c370da 0x679cd97bb2186e1b 0x68c78fffb1c7f1fd 0xed18f1fff638fe3f

def z434 : W := mkw 0x2000000480836058 0x0400000090106c0b 0x200000000007e038 0x040000000000fc07

def z435 : W := mkw 0x0000000069a64001 0x000000000d34c800 0x0000000021c70000 0x000000000438e000

def z436 : W := mkw 0x1ef7808900000000 0x43def01120000000 0x1fff8fff80000007 0x63fff1fff0000000

def z437 : W := mkw 0x0219102004188220 0x0043220400831044 0xf739f0205e38fe3f 0xfee73e040bc71fc7

def z438 : W := mkw 0x18004a4070401980 0x030009480e080330 0xd8c07fc071c01fc7 0xbb180ff80e3803f8

def z439 : W := mkw 0x1d887f607b481fa0 0x83b10fec0f6903f4 0xfff87fe07ff81fff 0xffff0ffc0fff03ff

def z440 : W := mkw 0x43197f629658bfa8 0x88632fec52cb17f5 0xf739ffe3de38ffff 0xfee73ffc7bc71fff

def z441 : W := mkw 0x204282cd90c370d8 0x04085059b2186e1b 0x60c187c3b1c7f1f9 0x8c1830f87638fe3f

def z442 : W := mkw 0x5ffffdbb06188622 0x6bffffb760c310c4 0x9fffffffce380e07 0x73fffffff9c701c0

def z443 : W := mkw 0x1ef780046db7c051 0x43def0008db6f80a 0xffff883c7ffff1ff 0xfffff1078ffffe3f

def z444 : W := mkw 0x1ffffd3200000002 0x63ffffa640000000 0x1ffff00000000007 0x43fffe0000000000

def z445 : W := mkw 0x9ffffdbb602c0b22 0x73ffffb76c058164 0x9fffffffc0380e07 0x73fffffff80701c0

def z446 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0x4fc780003fc7e001 0x09f8f00007f8fc00

def z447 : W := mkw 0x1ff7ed0000000000 0x43fefda000000000 0x1fffffc000000007 0x63fffff800000000

def z448 : W := mkw 0x1fb56d006f348d01 0xc3f6ada00de691a0 0x973870004e380e02 0x12e70e0009c701c0

def z449 : W := mkw 0x1ffffffb12401d82 0xe3ffffff624803b0 0x1fffffff80001fc7 0x63fffffff00003f8

def z450 : W := mkw 0x200002cd904130d8 0x04000059b208261b 0x48c00fffb1c011fd 0xa91801fff638023f

def z451 : W := mkw 0x3ef78244fdf7f0d9 0x47def0489fbefe1b 0xffff80007ffff1ff 0xdffff0000ffffe3f

def z452 : W := mkw 0x1ce6800069a64001 0x439cd0000d34c800 0x68c7800031c7e005 0xcd18f0000638fc00

def z453 : W := mkw 0x1ce6c94069e64981 0xc39cd9280d3cc930 0x08c609c021c701c0 0x0118c1380438e038

def z454 : W := mkw 0x982c58346dbfcb71 0x33058b068db7f96e 0xf83e783c7ffffffe 0xff07cf078fffffff

def z455 : W := mkw 0x07dbb5ab00000002 0x40fb76b560000000 0x17f9f7e380000007 0x62ff3efc70000000

def z456 : W := mkw 0x1dac7d3000000000 0x23b58fa600000000 0x1ffe7ffc00000007 0x63ffcfff80000000

def z457 : W := mkw 0x1de6ef407be65d81 0xc3bcdde80f7ccbb0 0xdfc67fc07fc71fc7 0xbbf8cff80ff8e3f8

def z458 : W := mkw 0x3ef782c9fdf6f089 0x47def0593fbede11 0xffff87c3ffffe007 0xdffff0f87ffffc00

def z459 : W := mkw 0x479937629f58b6a8 0x88f326ec53eb16d5 0xf7f9f7e3dff8fe3f 0xfeff3efc7bff1fc7

def z460 : W := mkw 0x1c80024079401080 0x039000480f280210 0xdfc00fc07fc011c7 0xbbf801f80ff80238

def z461 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0xd70070007fc01fc2 0x9ae00e000ff803f8

def z462 : W := mkw 0x9fbd7d36602d0b72 0x73f7afa6cc05a16e 0xbf3e783c603f1ffe 0xf7e7cf078c07e3ff

def z463 : W := mkw 0x1ce680006db6c001 0x439cd0000db6d800 0xe8c600007fffe000 0x9d18c0000ffffc00

def z464 : W := mkw 0x204282cd904130d8 0x04085059b208261b 0x08c78fff800011fd 0x6118f1fff000023f

def z465 : W := mkw 0x1ff7ed006fb6cd01 0xc3fefda00df6d9a0 0xfffff0007fffee07 0xdffffe000ffffdc0

def z466 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0x283e083c203f01f8 0x4507c1078407e03f

def z467 : W := mkw 0x1d806f407ff6dd81 0x83b00de80ffedbb0 0xffc07fc07fffffc7 0xbff80ff80ffffff8

def z468 : W := mkw 0x386682cdf0e770d8 0x070cd059be1cee1b 0xf8ff8ffff1fff1ff 0xff1ff1fffe3ffe3f

def z469 : W := mkw 0x982c5834002d0270 0x33058b068005a04e 0x383e783c003f003e 0x6707cf078007e007

def z470 : W := mkw 0x0000000080002008 0x0000000010000401 0x200180238000e038 0x4400300470001c07

def z471 : W := mkw 0x0000000400010050 0x000000008000200a 0x20000000200711f8 0x840000000400e23f

def z472 : W := mkw 0x827f90bf002d0272 0x704ff217e005a04e 0x203f803f803f0038 0x4407f007f007e007

def z473 : W := mkw 0xa04282cdf0ef7bf8 0x14085059be1def7f 0xe8c78ffff1fffffd 0xfd18f1fffe3fffff

def z474 : W := mkw 0x1824000460250050 0x030480008c04a00a 0xb83e083c603f11fe 0xf707c1078c07e23f

def z475 : W := mkw 0x204282cd90c370d8 0x04085059b2186e1b 0x48c78fdfb1c7e1c1 0x0918f1fbf638fc38

def z476 : W := mkw 0x1eb5000000000000 0x43d6a00000000000 0x1738000000000002 0x02e7000000000000

def z477 : W := mkw 0x0108342200000000 0x0021068440000000 0x0000762380000000 0x20000ec470000000

def z478 : W := mkw 0x5b3d7e329618b628 0x2b67afc652c316c5 0xff3ffe3fde38fe3f 0xffe7ffc7fbc71fc7

def z479 : W := mkw 0x0277800000000000 0x404ef00000000000 0x003f800000000000 0x4007f00000000000

def z480 : W := mkw 0x1d887dbb00000002 0x23b10fb760000000 0x1fc07fff80000007 0x23f80ffff0000000

def z481 : W := mkw 0x41087fbb9208362a 0x28210ff7724106c5 0x00007fff80001e38 0x20000ffff00003c7

def z482 : W := mkw 0x182c583000080220 0x23058b0600010044 0xb83e783c40381e3e 0xf707cf07880703c7

def z483 : W := mkw 0x1d806d0060000900 0x03b00da00c000120 0x9fc07fc060001fc7 0xb3f80ff80c0003f8

def z484 : W := mkw 0xb866c8dd60e749d0 0x370cd91bac1ce93a 0x08c609dc21c701c0 0x0118c13b8438e038

def z485 : W := mkw 0x1eff90bb00000002 0x63dff21760000000 0x1fff803f80000007 0x43fff007f0000000

def z486 : W := mkw 0x982c1034602d0270 0x330582068c05a04e 0xb83e003c603f003e 0xd707c0078c07e007

def z487 : W := mkw 0x235bb6ef90c370d8 0x046b76ddf2186e1b 0x7fffffffb1c7f1ff 0xeffffffff638fe3f

def z488 : W := mkw 0x1ef782407df6d081 0x43def0480fbeda10 0xffff8fc07ffff1c7 0xfffff1f80ffffe38

def z489 : W := mkw 0xb86ed8bde0af6b78 0x370ddb17bc15ed6f 0xb83ff83fe03ffffe 0xf707ff07fc07ffff

def z490 : W := mkw 0x9cac5974696d0bf0 0xb3958b2e8d2da17e 0xb8fe79fc61ff1ffe 0xf71fcf3f8c3fe3ff

def z491 : W := mkw 0x421910228418a228 0x0843220450831445 0xb039f023c038fe3e 0xf6073e0478071fc7

def z492 : W := mkw 0x1c80480069000900 0x039009000d200120 0xdfc078007fc01fc7 0xbbf80f000ff803f8

def z493 : W := mkw 0x3d806f44fbc37dd8 0x87b00de89f786fbb 0xffc07fc07fc7ffff 0xbff80ff80ff8ffff

def z494 : W := mkw 0x610836ef924936f8 0x0c2106ddf24926df 0x00007fff80001ff8 0x20000ffff00003ff

def z495 : W := mkw 0x80000004602d0b70 0x100000008c05a16e 0xa806083c603f1ffc 0xf500c1078c07e3ff

def z496 : W := mkw 0xc33d3636963db678 0x3867a6c6d2c7b6cf 0xf73ff63fde3ffe3f 0xfee7fec7fbc7ffc7

def z497 : W := mkw 0x4319342206188620 0x0863268440c310c4 0xf739f0005e38ee07 0xdee73e000bc71dc0

def z498 : W := mkw 0x1c8000006db6c001 0x039000000db6d800 0xffc000007fffe007 0x9ff800000ffffc00

def z499 : W := mkw 0x1c804b4079401980 0x839009680f280330 0x48c00fc031c011c5 0xa91801f806380238

def z500 : W := mkw 0x0042824010c25080 0x0008504802184a10 0x68c78fc031c7f1c5 0xed18f1f80638fe38

def z501 : W := mkw 0x47d3a78b9610b40a 0x48fa74f172c21681 0x47c187c39e00e001 0x08f830f873c01c00

def z502 : W := mkw 0x9ef780046dbfcb71 0x53def0008db7f96e 0xffff80007fffffff 0xdffff0000fffffff

def z503 : W := mkw 0x2142efcd92c37dd8 0x84285df9b2586fbb 0x68c7ffffb1c7fffd 0xed18fffff638ffff

def z504 : W := mkw 0x20000244fbc37dd8 0x840000489f786fbb 0xe00000007fc7fff8 0x9c0000000ff8ffff

def z505 : W := mkw 0x0000000000000000 0x0000000000000000 0x600180001000e005 0xcc00300002001c00

def z506 : W := mkw 0x0000020090003008 0x0000004012000601 0x400186039000e001 0x080030c072001c00

def z507 : W := mkw 0x26d382cd9dd3f0d9 0x44da7059b3ba7e1b 0x6fc78fffbfc7f1fd 0xedf8f1fff7f8fe3f

def z508 : W := mkw 0x0000000000824000 0x0000000000104800 0x6000000031c7e000 0x8c0000000638fc00

def z509 : W := mkw 0x0042828990003008 0x0008505132000601 0x68c78fff9000f03d 0xed18f1fff2001e07

def z510 : W := mkw 0x437fb6bb9618b62a 0x686ff6d772c316c5 0xf73ff63fde38fe3f 0xfee7fec7fbc71fc7

def z511 : W := mkw 0x1ffffffb1b401482 0xe3ffffff63680290 0x5fffffff9fc00007 0x6bfffffff3f80000

def z512 : W := mkw 0x1ffffffb10401082 0x63ffffff62080210 0x5fffffffb1c011c7 0xebfffffff6380238

def z513 : W := mkw 0x1ef7c8006db6c901 0x43def9000db6d920 0xfffff8007fffffc7 0xffffff000ffffff8

def z514 : W := mkw 0x1d8027407b401480 0x83b004e80f680290 0xdfc007c07fc00007 0x9bf800f80ff80000

def z515 : W := mkw 0x982c5a747b6d1ff0 0xb3058b4e8f6da3fe 0xf83e783c7fff1ffe 0xff07cf078fffe3ff

def z516 : W := mkw 0x0000000004108000 0x0000000000821000 0xe00000005e38e000 0x9c0000000bc71c00

def z517 : W := mkw 0x4108342202080620 0x08210684404100c4 0x0000700000000e00 0x00000e00000001c0

def z518 : W := mkw 0x3dc2efcd7bc35dd0 0x87b85df9af786bba 0xdfc67fdc7fc71fc7 0xbbf8cffb8ff8e3f8

def z519 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x17f9f7c380000003 0x02ff3ef870000000

def z520 : W := mkw 0x07d3a7cb1b401482 0xc0fa74f963680290 0x47c187c39fc00001 0x08f830f873f80000

def z521 : W := mkw 0x204282cd90c370d8 0x04085059b2186e1b 0x60c787ff91c7e039 0x4c18f0fff238fc07

def z522 : W := mkw 0x0319342200000000 0x0063268440000000 0x1738700000000002 0x02e70e0000000000

def z523 : W := mkw 0x431126029610b408 0x086224c052c21681 0xd701f603de00fe07 0xbae03ec07bc01fc0

def z524 : W := mkw 0x1800000060000000 0x030000000c000000 0x9800000060000006 0x930000000c000000

def z525 : W := mkw 0x0211000000000000 0x0042200000000000 0x1739800000000007 0x42e7300000000000

def z526 : W := mkw 0x9effd8306dbecb21 0x73dffb060db7d964 0xfffff0007fffee07 0xdffffe000ffffdc0

def z527 : W := mkw 0x0100258b00000002 0x002004b160000000 0x000007c380000000 0x000000f870000000

def z528 : W := mkw 0x1ffffdbb04108002 0x63ffffb760821000 0xffffffffde38e007 0xfffffffffbc71c00

def z529 : W := mkw 0x982c583460250950 0x33058b068c04a12a 0x183e783c200701c6 0x6307cf078400e038

def z530 : W := mkw 0x1fbd7d3200000002 0x63f7afa640000000 0x1739f62380000007 0x62e73ec470000000

def z531 : W := mkw 0x9fffff747fffdff1 0xf3ffffee8ffffbfe 0xfffffffc7fffffff 0xffffffff8fffffff

def z532 : W := mkw 0x2042808d80836058 0x04085011b0106c0b 0x28c78fff8007e03d 0x6518f1fff000fc07

def z533 : W := mkw 0x1fffffbb12001402 0x63fffff762400280 0xdfffffffde001e07 0xfbfffffffbc003c0

def z534 : W := mkw 0x19006f4072401d80 0x83200de80e4803b0 0x98007fc060001fc6 0xb3000ff80c0003f8

def z535 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0xb0387000603f1ffa 0x96070e000c07e3ff

def z536 : W := mkw 0x0219102200000000 0x0043220440000000 0x0039802380000000 0x4007300470000000

def z537 : W := mkw 0x0211000004108000 0x0042200000821000 0x973800004e380002 0x12e7000009c70000

def z538 : W := mkw 0xdfffffbff63dbf7a 0x7bfffff7fec7b7ef 0xfffffffffe3fffff 0xffffffffffc7ffff

def z539 : W := mkw 0x1d806d4069400980 0x83b00da80d280130 0x1fc07fc021c001c7 0x23f80ff804380038

def z540 : W := mkw 0x1ef7800069000000 0x43def0000d200000 0xdfff80007fc00007 0xdbfff0000ff80000

def z541 : W := mkw 0x1800480460010950 0x030009008c00212a 0xb806783c60071ffe 0xf700cf078c00e3ff

def z542 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0x0806783c20071ff8 0x2100cf078400e3ff

def z543 : W := mkw 0x400812209618b628 0x0801024412c316c5 0xf03870205e38fe3e 0xfe070e040bc71fc7

def z544 : W := mkw 0x18004a407b401d80 0x830009480f6803b0 0xd80078007fc01fc6 0xbb000f000ff803f8

def z545 : W := mkw 0x1d806d0000000000 0x03b00da000000000 0x1700700000000002 0x02e00e0000000000

def z546 : W := mkw 0x5eff9022edbee229 0x4bdff2045db7dc45 0xffff8023ffffe03f 0xdffff0047ffffc07

def z547 : W := mkw 0x47dbb6229f9af629 0x48fb76c453f35ec5 0xf7f9f623dff8fe3f 0xfeff3ec47bff1fc7

def z548 : W := mkw 0x9ffffdbf60250952 0x73ffffb7ec04a12a 0x1fffffffa00701c7 0x63fffffff400e038

def z549 : W := mkw 0x43193622ffbef629 0x086326c45ff7dec5 0xf739f623fffffe3f 0xfee73ec47fffffc7

def z550 : W := mkw 0x1d806d006b000d00 0x83b00da00d6001a0 0xdfc070007fc00e07 0x9bf80e000ff801c0

def z551 : W := mkw 0x1ffffdbb60240002 0x63ffffb76c048000 0xbfffffffe03f0007 0xf7fffffffc07e000

def z552 : W := mkw 0x010026407b401d80 0x802004c80f6803b0 0xd70076007fc01fc7 0xbae00ec00ff803f8

def z553 : W := mkw 0x635bb6eb96daf6a8 0x0c6b76dd72db5ed5 0xf7f9f7e3dff8fe3f 0xfeff3efc7bff1fc7

def z554 : W := mkw 0x1c80000069000000 0x039000000d200000 0x08c0000021c00000 0x0118000004380000

def z555 : W := mkw 0x1d806f007b001d00 0x83b00de00f6003a0 0xd70076005e001e07 0xbae00ec00bc003c0

def z556 : W := mkw 0xdb3d7c32663c8f20 0x3b67af864cc791e4 0x973870004e380e02 0x12e70e0009c701c0

def z557 : W := mkw 0x5fbd7d3206188622 0x6bf7afa640c310c4 0x973870004e380e02 0x12e70e0009c701c0

def z558 : W := mkw 0x25c2a7c99bc27488 0x84b854f933784e91 0x47c187c39fc0e001 0x08f830f873f81c00

def z559 : W := mkw 0x0480014009400080 0x8090002801280010 0x00c001c001c00000 0x0018003800380000

def z560 : W := mkw 0x0008102000080220 0x0001020400010044 0x0000702000001e38 0x20000e04000003c7

def z561 : W := mkw 0x8024001400250050 0x300480028004a00a 0x0006001c00070000 0x0000c0038000e000

def z562 : W := mkw 0x0042800000824000 0x0008500000104800 0x40c1800011c0e001 0x0818300002381c00

def z563 : W := mkw 0x1d806f0012001400 0x03b00de002400280 0xdfc07fc05e001e07 0xbbf80ff80bc003c0

def z564 : W := mkw 0x400002009610b408 0x0800004012c21681 0x400000001e00e000 0x0800000003c01c00

def z565 : W := mkw 0x0000020090003008 0x0000004012000601 0x0000062380001038 0x200000c470000207

def z566 : W := mkw 0x0000000000000000 0x0000000000000000 0x200000200000103c 0xe400000400000207

def z567 : W := mkw 0x1eb500006d348001 0x43d6a0000da69000 0xbf3e00006e3f0006 0xd7e7c0000dc7e000

def z568 : W := mkw 0x3cc2cbcdf9c379d8 0x87985979bf386f3b 0x68c78fffb1c7f1fd 0xed18f1fff638fe3f

def z569 : W := mkw 0x227f92ff90c370da 0x644ff25ff2186e1b 0x68ff8fffb1c7f1fd 0xed1ff1fff638fe3f

def z570 : W := mkw 0x4219102204188220 0x0843220440831044 0x0038000000380000 0x0007000000070000

def z571 : W := mkw 0x00000244104110d0 0x000000488208221a 0x68c60ffc31c711fd 0xed18c1ff8638e23f

def z572 : W := mkw 0x4108362292083628 0x082106c4524106c5 0x6001f6239000fe3d 0xec003ec472001fc7

def z573 : W := mkw 0x1effd8306db6c001 0x63dffb060db6d800 0xfffff83c7fffe007 0xffffff078ffffc00

def z574 : W := mkw 0x1fd3ef407fd2dd81 0xc3fa7de80ffa5bb0 0xdfc1ffc07fc0ffc7 0xbbf83ff80ff81ff8

def z575 : W := mkw 0x431126029618b628 0x086224c052c316c5 0xe7018603de38fe39 0x9ce030c07bc71fc7

def z576 : W := mkw 0x4319362216189620 0x086326c442c312c4 0xd73876005e381e07 0xbae70ec00bc703c0

def z577 : W := mkw 0x3842cacdf0c379d8 0x07085959be186f3b 0xf8c7fffff1c7ffff 0xff18fffffe38ffff

def z578 : W := mkw 0x0000000000080220 0x0000000000010044 0xa000000040381e38 0x94000000080703c7

def z579 : W := mkw 0x1ff7a58b6db6c003 0x43fef4b16db6d800 0xffff87c3ffffe007 0xdffff0f87ffffc00

def z580 : W := mkw 0x5fbd7f329618b62a 0x6bf7afe652c316c5 0xf739f623de38fe3f 0xfee73ec47bc71fc7

def z581 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0x9ffe00006fff0002 0x13ffc0000dffe000

def z582 : W := mkw 0x1d806d006b000d00 0x83b00da00d6001a0 0x9f0078006e001fc6 0xb3e00f000dc003f8

def z583 : W := mkw 0x479127429f50b488 0x88f224e853ea1691 0x47c187c39fc0e001 0x08f830f873f81c00

def z584 : W := mkw 0x204282c990c27088 0x0408505932184e11 0x48c78fff91c0e005 0x6918f1fff2381c00

def z585 : W := mkw 0x421910228418a228 0x0843220450831445 0xf7398023de38e03f 0xdee730047bc71c07

def z586 : W := mkw 0x1ef7800004108000 0x43def00000821000 0xffff80005e38e007 0xdffff0000bc71c00

def z587 : W := mkw 0x0000000000000000 0x0000000000000000 0x48c0000031c00005 0x8918000006380000

def z588 : W := mkw 0x802c1034602d0b70 0x300582068c05a16e 0xa03e003c603f1ff8 0xd407c0078c07e3ff

def z589 : W := mkw 0x004282c910401080 0x0008505922080210 0x48c78fffb1c011c5 0xe918f1fff6380238

def z590 : W := mkw 0x2042808d00834050 0x04085011a010680a 0x0006001c00070000 0x0000c0038000e000

def z591 : W := mkw 0x431936229618b628 0x086326c452c316c5 0x673986239e38e039 0x4ce730c473c71c07

def z592 : W := mkw 0x9a3d5834643d8b70 0x3347ab068c87b16e 0xff3ff83c7e3fffff 0xffe7ff078fc7ffff

def z593 : W := mkw 0x81087dbf00090b72 0x30210fb7e001216e 0x00007fff80001ff8 0x20000ffff00003ff

def z594 : W := mkw 0x3ef780cd6df7c0d1 0x47def019adbef81a 0xffff89dc7fffe1c7 0xdffff13b8ffffc38

def z595 : W := mkw 0x7fdbffefffdbfff8 0x8ffb7ffdfffb7fff 0xffffffffffffffff 0xffffffffffffffff

def z596 : W := mkw 0x9824481460250950 0x330489028c04a12a 0xb83e081c603f01c6 0xd707c1038c07e038

def z597 : W := mkw 0x0000000400010050 0x000000008000200a 0x0806081c200701c0 0x0100c1038400e038

def z598 : W := mkw 0x002c103000000000 0x2005820600000000 0x003e003c00000000 0x4007c00780000000

def z599 : W := mkw 0x0000020010001000 0x0000004002000200 0x4000060010001005 0xa80000c002000200

def z600 : W := mkw 0x802c1034002d0270 0x300582068005a04e 0xb03e703c403f1e3e 0xf607ce078807e3c7

def z601 : W := mkw 0x01006f4012401d80 0x80200de8024803b0 0x48c07fc031c01fc5 0xa9180ff8063803f8

def z602 : W := mkw 0x1fffffbb9000300a 0x63fffff772000601 0x7fffffff9000f03f 0xeffffffff2001e07

def z603 : W := mkw 0x3ffffffb90c2708a 0x67ffffff72184e11 0x5fffffff91c0e007 0x6bfffffff2381c00

def z604 : W := mkw 0x1a7fd8bb00000002 0x634ffb1760000000 0x183ff83f80000006 0x6307ff07f0000000

def z605 : W := mkw 0x204280cd00c340d0 0x04085019a018681a 0x28c609fc21c711fc 0xe518c13f8438e23f

def z606 : W := mkw 0x1dc2ef407bc25d80 0x83b85de80f784bb0 0xffc7ffc07fc7ffc7 0xfff8fff80ff8fff8

def z607 : W := mkw 0x04c2818900000002 0x4098503120000000 0x00c001c000000000 0x0018003800000000

def z608 : W := mkw 0x5fffff62fffeffa9 0xcbffffec5fffdff5 0xffffffe3ffffffff 0xfffffffc7fffffff

def z609 : W := mkw 0x4008102280082228 0x0801020450010445 0x0000002380000038 0x0000000470000007

def z610 : W := mkw 0x0000000069000000 0x000000000d200000 0xc00000007fc00000 0x980000000ff80000

def z611 : W := mkw 0x0024000000240000 0x0004800000048000 0x203e0000003f0000 0x4407c0000007e000

def z612 : W := mkw 0x037fb4bb00000002 0x606ff69760000000 0x173ff63f80000007 0x62e7fec7f0000000

def z613 : W := mkw 0x3ce680cd69e740d1 0x479cd019ad3ce81a 0x08c609dc21c701c0 0x0118c13b8438e038

def z614 : W := mkw 0x40000200ffbef629 0x080000401ff7dec5 0xe00000007ffffe38 0x9c0000000fffffc7

def z615 : W := mkw 0x200002cd904130d8 0x04000059b208261b 0x60018fff9000f1fd 0xec0031fff2001e3f

def z616 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0xb03e703c403f0e3a 0x5607ce078807e1c7

def z617 : W := mkw 0x069100000d108001 0x40d2200001a21000 0x070000000e000000 0x00e0000001c00000

def z618 : W := mkw 0x4108362292083628 0x082106c4524106c5 0xd7007623de001e3f 0xbae00ec47bc003c7

def z619 : W := mkw 0x1ed380006d92c001 0x43da70000db25800 0xdfc180007fc0e007 0x9bf830000ff81c00

def z620 : W := mkw 0x1cc2800069824000 0x039850000d304800 0xffc780007fc7e007 0xdff8f0000ff8fc00

def z621 : W := mkw 0x9dac7d346b2d0f70 0xb3b58fa68d65a1ee 0xbf3e783c6e3f1ffe 0xf7e7cf078dc7e3ff

def z622 : W := mkw 0x01006f407b401d80 0x80200de80f6803b0 0xc0007fc07fc01fc0 0xb8000ff80ff803f8

def z623 : W := mkw 0x0791250200000002 0x40f224a040000000 0x0700000000000000 0x00e0000000000000

def z624 : W := mkw 0x427f90bb8418a22a 0x684ff21770831445 0x203f803f8038e038 0x4407f007f0071c07

def z625 : W := mkw 0x1d806f401b401480 0x83b00de803680290 0x5fc07fc01fc00007 0x2bf80ff803f80000

def z626 : W := mkw 0x058027401b401480 0x80b004e803680290 0x4fc00fc03fc011c5 0xa9f801f807f80238

def z627 : W := mkw 0x9ffffdbf00090b72 0x73ffffb7e001216e 0x1fffffff80001fff 0x63fffffff00003ff

def z628 : W := mkw 0x9808583460090b70 0x33010b068c01216e 0x9800783c60001ffe 0xb3000f078c0003ff

def z629 : W := mkw 0xb82c5afdf06d3bf8 0x37058b5fbe0da77f 0xb83e7fffe03f1ffe 0xf707cffffc07e3ff

def z630 : W := mkw 0x204a92ed90cb72f8 0x0409525db2196e5f 0xf8fffffff1ffffff 0xff1ffffffe3fffff

def z631 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x173ff03f80000002 0x42e7fe07f0000000

def z632 : W := mkw 0x982c5830602c0b20 0x33058b060c058164 0xb038702040381e3e 0xf6070e04080703c7

def z633 : W := mkw 0x1ef7800060240000 0x43def0000c048000 0xbfff8000603f0007 0xd7fff0000c07e000

def z634 : W := mkw 0x0319362212001400 0x006326c442400280 0xd739f623de001e07 0xfae73ec47bc003c0

def z635 : W := mkw 0x0000000000000000 0x0000000000000000 0x08000800200011c4 0xa100010004000238

def z636 : W := mkw 0x421912229418b228 0x0843224452831645 0x603986239038f03d 0xec0730c472071e07

def z637 : W := mkw 0x200002c990403088 0x0400005932080611 0x000007c380000000 0x000000f870000000

def z638 : W := mkw 0x2000024090c27088 0x0400004812184e11 0x4000000011c0e000 0x0800000002381c00

def z639 : W := mkw 0x0100240000000000 0x0020048000000000 0x1700760000000007 0x22e00ec000000000

def z640 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0xd7f980005ff8e003 0x1aff30000bff1c00

def z641 : W := mkw 0x1ff7a6007fb6d401 0x43fef4c00ff6da80 0xfffff6007ffffe07 0xfffffec00fffffc0

def z642 : W := mkw 0xdfbd7f76ff7dbff8 0xbbf7afeedfefb7ff 0xffffffffffffffff 0xffffffffffffffff

def z643 : W := mkw 0x3ff7efcdfff7fdd9 0xc7fefdf9bffeffbb 0xffffffffffffffff 0xffffffffffffffff

def z644 : W := mkw 0x1ef78200fdb6f009 0x43def0401fb6de01 0xffff8623fffff03f 0xfffff0c47ffffe07

def z645 : W := mkw 0x1ef780000d92c001 0x43def00001b25800 0x5fff80001fc0e007 0x4bfff00003f81c00

def z646 : W := mkw 0xc3193626f63dbf78 0x186326c4dec7b7ef 0xf739f623fe3fffff 0xfee73ec47fc7ffff

def z647 : W := mkw 0x5fffffbb9610b40a 0x6bfffff772c21681 0x5fffffff9e00e007 0x6bfffffff3c01c00

def z648 : W := mkw 0x1f997d2200000000 0x03f32fa440000000 0x1ff9ffe380000007 0x63ff3ffc70000000

def z649 : W := mkw 0x5ff7a602ffb6f409 0x4bfef4c05ff6de81 0xffff8603ffffe007 0xdffff0c07ffffc00

def z650 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0x4fc00fc03fc001c1 0x09f801f807f80038

def z651 : W := mkw 0x01087ffb12401d82 0xa0210fff624803b0 0x00007fff80001fc0 0x20000ffff00003f8

def z652 : W := mkw 0x9dac7d306b2c0f20 0xb3b58fa60d6581e4 0x973870004e380e02 0x12e70e0009c701c0

def z653 : W := mkw 0x8008583400090b70 0x30010b068001216e 0xb038783c40381ffe 0xf6070f07880703ff

def z654 : W := mkw 0x0100260012001400 0x002004c002400280 0x0000760000001e00 0x20000ec0000003c0

def z655 : W := mkw 0x9a7fd83464bfcb71 0x734ffb068c97f96e 0xb83ff83c603ffffe 0xf707ff078c07ffff

def z656 : W := mkw 0x1f916f407f509d80 0x83f22de80fea13b0 0xfff9ffc07ff8ffc7 0xffff3ff80fff1ff8

def z657 : W := mkw 0x5d806f40ff58bfa8 0x8bb00de81feb17f5 0xffc07fc07ff8ffff 0xbff80ff80fff1fff

def z658 : W := mkw 0x227782cd94f7f0d9 0x444ef059b29efe1b 0x68ff8fffb1fff1fd 0xed1ff1fff63ffe3f

def z659 : W := mkw 0x1ff7ef407b401d80 0xc3fefde80f6803b0 0xdfffffc07fc01fc7 0xfbfffff80ff803f8

def z660 : W := mkw 0x1ce6800000000000 0x439cd00000000000 0x08c6000000000000 0x0118c00000000000

def z661 : W := mkw 0x9effd834602d0b70 0x73dffb068c05a16e 0xbffff83c603f1fff 0xf7ffff078c07e3ff

def z662 : W := mkw 0x1fffb4226db6c001 0x43fff6844db6d800 0xfffff623ffffe007 0xfffffec47ffffc00

def z663 : W := mkw 0x1ce6c9d969400982 0xe39cd93b2d280130 0x08c609dc21c001c0 0x0118c13b84380038

def z664 : W := mkw 0x1a77800064b6c001 0x434ef0000c96d800 0xb83f8000603fe006 0xd707f0000c07fc00

def z665 : W := mkw 0x827f903404bfc271 0x704ff2068097f84e 0x203f803c003fe038 0x4407f0078007fc07

def z666 : W := mkw 0x9fbd7d32602c0b22 0x73f7afa64c058164 0x9738700040380e02 0x12e70e00080701c0

def z667 : W := mkw 0x1800480060000900 0x030009000c000120 0x08000800200001c0 0x0100010004000038

def z668 : W := mkw 0x3ce682cdf9e770d9 0x479cd059bf3cee1b 0x68c78fffb1c7f1fd 0xed18f1fff638fe3f

def z669 : W := mkw 0x5ef78200ffbef629 0x4bdef0401ff7dec5 0xffff80007ffffe3f 0xdffff0000fffffc7

def z670 : W := mkw 0x7fffb6effffff6f9 0x4ffff6ddfffffedf 0xffffffffffffffff 0xffffffffffffffff

def z671 : W := mkw 0x0000000400010050 0x000000008000200a 0x0000083c000011f8 0x200001078000023f

def z672 : W := mkw 0x182400006db6c001 0x030480000db6d800 0xf83e00007fffe006 0xdf07c0000ffffc00

def z673 : W := mkw 0x0000494000400980 0x8000092800080130 0x000009c0000001c0 0x0000013800000038

def z674 : W := mkw 0x204282cd90c370d8 0x04085059b2186e1b 0x6007803fb1c7f1f8 0xcc00f007f638fe3f

def z675 : W := mkw 0x9824481460250950 0x330489028c04a12a 0x9806781c60071fc6 0xb300cf038c00e3f8

def z676 : W := mkw 0x47d3a6029f92f409 0x48fa74c053f25e81 0x47c186039fc0e001 0x08f830c073f81c00

def z677 : W := mkw 0x1ceed9b900000002 0x639ddb3720000000 0x18fe79fc00000006 0x631fcf3f80000000

def z678 : W := mkw 0x8008103400090270 0x300102068001204e 0x0000003c00000038 0x0000000780000007

def z679 : W := mkw 0x0000024090403088 0x0000004812080611 0x68c18fe3b1c0f1fd 0xed1831fc76381e3f

def z680 : W := mkw 0x204282c990c27088 0x0408505932184e11 0x48c18fc3b1c0f1c5 0xa91831f876381e38

def z681 : W := mkw 0x182c583400010050 0x23058b068000200a 0x383e783c200711fe 0xe707cf078400e23f

def z682 : W := mkw 0x431126029610b408 0x086224c052c21681 0xf7398603de38e007 0xdee730c07bc71c00

def z683 : W := mkw 0x004280006db6c001 0x000850000db6d800 0xe8c780007fffe005 0xdd18f0000ffffc00

def z684 : W := mkw 0x386edafd90c370d8 0x270ddb5fb2186e1b 0x78ffffffb1c7f1ff 0xef1ffffff638fe3f

def z685 : W := mkw 0x0008102000080220 0x0001020400010044 0x2038002000380038 0x4407000400070007

def z686 : W := mkw 0x1c804b407b401d80 0x839009680f6803b0 0xc8c009c07fc01fc0 0x991801380ff803f8

def z687 : W := mkw 0x1ef7800069a64001 0x43def0000d34c800 0x1fff800021c70007 0x43fff0000438e000

def z688 : W := mkw 0x5fffb4226fbec621 0x4bfff6844df7d8c4 0xfffff0007fffee07 0xdffffe000ffffdc0

def z689 : W := mkw 0x2042808d80836058 0x04085011b0106c0b 0x2807883fa007f1fc 0xe500f107f400fe3f

def z690 : W := mkw 0x3ef782cd90c370d8 0x47def059b2186e1b 0x7fff8fffb1c7f1ff 0xeffff1fff638fe3f

def z691 : W := mkw 0x9ceed83469af4b71 0x739ddb068d35e96e 0xb8fe783c61ff1ffe 0xf71fcf078c3fe3ff

def z692 : W := mkw 0x431936229618b628 0x086326c452c316c5 0xd739f603de38ee03 0x1ae73ec07bc71dc0

def z693 : W := mkw 0x204280cd80c360d8 0x04085019b0186c1b 0x28c789ffa1c7e1f8 0x4518f13ff438fc3f

def z694 : W := mkw 0x058027407b401d80 0x80b004e80f6803b0 0xc7c007c07fc01fc1 0x98f800f80ff803f8

def z695 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0xd7c077c05fc00e03 0x1af80ef80bf801c0

def z696 : W := mkw 0xa0085afd90493bf8 0x34010b5fb209277f 0x00007fff80001ff8 0x20000ffff00003ff

def z697 : W := mkw 0x0008122090083228 0x0001024412010645 0xf039f623d038fe3f 0xfe073ec47a071fc7

def z698 : W := mkw 0x431934228418a228 0x0863268450831445 0x3739f6238038e03f 0x66e73ec470071c07

def z699 : W := mkw 0x4100260292003408 0x082004c052400681 0x0000060380000000 0x000000c070000000

def z700 : W := mkw 0x0042808d00010050 0x00085011a000200a 0x28c78fffa00711fd 0xe518f1fff400e23f

def z701 : W := mkw 0x1a35000064348000 0x0346a0000c869000 0xff3f80007e3fe007 0xdfe7f0000fc7fc00

def z702 : W := mkw 0x0253808b00000002 0x404a701160000000 0x0001800380000000 0x0000300070000000

def z703 : W := mkw 0x1ef7c99900000002 0x63def93320000000 0x1fff89dc00000007 0x43fff13b80000000

def z704 : W := mkw 0x1f997f627b401d80 0x83f32fec4f6803b0 0xdff9ffe3ffc01fc7 0xfbff3ffc7ff803f8

def z705 : W := mkw 0x5f916f42ff50bd88 0x8bf22de85fea17b1 0xdfc1ffc3ffc0ffc7 0xbbf83ff87ff81ff8

def z706 : W := mkw 0x9d887f747b491ff0 0xb3b10fee8f6923fe 0xdfc07ffc7fc01fff 0xbbf80fff8ff803ff

def z707 : W := mkw 0x01087dbb00000002 0x20210fb760000000 0x17007fff80000007 0x22e00ffff0000000

def z708 : W := mkw 0x1cc2808900000000 0x0398501120000000 0x1fc78fff80000007 0x63f8f1fff0000000

def z709 : W := mkw 0x1b7ffdbb00000002 0x636fffb760000000 0x183fffff80000006 0x6307fffff0000000

def z710 : W := mkw 0x1cc2808969000000 0x039850112d200000 0xdfc78fffffc00007 0xfbf8f1fffff80000

def z711 : W := mkw 0x1ffffdbb00824002 0x63ffffb760104800 0x3fffffff8007e007 0x67fffffff000fc00

def z712 : W := mkw 0xc1087f7692493ff8 0xb8210feed24927ff 0x00007fff80001ff8 0x20000ffff00003ff

def z713 : W := mkw 0x3eb50244fdf7f0d9 0x47d6a0489fbefe1b 0xf73800007ffff1fa 0x9ee700000ffffe3f

def z714 : W := mkw 0x03197dbb00000002 0x20632fb760000000 0x0701ffff80000001 0x20e03ffff0000000

def z715 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0xffff883c7fffe007 0xfffff1078ffffc00

def z716 : W := mkw 0x1ffffdbb69000002 0x63ffffb76d200000 0x1fffffffa1c00007 0x63fffffff4380000

def z717 : W := mkw 0x027f92fb7b401d82 0xe04ff25f6f6803b0 0xc03f803fffc01fc0 0xd807f007fff803f8

def z718 : W := mkw 0x20000244904130d8 0x040000489208261b 0x600000001000f1f8 0x8c00000002001e3f

def z719 : W := mkw 0x1ffffdbb60240002 0x63ffffb76c048000 0x1fffffffa0070007 0x63fffffff400e000

def z720 : W := mkw 0x9da46f507b641d80 0xb3b48dea0f6c83b0 0xdfc07fc07fc01fc7 0xbbf80ff80ff803f8

def z721 : W := mkw 0x1808582460090b70 0x03010b048c01216e 0xb83e783c603f1ffe 0xf707cf078c07e3ff

def z722 : W := mkw 0x20000244fff7fdd9 0x840000489ffeffbb 0xe00000007ffffff8 0x9c0000000fffffff

def z723 : W := mkw 0x0319342204188220 0x0063268440831044 0xf739f623de38fe3f 0xfee73ec47bc71fc7

def z724 : W := mkw 0x0042808900824000 0x0008501120104800 0x48c78fff91c0e005 0x6918f1fff2381c00

def z725 : W := mkw 0x021100000492c000 0x0042200000925800 0xf73980007fffe007 0xdee730000ffffc00

def z726 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0xb8fe7ffc603f1fff 0xf71fcfff8c07e3ff

def z727 : W := mkw 0x982c5834002d0b70 0x33058b068005a16e 0x383e783c003f1ffe 0x6707cf078007e3ff

def z728 : W := mkw 0x1ffffdbb60000002 0x63ffffb76c000000 0x9fffffffe0000007 0xf3fffffffc000000

def z729 : W := mkw 0x01087dbb6db6c003 0x20210fb76db6d800 0xe0007fffffffe000 0xbc000ffffffffc00

def z730 : W := mkw 0x1fffb5bb00000002 0x63fff6b760000000 0x1fff87ff80000007 0x43fff0fff0000000

def z731 : W := mkw 0x0000008900000000 0x0000001120000000 0x08c00fff80000005 0x211801fff0000000

def z732 : W := mkw 0x00000244904130d8 0x000000489208261b 0x68c78fffb1c7f1fd 0xed18f1fff638fe3f

def z733 : W := mkw 0x85ac37741b6d16f0 0xb0b586ee836da2de 0x67fe07fc1fff0039 0x4cffc0ff83ffe007

def z734 : W := mkw 0x037fb5bb00000002 0x606ff6b760000000 0x003f87ff80000000 0x4007f0fff0000000

def z735 : W := mkw 0x1ffffdbb04188222 0x63ffffb760831044 0xffffffffde38fe3f 0xfffffffffbc71fc7

def z736 : W := mkw 0x2000024490c370d8 0x0400004892186e1b 0x68c0000031c7f1fd 0x8d1800000638fe3f

def z737 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0xffc1ffc07fc0ffc7 0xfff83ff80ff81ff8

def z738 : W := mkw 0x010834ab00000000 0x0021069560000000 0x00007fff80000000 0x20000ffff0000000

def z739 : W := mkw 0x058027401b401480 0x80b004e803680290 0xdfc07fc07fc01fc7 0xbbf80ff80ff803f8

def z740 : W := mkw 0x0042808d00834050 0x00085011a010680a 0x68c78fffb1c7f1fd 0xed18f1fff638fe3f

def z741 : W := mkw 0x431936229618b628 0x086326c452c316c5 0xff3ff623fe3ffe3f 0xffe7fec47fc7ffc7

def z742 : W := mkw 0x3fbd7f7690c370da 0x67f7afeed2186e1b 0x7738700031c7f1fa 0x8ee70e000638fe3f

def z743 : W := mkw 0x802c5834002d0b70 0x30058b068005a16e 0xb03e783c403f1ffe 0xf607cf078807e3ff

def z744 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0xf7f980007fffe003 0x9eff30000ffffc00

def z745 : W := mkw 0x1fbd7dbb00000002 0x63f7afb760000000 0x1ff87fff80000007 0x23ff0ffff0000000

def z746 : W := mkw 0x06f780000db6c001 0x40def00001b6d800 0xf7ff80005fffe007 0xdefff0000bfffc00

def z747 : W := mkw 0x07dbfdbb0d92c003 0x60fb7fb761b25800 0x47c1ffff9fc0e001 0x28f83ffff3f81c00

def z748 : W := mkw 0x004a90a900080220 0x0009521520010044 0xb8ffffffc0381e3f 0xf71ffffff80703c7

def z749 : W := mkw 0x9cac5934602d0b72 0x73958b268c05a16e 0xb83e783c603f1ffe 0xf707cf078c07e3ff

def z750 : W := mkw 0x5ce6cb999618b62a 0x6b9cd97332c316c5 0xe8c609dc5e38fe38 0x9d18c13b8bc71fc7

def z751 : W := mkw 0x87d3a58f602d0b72 0x50fa74b1ec05a16e 0xa7c187c3e03f1ff9 0x94f830f87c07e3ff

def z752 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0x283e783c203f1ff8 0x6507cf078407e3ff

def z753 : W := mkw 0x05887dbb00000002 0x20b10fb760000000 0x07c07fff80000001 0x20f80ffff0000000

def z754 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0xffc67fc07fc71fc7 0xfff8cff80ff8e3f8

def z755 : W := mkw 0x1ce6c99900000002 0x639cd93320000000 0x08c60fff80000000 0x2118c1fff0000000

def z756 : W := mkw 0x635bb4ef06dbc6f0 0x0c6b769de0db78de 0x9ffe79dc6fff0fc2 0x13ffcf3b8dffe1f8

def z757 : W := mkw 0x07dbb5bb00000002 0x60fb76b760000000 0x07c187ff80000001 0x00f830fff0000000

def z758 : W := mkw 0x1fbd7d3200000000 0x23f7afa640000000 0x1fffffff80000007 0x63fffffff0000000

def z759 : W := mkw 0xe1087eff92493ff8 0x3c210fdff24927ff 0x00007fff80001ff8 0x20000ffff00003ff

def z760 : W := mkw 0x204280cd80c360d8 0x04085019b0186c1b 0x28c78fffa1c7e1fd 0x6518f1fff438fc3f

def z761 : W := mkw 0x1fffb4ab00000000 0x43fff69560000000 0x1fffffff80000007 0x63fffffff0000000

def z762 : W := mkw 0x802c5834602d0b70 0x30058b068c05a16e 0xa03e783c603f1ff8 0xf407cf078c07e3ff

def z763 : W := mkw 0xe27f90bf84bfe278 0x3c4ff217f097fc4f 0x203f803f803fe038 0x4407f007f007fc07

def z764 : W := mkw 0xdb356e16f635bd58 0x3b66adc2dec6b7ab 0x4f078e1fbe07e1c1 0x09e0f1c3f7c0fc38

def z765 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0xfffe00007fffe002 0x9fffc0000ffffc00

def z766 : W := mkw 0x01087dbb00000002 0x20210fb760000000 0x0001ffff80000005 0x60003ffff0000000

def z767 : W := mkw 0x1ffffdbb6b000d02 0xe3ffffb76d6001a0 0xdfffffffffc00e07 0xfbfffffffff801c0

def z768 : W := mkw 0x07d3ed9b00000002 0x60fa7db360000000 0x07c18fdf80000001 0x00f831fbf0000000

def z769 : W := mkw 0x0042808900000000 0x0008501120000000 0x48c78fffb1c00005 0xe918f1fff6380000

def z770 : W := mkw 0x1eb500006d348000 0x03d6a0000da69000 0xffff80007fffe007 0xdffff0000ffffc00

def z771 : W := mkw 0x431934228618a628 0x0863268450c314c5 0xf739f023de38ee3f 0xdee73e047bc71dc7

def z772 : W := mkw 0x431936229618b628 0x086326c452c316c5 0xfff9ffe3de38fe3f 0xffff3ffc7bc71fc7

def z773 : W := mkw 0x1ef780896db6c001 0x43def0112db6d800 0xffff87c3ffffe007 0xdffff0f87ffffc00

def z774 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0xff3e783c7e3f1fff 0xffe7cf078fc7e3ff

def z775 : W := mkw 0x1ffffdbb6db6c003 0x63ffffb76db6d800 0x3fffffffa1ffe007 0x67fffffff43ffc00

def z776 : W := mkw 0x1ce6808969a64001 0x439cd0112d34c800 0x08c78fffa1c70005 0x6118f1fff438e000

def z777 : W := mkw 0x0277808904b6c001 0x404ef0112096d800 0x203f803f803fe000 0x4407f007f007fc00

def z778 : W := mkw 0x1ef780996db6c003 0x63def0132db6d800 0xffff801c7fffe007 0xdffff0038ffffc00

def z779 : W := mkw 0x5e995962ed58aba8 0x8bd32b2c5dab1575 0x28f989e3a1f8e1f8 0x451f313c743f1c3f

def z780 : W := mkw 0x0253808900000000 0x004a701120000000 0x1fff8fff80000007 0x63fff1fff0000000

def z781 : W := mkw 0x07d3a58b00000002 0x40fa74b160000000 0x0fc78fdf80000001 0x01f8f1fbf0000000

def z782 : W := mkw 0x1deefdbb69a64003 0x63bddfb76d34c800 0x08c67fffa1c70000 0x2118cffff438e000

def z783 : W := mkw 0x1ffffdbb60240902 0x63ffffb76c048120 0xbfffffffe03f1fc7 0xf7fffffffc07e3f8

def z784 : W := mkw 0x1ef780006db6c901 0x43def0000db6d920 0xffff80007fffffc7 0xdffff0000ffffff8

def z785 : W := mkw 0x1ffffdbb6d108002 0x63ffffb76da21000 0xfffffffffff8e007 0xffffffffffff1c00

def z786 : W := mkw 0x1d887dbb00000002 0x23b10fb760000000 0x08c07fff80000000 0x21180ffff0000000

def z787 : W := mkw 0x9cac5834692d0b71 0x73958b068d25a16e 0xb83e783c603f1ffe 0xf707cf078c07e3ff

def z788 : W := mkw 0x1ffffdbb64348002 0x63ffffb76c869000 0xfffffffffe3fe007 0xffffffffffc7fc00

def z789 : W := mkw 0x014afdbb00000002 0x20295fb760000000 0x08c67fff80000000 0x2118cffff0000000

def z790 : W := mkw 0x1ffffdbb00000902 0x63ffffb760000120 0x1fffffff80001fc7 0x63fffffff00003f8

def z791 : W := mkw 0x1fdbfdab00000000 0x03fb7fb560000000 0x1fffffff80000007 0x63fffffff0000000

def z792 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0xb83ffe3fe03f1fff 0xf707ffc7fc07e3ff

def z793 : W := mkw 0x1ffffdbb60080b22 0x63ffffb76c010164 0xbfffffffe0381fff 0xf7fffffffc0703ff

def z794 : W := mkw 0x07d3a58b00000002 0x40fa74b160000000 0x07c787ff80000001 0x40f8f0fff0000000

def z795 : W := mkw 0x1d806f40fb403d88 0x83b00de81f6807b1 0xdfc07fe3ffc01fff 0xbbf80ffc7ff803ff

def z796 : W := mkw 0x7ef78244fffff6f9 0x4fdef0489ffffedf 0xffff80007fffffff 0xdffff0000fffffff

def z797 : W := mkw 0x9ffffdbb60240902 0x73ffffb76c048120 0x1fffffff80000007 0x63fffffff0000000

def z798 : W := mkw 0x1e9100006db6c001 0x03d220000db6d800 0xfff980007fffe007 0xdfff30000ffffc00

def z799 : W := mkw 0x1d887dbb00000002 0x23b10fb760000000 0x17007fff80000002 0x22e00ffff0000000

def z800 : W := mkw 0x0042808900824000 0x0008501120104800 0x08c78fffa1c70005 0x6118f1fff438e000

def z801 : W := mkw 0x01087dbb00080222 0x20210fb760010044 0x00007fff80001e38 0x20000ffff00003c7

def z802 : W := mkw 0x1d806d0069000900 0x03b00da00d200120 0xdfc07fc07fc01fc7 0xbbf80ff80ff803f8

def z803 : W := mkw 0x0108362092083628 0x002106c4124106c5 0xf739f623de38fe3f 0xfee73ec47bc71fc7

def z804 : W := mkw 0xbce6c8dd69e749d1 0x779cd91bad3ce93a 0x08c609dc21c701c0 0x0118c13b8438e038

def z805 : W := mkw 0x5deeb622fbae7629 0x4bbdd6c45f75cec5 0x08c67623a1c71e38 0x2118cec47438e3c7

def z806 : W := mkw 0x80081024602d0b70 0x100102048c05a16e 0xb83e783c603f1ffe 0xf707cf078c07e3ff

def z807 : W := mkw 0x67d3a7cb96d2f48a 0x4cfa74f972da5e91 0x47c187c39fc0e001 0x08f830f873f81c00

def z808 : W := mkw 0x802c1034002d0270 0x300582068005a04e 0xb83e783c603f1ffe 0xf707cf078c07e3ff

def z809 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x7fffffff9000e007 0xeffffffff2001c00

def z810 : W := mkw 0x600002449659b6f8 0x0c00004892cb36df 0xe00000005e38fff8 0x9c0000000bc71fff

def z811 : W := mkw 0x1ff7ed9b00000002 0x63fefdb360000000 0x1fff8fdf80000007 0x43fff1fbf0000000

def z812 : W := mkw 0x037ffdbb04b6c003 0x606fffb76096d800 0x203fffff803fe000 0x6407fffff007fc00

def z813 : W := mkw 0x1ffffdbb60000902 0x63ffffb76c000120 0x9fffffffc0000e07 0x73fffffff80001c0

def z814 : W := mkw 0x3eb502cdfd75b0d9 0x47d6a059bfaeb61b 0x97380fffce3811fa 0x32e701fff9c7023f

def z815 : W := mkw 0x0277800004b6c001 0x404ef0000096d800 0xffff80007fffe007 0xdffff0000ffffc00

def z816 : W := mkw 0x1866c89900000000 0x230cd91320000000 0x08c78fff80000005 0x6118f1fff0000000

def z817 : W := mkw 0xa0000244fbef7ff8 0x940000489f7defff 0xe00000007ffffff8 0x9c0000000fffffff

def z818 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0xffff80207ffff03f 0xfffff0040ffffe07

def z819 : W := mkw 0x1da46f407b401d80 0x83b48de80f6803b0 0xdffe7fc07fc01fc7 0xfbffcff80ff803f8

def z820 : W := mkw 0x827f90bf04bfc273 0x704ff217e097f84e 0x203f803f803fe038 0x4407f007f007fc07

def z821 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0xb03e703c603f1ffa 0xd607ce078c07e3ff

def z822 : W := mkw 0x38004a44f0c379d8 0x070009489e186f3b 0xf800780071c7fffe 0xbf000f000e38ffff

def z823 : W := mkw 0xa000024490ef72f8 0x14000048921dee5f 0x6000000031fff1f8 0x8c000000063ffe3f

def z824 : W := mkw 0x0253808904108000 0x004a701120821000 0xffff8fffde38e007 0xfffff1fffbc71c00

def z825 : W := mkw 0x1ffffdbb602c0222 0x63ffffb76c058044 0xbfffffffe03f1e3f 0xf7fffffffc07e3c7

def z826 : W := mkw 0x200002449dd3f0d9 0x0400004893ba7e1b 0x600000003fc7f1f8 0x8c00000007f8fe3f

def z827 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0xdfc67ffc7fc01fc7 0xfbf8cfff8ff803f8

def z828 : W := mkw 0x1ffffdbb6db6c003 0x63ffffb76db6d800 0x9fffffffefff0007 0x73fffffffdffe000

def z829 : W := mkw 0x01087dbb02000d02 0xa0210fb7604001a0 0x00007fff80000e00 0x20000ffff00001c0

def z830 : W := mkw 0x1ef7c8106db6c001 0x63def9020db6d800 0xffff881c7fffe007 0xdffff1038ffffc00

def z831 : W := mkw 0x41087dbb02080622 0x28210fb7604100c4 0x00007fff80000e00 0x20000ffff00001c0

def z832 : W := mkw 0x431936229618b628 0x086326c452c316c5 0xf739f603de38fe3b 0x9ee73ec07bc71fc7

def z833 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x1fffffdf80000003 0x03fffffbf0000000

def z834 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x9fffffffc0001e07 0xf3fffffff80003c0

def z835 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0xb03e783c403f1ffa 0x7607cf078807e3ff

def z836 : W := mkw 0x1eb500006db6c001 0x43d6a0000db6d800 0xfff800007fffe007 0x9fff00000ffffc00

def z837 : W := mkw 0x5d806f42fb403d88 0x8bb00de85f6807b1 0xdfc07fc3ffc01fc7 0xbbf80ff87ff803f8

def z838 : W := mkw 0x1c80494069400980 0x839009280d280130 0xdfc079c07fc01fc7 0xbbf80f380ff803f8

def z839 : W := mkw 0x1ef7c8006db6c901 0x43def9000db6d920 0xffff88007fffe1c7 0xdffff1000ffffc38

def z840 : W := mkw 0x982c5834692d0b70 0x33058b068d25a16e 0xf83e783c7fff1ffe 0xff07cf078fffe3ff

def z841 : W := mkw 0x3dc2ed8deb836d58 0x87b85db1bd706dab 0xb707f03fce07ee3a 0x56e0fe07f9c0fdc7

def z842 : W := mkw 0xa1087ffd92493ff8 0xb4210fffb24927ff 0x00007fff80001ff8 0x20000ffff00003ff

def z843 : W := mkw 0x2000024490c370d8 0x0400004892186e1b 0x6000002031c7f1fc 0xec0000040638fe3f

def z844 : W := mkw 0x04c2818900000002 0x4098503120000000 0x08c78fff80000005 0x6118f1fff0000000

def z845 : W := mkw 0x9cac5834602d0b70 0x33958b068c05a16e 0xbffe783c603f1fff 0xf7ffcf078c07e3ff

def z846 : W := mkw 0x67d3a6cb9fd2f489 0x4cfa74d973fa5e91 0x47c187c39fc0e001 0x08f830f873f81c00

def z847 : W := mkw 0xc0000244ff7dbff8 0x980000489fefb7ff 0xe00000007ffffff8 0x9c0000000fffffff

def z848 : W := mkw 0x182c58b900000000 0x23058b1720000000 0x183e7fff80000006 0x6307cffff0000000

def z849 : W := mkw 0x1ffffdbb00a64003 0x63ffffb76014c800 0x1fffffff80070007 0x63fffffff000e000

def z850 : W := mkw 0x0000008900000000 0x0000001120000000 0x00018fff80000005 0x600031fff0000000

def z851 : W := mkw 0x986ed8b9602c0b20 0x330ddb172c058164 0x98ffffffc0380e07 0x731ffffff80701c0

def z852 : W := mkw 0x07997dbb00000002 0x60f32fb760000000 0x07007fff80000000 0x20e00ffff0000000

def z853 : W := mkw 0x2000024492c37dd8 0x8400004892586fbb 0x6000000031c7fff8 0x8c0000000638ffff

def z854 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0xdfc079c07fc01fc2 0x9bf80f380ff803f8

def z855 : W := mkw 0x6000024492cb76f8 0x0c00004892596edf 0x6000000031c7fff8 0x8c0000000638ffff

def z856 : W := mkw 0x1ffffdbb6f348d03 0xe3ffffb76de691a0 0x9fffffffce380e07 0x73fffffff9c701c0

def z857 : W := mkw 0x627f90af84bfe279 0x4c4ff215f097fc4f 0x203f803f803fe038 0x4407f007f007fc07

def z858 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0xdfffffffde000007 0xfbfffffffbc00000

def z859 : W := mkw 0x5ffffdbb02080622 0x6bffffb7604100c4 0x1fffffff80000e07 0x63fffffff00001c0

def z860 : W := mkw 0x2000024490c370d8 0x0400004892186e1b 0x0000000021c711f8 0x000000000438e23f

def z861 : W := mkw 0x1ff7ed8900000000 0x43fefdb120000000 0x1fffffff80000007 0x63fffffff0000000

def z862 : W := mkw 0x1deefdbb00000002 0x63bddfb760000000 0x08c7ffff80000005 0x6118fffff0000000

def z863 : W := mkw 0x1866808900000000 0x030cd01120000000 0x18ff8fff80000007 0x631ff1fff0000000

def z864 : W := mkw 0x3cc28244fbc37dd8 0x879850489f786fbb 0xffc780007fc7ffff 0xdff8f0000ff8ffff

def z865 : W := mkw 0x60000244924936f8 0x0c000048924926df 0x0000000000001ff8 0x00000000000003ff

def z866 : W := mkw 0x07d3a58b00000002 0x40fa74b160000000 0x07c18fff80000001 0x20f831fff0000000

def z867 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x0fff8fff80000001 0x41fff1fff0000000

def z868 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0xd7c077c07fc01fc3 0x9af80ef80ff803f8

def z869 : W := mkw 0x0042808900000000 0x0008501120000000 0x08c60fff80000000 0x2118c1fff0000000

def z870 : W := mkw 0x1ef7c9996db6c003 0x63def9332db6d800 0xffff8fffffffe007 0xfffff1fffffffc00

def z871 : W := mkw 0x1dac7dbb00000002 0x63b58fb760000000 0x00007fff80000000 0x20000ffff0000000

def z872 : W := mkw 0x0277808904b6c001 0x404ef0112096d800 0x28ff8fff803fe005 0x651ff1fff007fc00

def z873 : W := mkw 0x1ef780896d348001 0x43def0112da69000 0x9fff8fffce380007 0x73fff1fff9c70000

def z874 : W := mkw 0x1ffffdbb60240002 0x63ffffb76c048000 0x9fffffffc0380007 0x73fffffff8070000

def z875 : W := mkw 0x1d806f40fb403d88 0x83b00de81f6807b1 0xffc07fc07fc0ffff 0xbff80ff80ff81fff

def z876 : W := mkw 0x1ef7c8006db6c001 0x43def9000db6d800 0xfffff8007fffe007 0xffffff000ffffc00

def z877 : W := mkw 0x1ef780000db6c001 0x43def00001b6d800 0x7fff80001fffe007 0x4ffff00003fffc00

def z878 : W := mkw 0x5ffffdbb6fbec623 0x6bffffb76df7d8c4 0xffffffffffffee07 0xfffffffffffffdc0

def z879 : W := mkw 0x1effd8b96db6c001 0x63dffb172db6d800 0xffffffffffffe007 0xfffffffffffffc00

def z880 : W := mkw 0x1ffffdbb6b000d02 0xe3ffffb76d6001a0 0x9fffffffee001fc7 0xf3fffffffdc003f8

def z881 : W := mkw 0x9ce6c99d69a74953 0x739cd933ad34e92a 0x08c609dc21c701c0 0x0118c13b8438e038

def z882 : W := mkw 0x1da46f507b401d82 0xe3b48dea0f6803b0 0xdfc07fc07fc01fc7 0xbbf80ff80ff803f8

def z883 : W := mkw 0x61083666924936f8 0x0c2106ccd24926df 0x0000762380001ff8 0x20000ec4700003ff

def z884 : W := mkw 0x60000244fffff6f9 0x0c0000489ffffedf 0xe00000007ffffff8 0x9c0000000fffffff

def z885 : W := mkw 0x9effd8bd6dbfcb71 0x73dffb17adb7f96e 0xffffffffffffffff 0xffffffffffffffff

def z886 : W := mkw 0x1eff90bb00000002 0x63dff21760000000 0x1fff8fff80000007 0x63fff1fff0000000

def z887 : W := mkw 0x2000024492413dd8 0x84000048924827bb 0x0000000000001ff8 0x00000000000003ff

def z888 : W := mkw 0x012c7dbb00000002 0x20258fb760000000 0x003e7fff80000000 0x6007cffff0000000

def z889 : W := mkw 0x0253808b00000002 0x404a701160000000 0x08c78fff80000005 0x6118f1fff0000000

def z890 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0x983e783c603f1ffa 0x3307cf078c07e3ff

def z891 : W := mkw 0x5ffffdbb6f3c8623 0x6bffffb76de790c4 0x9fffffffce380e07 0x73fffffff9c701c0

def z892 : W := mkw 0x2000024490c370d8 0x0400004892186e1b 0x4000000031c7e1c0 0x080000000638fc38

def z893 : W := mkw 0x1ef781896db6c003 0x43def0312db6d800 0xffff81c07fffe007 0xdffff0380ffffc00

def z894 : W := mkw 0x1eb500006db6c001 0x43d6a0000db6d800 0xf73980007fffe007 0xdee730000ffffc00

def z895 : W := mkw 0x6319366696dbf6f8 0x0c6326ccd2db7edf 0xf73870007ffffffa 0x9ee70e000fffffff

def z896 : W := mkw 0x014afdbb00000002 0x20295fb760000000 0x0007ffff80000000 0x6000fffff0000000

def z897 : W := mkw 0x1ffffdbb0db6c003 0x63ffffb761b6d800 0x7fffffff9fffe007 0x6ffffffff3fffc00

def z898 : W := mkw 0x431936229618b628 0x086326c452c316c5 0xf739f023de38fe3a 0xdee73e047bc71fc7

def z899 : W := mkw 0x1dc2ed896b000d00 0x83b85db12d6001a0 0x9fc7ffffce000e07 0x73f8fffff9c001c0

def z900 : W := mkw 0x07dbfdbb00000002 0x60fb7fb760000000 0x0fc7ffff80000005 0x61f8fffff0000000

def z901 : W := mkw 0x9cac5834692d0b70 0x33958b068d25a16e 0xb8fe783c61ff1ffe 0xf71fcf078c3fe3ff

def z902 : W := mkw 0x9ffffdbb6d3c8b23 0x73ffffb76da79164 0x9fffffffce380e07 0x73fffffff9c701c0

def z903 : W := mkw 0x014afdbb00000002 0x20295fb760000000 0x00c1ffff80000001 0x20183ffff0000000

def z904 : W := mkw 0x1ffffdbb04b6c003 0x63ffffb76096d800 0xffffffffde3fe007 0xfffffffffbc7fc00

def z905 : W := mkw 0x1ef7c9106db6c003 0x63def9220db6d800 0xffff80007fffe007 0xdffff0000ffffc00

def z906 : W := mkw 0x1ffffdbb0d92c003 0x63ffffb761b25800 0x7fffffffbfc7e007 0xeffffffff7f8fc00

def z907 : W := mkw 0x1ffffdbb0d92c003 0x63ffffb761b25800 0xffffffffdff8e007 0xfffffffffbff1c00

def z908 : W := mkw 0x19087dbb00000002 0x23210fb760000000 0x18007fff80000006 0x23000ffff0000000

def z909 : W := mkw 0x1ef7c9006db6c901 0xc3def9200db6d920 0xffff80007fffe007 0xdffff0000ffffc00

def z910 : W := mkw 0x1ffffdbb6d348003 0x63ffffb76da69000 0xdffffffffff80007 0xfbffffffffff0000

def z911 : W := mkw 0x1eb500006db6c001 0x43d6a0000db6d800 0xff3e00007fffe006 0xdfe7c0000ffffc00

def z912 : W := mkw 0x19087dbb60000902 0x23210fb76c000120 0x98007fffe0001fc6 0xb3000ffffc0003f8

def z913 : W := mkw 0x014afdbb00824002 0x20295fb760104800 0x68c7ffffb1c7e005 0xed18fffff638fc00

def z914 : W := mkw 0x86dbd8340d9bcb71 0x70db7b0681b3796e 0x47c1f83c1fc0fff9 0x28f83f0783f81fff

def z915 : W := mkw 0x1d806d406b400d80 0x83b00da80d6801b0 0x9fc079c06fc01fc6 0xb3f80f380df803f8

def z916 : W := mkw 0x1ffffdbb02000402 0x63ffffb760400080 0x9fffffffce000e07 0x73fffffff9c001c0

def z917 : W := mkw 0x1ff7ed9b6db6c003 0x63fefdb36db6d800 0x4fc78fdfbfc7e001 0x09f8f1fbf7f8fc00

def z918 : W := mkw 0x2000024494d3f0d8 0x04000048929a7e1b 0xe00000007ffff1f8 0x9c0000000ffffe3f

def z919 : W := mkw 0x2008126490cb72f8 0x0401024c92196e5f 0xf038702071fffffe 0xfe070e040e3fffff

def z920 : W := mkw 0xb86edaf9f0ee7ba8 0x370ddb5f3e1dcf75 0xd0f9f7c3d1f8ee03 0x1a1f3ef87a3f1dc0

def z921 : W := mkw 0x204282cd90c370d8 0x04085059b2186e1b 0x28c78fffa1c7f1f8 0x6518f1fff438fe3f

def z922 : W := mkw 0x1b7ffcbb00000000 0x236fff9760000000 0x1fffffff80000007 0x63fffffff0000000

def z923 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x3fffffff8000103f 0xe7fffffff0000207

def z924 : W := mkw 0x9cac5934602d0b70 0x33958b268c05a16e 0xb8fe79fc603f1ffe 0xf71fcf3f8c07e3ff

def z925 : W := mkw 0x010835bb00000002 0x202106b760000000 0x000007ff80000000 0x000000fff0000000

def z926 : W := mkw 0x06d380006db6c001 0x40da70000db6d800 0xf7f980007fffe007 0xdeff30000ffffc00

def z927 : W := mkw 0x61087fef92493ff8 0x8c210ffdf24927ff 0x00007fff80001ff8 0x20000ffff00003ff

def z928 : W := mkw 0x9cac5934692d0b70 0xb3958b268d25a16e 0xb83e783c603f1ffe 0xf707cf078c07e3ff

def z929 : W := mkw 0x021912209418b228 0x0043224412831645 0xf739f623de38fe3f 0xfee73ec47bc71fc7

def z930 : W := mkw 0x027f90bb00000002 0x604ff21760000000 0x003f8fff80000000 0x6007f1fff0000000

def z931 : W := mkw 0x9ffffdbb602c0b22 0x73ffffb76c058164 0xbfffffffe03f0e07 0xf7fffffffc07e1c0

def z932 : W := mkw 0xa000024490cb7bf8 0x1400004892196f7f 0x6000000031c7fff8 0x8c0000000638ffff

def z933 : W := mkw 0x19006e4072401d80 0x03200dc80e4803b0 0xdfc07fc07fc01fc7 0xbbf80ff80ff803f8

def z934 : W := mkw 0x1ce6c99900000002 0x639cd93320000000 0x08c78fdf80000001 0x0118f1fbf0000000

def z935 : W := mkw 0x1dc2ed8969824000 0x03b85db12d304800 0xffc7ffffffc7e007 0xfff8fffffff8fc00

def z936 : W := mkw 0x07f7a59b00000002 0x60fef4b360000000 0x07c787df80000001 0x00f8f0fbf0000000

def z937 : W := mkw 0x1ffffdbb6db6c903 0x63ffffb76db6d920 0xffffffffffffffc7 0xfffffffffffffff8

def z938 : W := mkw 0x01006d9b00000002 0x20200db360000000 0x00000fdf80000000 0x000001fbf0000000

def z939 : W := mkw 0x07dbfdbb00000002 0x60fb7fb760000000 0x17f9ffff80000007 0x62ff3ffff0000000

def z940 : W := mkw 0x9ef7c8106db6c901 0x73def9020db6d920 0xffff80007fffe007 0xdffff0000ffffc00

def z941 : W := mkw 0x1d887dbb6b000d02 0xa3b10fb76d6001a0 0x97007fffce000e02 0x32e00ffff9c001c0

def z942 : W := mkw 0x1ef7c9006db6c001 0x43def9200db6d800 0xffff89c07fffe007 0xdffff1380ffffc00

def z943 : W := mkw 0x1ffffdbb69824002 0x63ffffb76d304800 0xffffffffffc7e007 0xfffffffffff8fc00

def z944 : W := mkw 0x1ffffdbb00824002 0x63ffffb760104800 0x1fffffffa1c70007 0x63fffffff438e000

def z945 : W := mkw 0x1866808960240000 0x030cd0112c048000 0xb8ff8fffe03f0007 0xf71ff1fffc07e000

def z946 : W := mkw 0x1ffffdbb6d348003 0x63ffffb76da69000 0xbfffffffee3f0007 0xf7fffffffdc7e000

def z947 : W := mkw 0x6253824496dbf6f8 0x0c4a704892db7edf 0xffff80007fffffff 0xdffff0000fffffff

def z948 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0xfff87fc07ff81fc7 0xffff0ff80fff03f8

def z949 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0xb83e781c603f1ffa 0x9707cf038c07e3ff

def z950 : W := mkw 0x1ffffdbb0d108003 0x63ffffb761a21000 0x1fffffff8e000007 0x63fffffff1c00000

def z951 : W := mkw 0xbce6c9dd69e749d0 0xb79cd93bad3ce93a 0x08c609dc21c701c0 0x0118c13b8438e038

def z952 : W := mkw 0x07dbb5ab00000002 0x40fb76b560000000 0x1fffffff80000007 0x63fffffff0000000

def z953 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0xf73f80007fffe002 0xdee7f0000ffffc00

def z954 : W := mkw 0x1fbd7dbb6d348003 0x63f7afb76da69000 0x97387fffce380002 0x32e70ffff9c70000

def z955 : W := mkw 0x3ce68244f9e770d9 0x479cd0489f3cee1b 0x68c6000031c7f1f8 0x8d18c0000638fe3f

def z956 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0xffff8fc07fffe007 0xfffff1f80ffffc00

def z957 : W := mkw 0x5ffffdbb06188622 0x6bffffb760c310c4 0xffffffffde38ee07 0xfffffffffbc71dc0

def z958 : W := mkw 0x431936629658b6a8 0x086326cc52cb16d5 0xf739f623fff8ffff 0xfee73ec47fff1fff

def z959 : W := mkw 0x1dcafdbb00000002 0x23b95fb760000000 0x1fc7ffff80000007 0x63f8fffff0000000

def z960 : W := mkw 0x031934ab00000000 0x0063269560000000 0x1739ffff80000007 0x62e73ffff0000000

def z961 : W := mkw 0x0000499900000002 0x2000093320000000 0x00000fff80000000 0x200001fff0000000

def z962 : W := mkw 0x1de6ed9b00000002 0x63bcddb360000000 0x08c60fdf80000000 0x0118c1fbf0000000

def z963 : W := mkw 0x431936229618b628 0x086326c452c316c5 0xff3ffe3fde38fe3f 0xffe7ffc7fbc71fc7

def z964 : W := mkw 0x1da46f507b401d80 0xa3b48dea0f6803b0 0xdfc67fdc7fc01fc7 0xbbf8cffb8ff803f8

def z965 : W := mkw 0xa0000244f06d3bf8 0x140000489e0da77f 0xa0000000603f1ff8 0x940000000c07e3ff

def z966 : W := mkw 0x1ce6808969a64001 0x439cd0112d34c800 0x08c609dc21c70000 0x0118c13b8438e000

def z967 : W := mkw 0x1ffffdbb02000d02 0xe3ffffb7604001a0 0x1fffffff80000e07 0x63fffffff00001c0

def z968 : W := mkw 0x1f997dbb00000002 0x23f32fb760000000 0x1ff9ffff80000007 0x63ff3ffff0000000

def z969 : W := mkw 0x1c80000069000000 0x039000000d200000 0xdfc00fc07fc00007 0xbbf801f80ff80000

def z970 : W := mkw 0x0042808900000000 0x0008501120000000 0x00078fff80000000 0x6000f1fff0000000

def z971 : W := mkw 0x802c1034602d0b70 0x300582068c05a16e 0xb03e703c603f1ffe 0xf607ce078c07e3ff

def z972 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0xfffff0007ffffe07 0xfffffe000fffffc0

def z973 : W := mkw 0xb82c5a74f0ef7bf8 0x37058b4e9e1def7f 0xf038700071fffffa 0x9e070e000e3fffff

def z974 : W := mkw 0x5ffffdbb06188622 0x6bffffb760c310c4 0xbfffffffce381e3f 0xf7fffffff9c703c7

def z975 : W := mkw 0x1effd9bb00000002 0x63dffb3760000000 0x08ff8fff80000005 0x611ff1fff0000000

def z976 : W := mkw 0x006e90b900000000 0x200dd21720000000 0x08ff8fff80000005 0x611ff1fff0000000

def z977 : W := mkw 0x9fbd7d326d3c8b23 0x73f7afa64da79164 0x973870004e380e02 0x12e70e0009c701c0

def z978 : W := mkw 0x1ff7a58b6db6c003 0x43fef4b16db6d800 0xffff8fffffffe007 0xfffff1fffffffc00

def z979 : W := mkw 0x1deefdbb00000002 0x63bddfb760000000 0x1fc67fff80000007 0x23f8cffff0000000

def z980 : W := mkw 0x033d7dbb00000002 0x6067afb760000000 0x00387fff80000000 0x20070ffff0000000

def z981 : W := mkw 0x1ffffdbb04108002 0x63ffffb760821000 0x3fffffff8038e007 0x67fffffff0071c00

def z982 : W := mkw 0x1ff7ed9b00000002 0x63fefdb360000000 0x1fc7ffdf80000007 0x23f8fffbf0000000

def z983 : W := mkw 0x1ef7c99900000002 0x63def93320000000 0x1fff8fff80000007 0x63fff1fff0000000

def z984 : W := mkw 0x2000024490cb72f8 0x0400004892196e5f 0xe000000071fffff8 0x9c0000000e3fffff

def z985 : W := mkw 0x1ffffdbb69240002 0x63ffffb76d248000 0xffffffffffff0007 0xffffffffffffe000

def z986 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0xffff8623ffffe007 0xfffff0c47ffffc00

def z987 : W := mkw 0x1ffffdbb69a64003 0x63ffffb76d34c800 0xbfffffffe1ff0007 0xf7fffffffc3fe000

def z988 : W := mkw 0x2000024494f7f0d9 0x04000048929efe1b 0x6000000031fff1f8 0x8c000000063ffe3f

def z989 : W := mkw 0x1ffffdbb09000002 0x63ffffb761200000 0x5fffffff9fc00007 0x6bfffffff3f80000

def z990 : W := mkw 0x421910228418a228 0x0843220450831445 0xf739f023de38fe3f 0xfee73e047bc71fc7

def z991 : W := mkw 0x035bfdbb00000002 0x606b7fb760000000 0x0001ffff80000000 0x20003ffff0000000

def z992 : W := mkw 0x1ffffdbb09824003 0x63ffffb761304800 0x1fffffff81c00007 0x63fffffff0380000

def z993 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x08ffffff80000000 0x611ffffff0000000

def z994 : W := mkw 0x431934228618a628 0x0863268450c314c5 0xb739f023ce38fe3e 0xf6e73e0479c71fc7

def z995 : W := mkw 0x010026407b401d80 0x802004c80f6803b0 0xdfc07fc07fc01fc7 0xbbf80ff80ff803f8

def z996 : W := mkw 0x1ffffdbb6db6c003 0x63ffffb76db6d800 0x5fffffffbfc7e007 0x6bfffffff7f8fc00

def z997 : W := mkw 0x05806f401b401d80 0x80b00de8036803b0 0x4fc07fc03fc01fc5 0xa9f80ff807f803f8

def z998 : W := mkw 0x1ffffdbb0492c002 0x63ffffb760925800 0xffffffffffffe007 0xfffffffffffffc00

def z999 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0xf7ff80005fffe003 0x5efff0000bfffc00

def z1000 : W := mkw 0x20000244f9c370d8 0x040000489f386e1b 0xe00000007fc7f1f8 0x9c0000000ff8fe3f

def z1001 : W := mkw 0x1fffb5bb6db6c003 0x63fff6b76db6d800 0xffff87ffffffe007 0xdffff0fffffffc00

def z1002 : W := mkw 0x2000024490c370d8 0x0400004892186e1b 0x6800080031c7f1fc 0xad0001000638fe3f

def z1003 : W := mkw 0x031126009610b408 0x006224c012c21681 0xf739f623de38fe3f 0xfee73ec47bc71fc7

def z1004 : W := mkw 0x1ffffdbb6d92c003 0x63ffffb76db25800 0xdfffffffffc0e007 0xfbfffffffff81c00

def z1005 : W := mkw 0x1a3500006db6c001 0x0346a0000db6d800 0xff3f80007fffe007 0xdfe7f0000ffffc00

def z1006 : W := mkw 0x1deefdb900000000 0x23bddfb720000000 0x1fffffff80000007 0x63fffffff0000000

def z1007 : W := mkw 0x9ffffdbb6b2c0f22 0xf3ffffb76d6581e4 0x9fffffffce380e07 0x73fffffff9c701c0

def z1008 : W := mkw 0x1b3d7dbb00000002 0x2367afb760000000 0x1f3fffff80000007 0x63e7fffff0000000

def z1009 : W := mkw 0x61087fff924936fa 0x2c210ffff24926df 0x00007fff80001ff8 0x20000ffff00003ff

def z1010 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0xf8fe783c71ff1fff 0xff1fcf078e3fe3ff

def z1011 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0x9fc07fc06fc01fc2 0x33f80ff80df803f8

def z1012 : W := mkw 0x182c1024602d0270 0x030582048c05a04e 0xb83e783c603f1ffe 0xf707cf078c07e3ff

def z1013 : W := mkw 0x1fffb4ab6db6c001 0x43fff6956db6d800 0xffffffffffffe007 0xfffffffffffffc00

def z1014 : W := mkw 0x1ff7ed9b00000002 0x63fefdb360000000 0x0fc78fff80000005 0x61f8f1fff0000000

def z1015 : W := mkw 0x05cafdbb00000002 0x60b95fb760000000 0x00c07fff80000000 0x20180ffff0000000

def z1016 : W := mkw 0x1effd8b900000000 0x63dffb1720000000 0x1fffffff80000007 0x63fffffff0000000

def z1017 : W := mkw 0x0100258b00000002 0x002004b160000000 0x00000fff80000000 0x200001fff0000000

def z1018 : W := mkw 0x01006d8900000000 0x00200db120000000 0x00007fff80000000 0x20000ffff0000000

def z1019 : W := mkw 0x1ffffdbb04108002 0x63ffffb760821000 0x9fffffffce380007 0x73fffffff9c70000

def z1020 : W := mkw 0x037ffdbb00000002 0x606fffb760000000 0x08ffffff80000005 0x611ffffff0000000

def z1021 : W := mkw 0x204282cd90c370d8 0x04085059b2186e1b 0xffc78fffffc7f1ff 0xfff8f1fffff8fe3f

def z1022 : W := mkw 0x1ca400006db6c001 0x039480000db6d800 0xfffe00007fffe007 0xdfffc0000ffffc00

def z1023 : W := mkw 0x027f90bb04b6c003 0x604ff2176096d800 0x68ff8fffb1ffe005 0xed1ff1fff63ffc00

def z1024 : W := mkw 0x4108362292083628 0x082106c4524106c5 0x0000700000001e38 0x00000e00000003c7

def z1025 : W := mkw 0x1d8026407b401480 0x03b004c80f680290 0xdfc07fc07fc01fc7 0xbbf80ff80ff803f8

def z1026 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x0fc7ffff80000001 0x21f8fffff0000000

def z1027 : W := mkw 0x192c7dbb60240002 0x23258fb76c048000 0xb83e7fffe03f0006 0xf707cffffc07e000

def z1028 : W := mkw 0x992c7dbb602c0b22 0x33258fb76c058164 0x90387fffc0380e02 0x32070ffff80701c0

def z1029 : W := mkw 0x01006f4012401d80 0x80200de8024803b0 0x0000700000001fc0 0x00000e00000003f8

def z1030 : W := mkw 0x0042808900000000 0x0008501120000000 0x08c78fdf80000001 0x0118f1fbf0000000

def z1031 : W := mkw 0xdfbd7d326f3c8f20 0xbbf7afa64de791e4 0x973870004e380e02 0x12e70e0009c701c0

def z1032 : W := mkw 0x1842c88900000000 0x0308591120000000 0x18c7ffff80000007 0x6318fffff0000000

def z1033 : W := mkw 0x021100006db6c001 0x004220000db6d800 0xf73800007fffe002 0x9ee700000ffffc00

def z1034 : W := mkw 0x1842c88960000900 0x030859112c000120 0x98c7ffffe0001fc7 0xf318fffffc0003f8

def z1035 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x3fffffffa0070007 0xe7fffffff400e000

def z1036 : W := mkw 0x435bb4ab06188620 0x086b769560c310c4 0x9fffffffce380e07 0x73fffffff9c701c0

def z1037 : W := mkw 0x20000244f9c379d8 0x840000489f386f3b 0x6000000031c7f1f8 0x8c0000000638fe3f

def z1038 : W := mkw 0x058027407b401d80 0x80b004e80f6803b0 0xd7c077c07fc01fc7 0xbaf80ef80ff803f8

def z1039 : W := mkw 0xdffffdbb663c8f22 0x7bffffb76cc791e4 0x9fffffffce380e07 0x73fffffff9c701c0

def z1040 : W := mkw 0x2042824490c370d8 0x0408504892186e1b 0x6007800031c7f1f8 0xcc00f0000638fe3f

def z1041 : W := mkw 0x1ce6808900000000 0x439cd01120000000 0x08c78fff80000005 0x6118f1fff0000000

def z1042 : W := mkw 0x0042808900000000 0x0008501120000000 0x00c787ff80000001 0x4018f0fff0000000

def z1043 : W := mkw 0x01087dbb00000002 0x20210fb760000000 0x08067fff80000004 0x6100cffff0000000

def z1044 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x173fffff80000002 0x62e7fffff0000000

def z1045 : W := mkw 0x186ed8b960a64000 0x230ddb172c14c800 0xf8fffffff1ffe007 0xff1ffffffe3ffc00

def z1046 : W := mkw 0x1ffffdbb04b6c003 0x63ffffb76096d800 0x7fffffffb1ffe007 0xeffffffff63ffc00

def z1047 : W := mkw 0x8008583400090b70 0x30010b068001216e 0x0000700000001ff8 0x00000e00000003ff

def z1048 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0xdfc1ffe3ffc01fc7 0xfbf83ffc7ff803f8

def z1049 : W := mkw 0x1d806d406b400d80 0x83b00da80d6801b0 0x9fc07fc06fc00fc7 0x33f80ff80df801f8

def z1050 : W := mkw 0x1824000060240000 0x030480000c048000 0xb83e083c603f0006 0xf707c1078c07e000

def z1051 : W := mkw 0x3ef78244fff7fdd9 0xc7def0489ffeffbb 0xffff80007fffffff 0xdffff0000fffffff

def z1052 : W := mkw 0x1d806d406b400d80 0x83b00da80d6801b0 0xdfc079c07fc00fc7 0x9bf80f380ff801f8

def z1053 : W := mkw 0x20000244f9e770d9 0x040000489f3cee1b 0x6000000031c7f1f8 0x8c0000000638fe3f

def z1054 : W := mkw 0x0066809900000002 0x600cd01320000000 0x08c78fff80000005 0x6118f1fff0000000

def z1055 : W := mkw 0x431934228618a628 0x0863268450c314c5 0xb739f623ce38ee3f 0x76e73ec479c71dc7

def z1056 : W := mkw 0x0142a58b00000002 0x002854b160000000 0x08c78fff80000005 0x6118f1fff0000000

def z1057 : W := mkw 0x0142ed8900000000 0x00285db120000000 0x08c7ffff80000005 0x6118fffff0000000

def z1058 : W := mkw 0x06d380890d92c001 0x40da701121b25800 0x47c187c39fc0e001 0x08f830f873f81c00

def z1059 : W := mkw 0x20000244904130d8 0x040000489208261b 0x4000000031c011f8 0x880000000638023f

def z1060 : W := mkw 0x027780006db6c001 0x404ef0000db6d800 0xf73f80007fffe007 0xdee7f0000ffffc00

def z1061 : W := mkw 0x05806f407b401d80 0x80b00de80f6803b0 0xc7c07fc07fc01fc1 0xb8f80ff80ff803f8

def z1062 : W := mkw 0x1ffffdbb6dbec223 0x63ffffb76db7d844 0xfffffffffffffe3f 0xffffffffffffffc7

def z1063 : W := mkw 0x2000024490c370d8 0x0400004892186e1b 0x6000000011c7e038 0x0c0000000238fc07

def z1064 : W := mkw 0x035bb4ab0492c000 0x006b769560925800 0xffffffffffffe007 0xfffffffffffffc00

def z1065 : W := mkw 0x204282cd90c370d8 0x04085059b2186e1b 0x48c78fffb1c7f1f9 0x2918f1fff638fe3f

def z1066 : W := mkw 0x014ab4ab00000000 0x0029569560000000 0x08c7ffff80000005 0x6118fffff0000000

def z1067 : W := mkw 0x037ffdbb00000002 0x606fffb760000000 0x173fffff80000007 0x62e7fffff0000000

def z1068 : W := mkw 0x1ceed9b900000002 0x639ddb3720000000 0x18ffffff80000007 0x631ffffff0000000

def z1069 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0xffff88007ffff1c7 0xfffff1000ffffe38

def z1070 : W := mkw 0x431936229618b628 0x086326c452c316c5 0xf739f623de38ee3b 0x5ee73ec47bc71dc7

def z1071 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0x4fc07fc03fc01fc1 0x29f80ff807f803f8

def z1072 : W := mkw 0x01087dbb00000002 0x20210fb760000000 0x10387fff80000006 0x62070ffff0000000

def z1073 : W := mkw 0x0377ef4016f6dd81 0xc06efde802dedbb0 0x203fffc0003fffc0 0x6407fff80007fff8

def z1074 : W := mkw 0x03197dbb00000002 0x20632fb760000000 0x0039ffff80000000 0x60073ffff0000000

def z1075 : W := mkw 0x2042824490c370d8 0x0408504892186e1b 0x60c1800031c7f1f9 0x8c1830000638fe3f

def z1076 : W := mkw 0x07ffb5bb0db6c003 0x60fff6b761b6d800 0x67ff87ff9fffe001 0x4cfff0fff3fffc00

def z1077 : W := mkw 0x1ffffdbb00080222 0x63ffffb760010044 0x9fffffffc0380e07 0x73fffffff80701c0

def z1078 : W := mkw 0x6000024494dbf2f8 0x0c000048929b7e5f 0x6000000031fff1f8 0x8c000000063ffe3f

def z1079 : W := mkw 0x192c7dbb00000002 0x23258fb760000000 0x08067fff80000000 0x2100cffff0000000

def z1080 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x17f9ffff80000003 0x22ff3ffff0000000

def z1081 : W := mkw 0x1ef780896db6c001 0x43def0112db6d800 0xffff803fffffe007 0xdffff007fffffc00

def z1082 : W := mkw 0x000810bb00000002 0x2001021760000000 0x00000fff80000000 0x200001fff0000000

def z1083 : W := mkw 0x5ffffdbb04188222 0x6bffffb760831044 0x1fffffff80380007 0x63fffffff0070000

def z1084 : W := mkw 0x000858b900000000 0x20010b1720000000 0x00007fff80000000 0x20000ffff0000000

def z1085 : W := mkw 0x431936629658b6a8 0x086326cc52cb16d5 0xf739ffe3de38ffff 0xfee73ffc7bc71fff

def z1086 : W := mkw 0x204282cd92c374d8 0x04085059b2586e9b 0xe8c78fffffc7fffd 0xfd18f1fffff8ffff

def z1087 : W := mkw 0x20000244904130d8 0x040000489208261b 0x20000000200711f8 0x840000000400e23f

def z1088 : W := mkw 0x2042824490c370d8 0x0408504892186e1b 0x68c6000031c7f1f8 0x8d18c0000638fe3f

def z1089 : W := mkw 0x1ffffdbb69000002 0x63ffffb76d200000 0x9fffffffce000007 0x73fffffff9c00000

def z1090 : W := mkw 0xb8668244f0ef7bf8 0x170cd0489e1def7f 0xf8ff800071ffffff 0xdf1ff0000e3fffff

def z1091 : W := mkw 0xa0000244fdfffbf9 0x140000489fbfff7f 0xe00000007ffffff8 0x9c0000000fffffff

def z1092 : W := mkw 0x06f780006db6c001 0x40def0000db6d800 0xe7ff80007fffe001 0xdcfff0000ffffc00

def z1093 : W := mkw 0x1ff7ed896db6c001 0x43fefdb12db6d800 0xffffffffffffe007 0xfffffffffffffc00

def z1094 : W := mkw 0x9ffffdbb00080b22 0x73ffffb760010164 0x1fffffff80000e07 0x63fffffff00001c0

def z1095 : W := mkw 0x26d382449dd3f0d9 0x44da704893ba7e1b 0x67c180003fc7f1f9 0x8cf8300007f8fe3f

def z1096 : W := mkw 0x1a77800064b6c000 0x034ef0000c96d800 0xffff80007fffe007 0xdffff0000ffffc00

def z1097 : W := mkw 0x0042808900000000 0x0008501120000000 0x28c78fff8000103d 0xe518f1fff0000207

def z1098 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x1ffe7fff80000002 0x23ffcffff0000000

def z1099 : W := mkw 0x06d3808900000000 0x40da701120000000 0x0fc78fff80000005 0x61f8f1fff0000000

def z1100 : W := mkw 0x1ff7efc97ff6dd81 0xc3fefdf92ffedbb0 0xffffffffffffffc7 0xfffffffffffffff8

def z1101 : W := mkw 0x67d3a7cb9fd2f488 0x8cfa74f973fa5e91 0x47c187c39fc0e001 0x08f830f873f81c00

def z1102 : W := mkw 0x3ef7824490c370d8 0x47def04892186e1b 0x7fff800031c7f1ff 0xcffff0000638fe3f

def z1103 : W := mkw 0x004280896db6c001 0x000850112db6d800 0xe8c78fffffffe005 0xfd18f1fffffffc00

def z1104 : W := mkw 0x05806f401b401d80 0x80b00de8036803b0 0xd7c07fc05fc01fc7 0xbaf80ff80bf803f8

def z1105 : W := mkw 0x0042808900000000 0x0008501120000000 0x00c18fff80000001 0x201831fff0000000

def z1106 : W := mkw 0x1ff7a58b00000002 0x43fef4b160000000 0x1fff8fff80000007 0x63fff1fff0000000

def z1107 : W := mkw 0x1ef780000492c000 0x43def00000925800 0xffff80007fffe007 0xdffff0000ffffc00

def z1108 : W := mkw 0x2277824494f7f0d9 0x444ef048929efe1b 0x603f800031fff1f8 0xcc07f000063ffe3f

def z1109 : W := mkw 0x2142a68d92837458 0x042854d1b2506e8b 0xf707f63fde07fe3f 0xfee0fec7fbc0ffc7

def z1110 : W := mkw 0x1cc2c98900000000 0x0398593120000000 0x08c78fff80000005 0x6118f1fff0000000

def z1111 : W := mkw 0x182c583400090270 0x23058b068001204e 0xb83e783c603f1ffe 0xf707cf078c07e3ff

def z1112 : W := mkw 0x204282cd90c370d8 0x04085059b2186e1b 0x68c78fffb1c7e1f9 0x4d18f1fff638fc3f

def z1113 : W := mkw 0x1c804a4079401980 0x039009480f280330 0xdfc07fc07fc01fc7 0xbbf80ff80ff803f8

def z1114 : W := mkw 0x8008583400090b70 0x30010b068001216e 0xb83e783c603f1ffe 0xf707cf078c07e3ff

def z1115 : W := mkw 0x431936229618b628 0x086326c452c316c5 0xfff9f623fff8fe3f 0xffff3ec47fff1fc7

def z1116 : W := mkw 0x1d806f401b401d80 0x83b00de8036803b0 0x5fc07fc01fc01fc7 0x2bf80ff803f803f8

def z1117 : W := mkw 0x1ffffdbb6db6c003 0x63ffffb76db6d800 0xdfffffffdff8e007 0x7bfffffffbff1c00

def z1118 : W := mkw 0x192c7dbb00000002 0x23258fb760000000 0x10387fff80000002 0x22070ffff0000000

def z1119 : W := mkw 0x3d806f44fbc37dd8 0x87b00de89f786fbb 0xf70070007fc7fffa 0x9ee00e000ff8ffff

def z1120 : W := mkw 0x1ed380006d92c000 0x03da70000db25800 0xffff80007fffe007 0xdffff0000ffffc00

def z1121 : W := mkw 0x1a7fd8bb00000002 0x634ffb1760000000 0x18ffffff80000007 0x631ffffff0000000

def z1122 : W := mkw 0x0000008900000000 0x0000001120000000 0x08060fff80000004 0x6100c1fff0000000

def z1123 : W := mkw 0x1eff90bb6db6c003 0x63dff2176db6d800 0xffff8fffffffe007 0xfffff1fffffffc00

def z1124 : W := mkw 0x0042808900000000 0x0008501120000000 0x68c78fff9000e005 0xed18f1fff2001c00

def z1125 : W := mkw 0x0042c99900000002 0x2008593320000000 0x08c78fff80000005 0x6118f1fff0000000

def z1126 : W := mkw 0x1ffffdbb69000902 0x63ffffb76d200120 0xdfffffffffc01fc7 0xfbfffffffff803f8

def z1127 : W := mkw 0x982c5834602d0b70 0x33058b068c05a16e 0xf83ff83c703fffff 0xff07ff078e07ffff

def z1128 : W := mkw 0xa000024490493bf8 0x140000489209277f 0x0000000000001ff8 0x00000000000003ff

def z1129 : W := mkw 0x200002449bc374d8 0x8400004893786e9b 0x600000003fc7f1f8 0x8c00000007f8fe3f

def z1130 : W := mkw 0x1ffffdbb69a64003 0x63ffffb76d34c800 0x7fffffffb1c7e007 0xeffffffff638fc00

def z1131 : W := mkw 0x004a90bb00000002 0x2009521760000000 0x08c78fff80000005 0x6118f1fff0000000

def z1132 : W := mkw 0x9ffffdbb002c0222 0x73ffffb760058044 0x1fffffff80380007 0x63fffffff0070000

def z1133 : W := mkw 0x1ce6c99969a64003 0x639cd9332d34c800 0x68c78fffb1c7e005 0xed18f1fff638fc00

def z1134 : W := mkw 0x1ef780896db6c001 0x43def0112db6d800 0xffff89dc7fffe007 0xdffff13b8ffffc00

def z1135 : W := mkw 0x027f90bb00000002 0x604ff21760000000 0x00ff87ff80000001 0x401ff0fff0000000

def z1136 : W := mkw 0xa0000244f0e779d8 0x140000489e1cef3b 0x6000000031c7f1f8 0x8c0000000638fe3f

def z1137 : W := mkw 0x004ad8b900000000 0x20095b1720000000 0x08c7ffff80000005 0x6118fffff0000000

def z1138 : W := mkw 0x1fdbfdbb00000002 0x63fb7fb760000000 0x1fc1ffff80000007 0x23f83ffff0000000

def z1139 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x5fffffffb1c00007 0xebfffffff6380000

def z1140 : W := mkw 0x1ffffdbb6db6c003 0x63ffffb76db6d800 0xbfffffffce3fe007 0x77fffffff9c7fc00

def z1141 : W := mkw 0x204282cd90c370d8 0x04085059b2186e1b 0xf8c7fffff1c7ffff 0xff18fffffe38ffff

def z1142 : W := mkw 0x1da46f407b641d81 0xc3b48de80f6c83b0 0xdfc07fc07fc01fc7 0xbbf80ff80ff803f8

def z1143 : W := mkw 0x20000244f0e770d8 0x040000489e1cee1b 0xe000000071fff1f8 0x9c0000000e3ffe3f

def z1144 : W := mkw 0x1ffffdbb69000902 0xe3ffffb76d200120 0x1fffffff80000007 0x63fffffff0000000

def z1145 : W := mkw 0x431936229618b628 0x086326c452c316c5 0xb739f623ce38fe3a 0x76e73ec479c71fc7

def z1146 : W := mkw 0x05c2a58900000000 0x00b854b120000000 0x0fc78fff80000005 0x61f8f1fff0000000

def z1147 : W := mkw 0x2000024490c370d8 0x0400004892186e1b 0x4000000011c0f1f8 0x0800000002381e3f

def z1148 : W := mkw 0x1ef7808b6db6c003 0x43def0116db6d800 0xffff8003ffffe007 0xdffff0007ffffc00

def z1149 : W := mkw 0x06f780000db6c001 0x40def00001b6d800 0x6fff80003fffe005 0xcdfff00007fffc00

def z1150 : W := mkw 0x0042808900824000 0x0008501120104800 0x28c78fff8007e005 0x6518f1fff000fc00

def z1151 : W := mkw 0x037fb4bb00000002 0x606ff69760000000 0x1fffffff80000007 0x63fffffff0000000

def z1152 : W := mkw 0xbef78244fdfffbf9 0x57def0489fbfff7f 0xffff80007fffffff 0xdffff0000fffffff

def z1153 : W := mkw 0x3c800244f9c370d8 0x079000489f386e1b 0xffc000007fc7f1ff 0x9ff800000ff8fe3f

def z1154 : W := mkw 0x1ffffdbb00240002 0x63ffffb760048000 0x3fffffff803f0007 0x67fffffff007e000

def z1155 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0xdfc07fc07fc00fc3 0x1bf80ff80ff801f8

def z1156 : W := mkw 0x431936629658b6a8 0x086326cc52cb16d5 0xf7f9f7e3dff8fe3f 0xfeff3efc7bff1fc7

def z1157 : W := mkw 0x016efdbb00000002 0x602ddfb760000000 0x00067fff80000000 0x2000cffff0000000

def z1158 : W := mkw 0x03197dbb04108002 0x20632fb760821000 0xf739ffffde38e007 0xfee73ffffbc71c00

def z1159 : W := mkw 0x07d3a58b0d92c003 0x40fa74b161b25800 0x6fc78fffbfc7e005 0xedf8f1fff7f8fc00

def z1160 : W := mkw 0x01006f4012401d80 0x80200de8024803b0 0xdfc07fc07fc01fc7 0xbbf80ff80ff803f8

def z1161 : W := mkw 0x196efdbb00000002 0x232ddfb760000000 0x18ffffff80000007 0x631ffffff0000000

def z1162 : W := mkw 0x1d806d8900000000 0x03b00db120000000 0x1fc07fff80000007 0x23f80ffff0000000

def z1163 : W := mkw 0x06d380000d92c001 0x40da700001b25800 0xffff80007fffe007 0xdffff0000ffffc00

def z1164 : W := mkw 0x1ffffdbb00080222 0x63ffffb760010044 0x3fffffff8038003f 0x67fffffff0070007

def z1165 : W := mkw 0x0042808900000000 0x0008501120000000 0x08c78fffa00011c5 0xe118f1fff4000238

def z1166 : W := mkw 0x1ffffdbb69240003 0x63ffffb76d248000 0x1fffffff80000007 0x63fffffff0000000

def z1167 : W := mkw 0x1824480460250950 0x030489008c04a12a 0xb83e783c603f1ffe 0xf707cf078c07e3ff

def z1168 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0xbfffffffc0380007 0xf7fffffff8070000

def z1169 : W := mkw 0x38240244f0e770d8 0x070480489e1cee1b 0xf83e000071fff1fe 0xdf07c0000e3ffe3f

def z1170 : W := mkw 0x0211000004108000 0x0042200000821000 0xf7398623de38e007 0xfee730c47bc71c00

def z1171 : W := mkw 0x6000024496d3f4d8 0x0c00004892da7e9b 0x600000003fc7f1f8 0x8c00000007f8fe3f

def z1172 : W := mkw 0x025b90ab00000000 0x004b721560000000 0x08ff8fff80000005 0x611ff1fff0000000

def z1173 : W := mkw 0x1ffffdbb64b6c003 0x63ffffb76c96d800 0xbfffffffe03fe007 0xf7fffffffc07fc00

def z1174 : W := mkw 0x01087dbb00080222 0x20210fb760010044 0xb0387fffc0381e3e 0xf6070ffff80703c7

def z1175 : W := mkw 0x2000024490c370d8 0x0400004892186e1b 0x200000000007f1f8 0x040000000000fe3f

def z1176 : W := mkw 0x27d3a7c99fd2f489 0xc4fa74f933fa5e91 0x47c187c39fc0e001 0x08f830f873f81c00

def z1177 : W := mkw 0x1ffffdbb0492c003 0x63ffffb760925800 0x1fffffff8000e007 0x63fffffff0001c00

def z1178 : W := mkw 0x1ffffdbb04108002 0x63ffffb760821000 0x5fffffff9e00e007 0x6bfffffff3c01c00

def z1179 : W := mkw 0x03197dbb00000002 0x20632fb760000000 0x17387fff80000002 0x22e70ffff0000000

def z1180 : W := mkw 0x5ffffdbb06108402 0x6bffffb760c21080 0x1fffffff8e000007 0x63fffffff1c00000

def z1181 : W := mkw 0x1ce6800069a64000 0x039cd0000d34c800 0xffff80007fffe007 0xdffff0000ffffc00

def z1182 : W := mkw 0x1ffffdbb69a64003 0x63ffffb76d34c800 0xdfffffffffc70007 0xfbfffffffff8e000

def z1183 : W := mkw 0x01087dbb00000902 0x20210fb760000120 0x00007fff80001fc0 0x20000ffff00003f8

def z1184 : W := mkw 0x431936229618b628 0x086326c452c316c5 0xff39fe23fe38ffff 0xffe73fc47fc71fff

def z1185 : W := mkw 0x60000244ffdbfff8 0x8c0000489ffb7fff 0xe00000007ffffff8 0x9c0000000fffffff

def z1186 : W := mkw 0x9ffffdbb602c0b22 0x73ffffb76c058164 0x9fffffffe0381fc7 0xf3fffffffc0703f8

def z1187 : W := mkw 0x2000024492c374d8 0x0400004892586e9b 0xe00000007fc7fff8 0x9c0000000ff8ffff

def z1188 : W := mkw 0x004a90a900000000 0x0009521520000000 0x18ffffff80000007 0x631ffffff0000000

def z1189 : W := mkw 0x1d806f407b641d80 0x83b00de80f6c83b0 0xffc07fc07fff1fc7 0xbff80ff80fffe3f8

def z1190 : W := mkw 0x0042808900000000 0x0008501120000000 0x28c78fffa0070005 0xe518f1fff400e000

def z1191 : W := mkw 0x9cac5834692d0b70 0x33958b068d25a16e 0xbf3e783c6e3f1ffe 0xf7e7cf078dc7e3ff

def z1192 : W := mkw 0x5ffffdbb6f188f22 0xebffffb76de311e4 0x9fffffffce380e07 0x73fffffff9c701c0

def z1193 : W := mkw 0x5fffb6abffbef629 0x4bfff6d57ff7dec5 0xfffffffffffffe3f 0xffffffffffffffc7

def z1194 : W := mkw 0x1ff7ed9b6db6c003 0x63fefdb36db6d800 0xffff8fdfffffe007 0xdffff1fbfffffc00

def z1195 : W := mkw 0x01087dbb00000002 0x20210fb760000000 0x08c07fff80000005 0x21180ffff0000000

def z1196 : W := mkw 0x43197dbb06188622 0x28632fb760c310c4 0x97387fffce380e02 0x32e70ffff9c701c0

def z1197 : W := mkw 0x06d380890d92c001 0x40da701121b25800 0x4fc78fff9fc0e005 0x69f8f1fff3f81c00

def z1198 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x17fff7ff80000003 0x42fffefff0000000

def z1199 : W := mkw 0x0353a48b00000000 0x006a749160000000 0x0fc78fff80000005 0x61f8f1fff0000000

def z1200 : W := mkw 0x1deefdbb00000002 0x63bddfb760000000 0x18fe7fff80000006 0x631fcffff0000000

def z1201 : W := mkw 0x802c5834002d0b70 0x30058b068005a16e 0x283e783c203f1ffc 0xe507cf078407e3ff

def z1202 : W := mkw 0x1d887dbb69000002 0x23b10fb76d200000 0xdfc07fffffc00007 0xbbf80ffffff80000

def z1203 : W := mkw 0x1ffffdbb6fb6cd03 0xe3ffffb76df6d9a0 0xffffffffffffee07 0xfffffffffffffdc0

def z1204 : W := mkw 0x2211024494d3f0d8 0x04422048929a7e1b 0xf73980007ffff1ff 0xdee730000ffffe3f

def z1205 : W := mkw 0x9ffffdbb602c0b22 0x73ffffb76c058164 0xbfffffffc0381e3f 0xf7fffffff80703c7

def z1206 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0xd7c07fc05fc01fc3 0x3af80ff80bf803f8

def z1207 : W := mkw 0x0142a48900000000 0x0028549120000000 0x1fc7ffff80000007 0x63f8fffff0000000

def z1208 : W := mkw 0x9ffffdbb6dbecb23 0x73ffffb76db7d964 0xffffffffffffee07 0xfffffffffffffdc0

def z1209 : W := mkw 0x431937629658b6a8 0x886326ec52cb16d5 0xf739f7e3de38fe3f 0xfee73efc7bc71fc7

def z1210 : W := mkw 0x1dac7dbb00000002 0x23b58fb760000000 0x1ffe7fff80000007 0x63ffcffff0000000

def z1211 : W := mkw 0x421912629458b2a8 0x0843224c528b1655 0x68f98fe3b1f8f1fd 0xed1f31fc763f1e3f

def z1212 : W := mkw 0x1d806f4012401480 0x03b00de802480290 0xdfc07fc07fc01fc7 0xbbf80ff80ff803f8

def z1213 : W := mkw 0x1da46f407b641d80 0x83b48de80f6c83b0 0xdfc67fc07fc71fc7 0xbbf8cff80ff8e3f8

def z1214 : W := mkw 0x1ffffdbb00080222 0x63ffffb760010044 0x1fffffff80001e3f 0x63fffffff00003c7

def z1215 : W := mkw 0x07ffb5bb00000002 0x60fff6b760000000 0x17fff7ff80000007 0x62fffefff0000000

def z1216 : W := mkw 0x20000244fb413dd8 0x840000489f6827bb 0xc00000007fc01ff8 0x980000000ff803ff

def z1217 : W := mkw 0x2000024490c370d8 0x0400004892186e1b 0x6001800031c7f1fd 0xcc0030000638fe3f

def z1218 : W := mkw 0x025380006db6c001 0x004a70000db6d800 0xffff80007fffe007 0xdffff0000ffffc00

def z1219 : W := mkw 0x1d806f40fb403d88 0x83b00de81f6807b1 0xdfc1ffc3ffc0ffc7 0xbbf83ff87ff81ff8

def z1220 : W := mkw 0x1ffffdbb60a64002 0x63ffffb76c14c800 0xfffffffff1ffe007 0xfffffffffe3ffc00

def z1221 : W := mkw 0x1de6ed9900000002 0x63bcddb320000000 0x1fc7ffff80000007 0x63f8fffff0000000

def z1222 : W := mkw 0x20000244f0c379d8 0x040000489e186f3b 0xe000000071c7fff8 0x9c0000000e38ffff

def z1223 : W := mkw 0x1fbd7dbb00000002 0x63f7afb760000000 0x1739ffff80000007 0x62e73ffff0000000

def z1224 : W := mkw 0x431936229618b628 0x086326c452c316c5 0xd739f623de38fe3b 0x3ae73ec47bc71fc7

def z1225 : W := mkw 0x1ffffdbb04348003 0x63ffffb760869000 0x1fffffff80380007 0x63fffffff0070000

def z1226 : W := mkw 0x1ffffdbb00824002 0x63ffffb760104800 0x5fffffff91c0e007 0x6bfffffff2381c00

def z1227 : W := mkw 0x1ffffdbb6d348003 0x63ffffb76da69000 0xffffffffde38e007 0xfffffffffbc71c00

def z1228 : W := mkw 0x81087dbb00080b22 0x30210fb760010164 0x00007fff80000e00 0x20000ffff00001c0

def z1229 : W := mkw 0x035bfdbb00000002 0x206b7fb760000000 0x1fffffff80000007 0x63fffffff0000000

def z1230 : W := mkw 0x1fd3ed8b00000002 0x43fa7db160000000 0x1fc7ffff80000007 0x63f8fffff0000000

def z1231 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0x6fff80003fffe001 0x4dfff00007fffc00

def z1232 : W := mkw 0x1ffffdbb60000902 0x63ffffb76c000120 0x1fffffffa00001c7 0x63fffffff4000038

def z1233 : W := mkw 0xa27f90bd84bfe279 0x744ff217b097fc4f 0x203f803f803fe038 0x4407f007f007fc07

def z1234 : W := mkw 0x0277808900000000 0x404ef01120000000 0x08ff8fff80000005 0x611ff1fff0000000

def z1235 : W := mkw 0x2000024490c370d8 0x0400004892186e1b 0x6806000031c7f1fc 0xcd00c0000638fe3f

def z1236 : W := mkw 0x204282cd90c370d8 0x04085059b2186e1b 0xf8ff8ffff1fff1ff 0xff1ff1fffe3ffe3f

def z1237 : W := mkw 0x1d806f407b401d80 0x83b00de80f6803b0 0xffc07fe07fc01fff 0xfff80ffc0ff803ff

def z1238 : W := mkw 0x1ef7c8006db6c901 0x43def9000db6d920 0xfffff0007fffee07 0xdffffe000ffffdc0

def z1239 : W := mkw 0x1fbd7dbb00000002 0x63f7afb760000000 0x1f3e7fff80000006 0x63e7cffff0000000

def z1240 : W := mkw 0x627f90bf849be27a 0x6c4ff217f0937c4f 0x203f803f803fe038 0x4407f007f007fc07

def z1241 : W := mkw 0x07ffb5bb00000002 0x60fff6b760000000 0x0fff8fff80000005 0x61fff1fff0000000

def z1242 : W := mkw 0x1ef780006db6c001 0x43def0000db6d800 0xdfff80007fffe003 0x1bfff0000ffffc00

def z1243 : W := mkw 0xe0000244f6fffff8 0x1c0000489edfffff 0xe00000007ffffff8 0x9c0000000fffffff

def z1244 : W := mkw 0x1ffffdbb0b000402 0xe3ffffb761600080 0x1fffffff8e000007 0x63fffffff1c00000

def z1245 : W := mkw 0x07fffdbb00000002 0x60ffffb760000000 0x07ffffff80000001 0x60fffffff0000000

def z1246 : W := mkw 0x3ce6c9cd69e749d1 0xc79cd939ad3ce93a 0x08c609dc21c701c0 0x0118c13b8438e038

def z1247 : W := mkw 0x1ffffdbb00000002 0x63ffffb760000000 0x1fffffffa00011c7 0xe3fffffff4000238

def z1248 : W := mkw 0x1da46f407b641d80 0x83b48de80f6c83b0 0xdff87fc07ff81fc7 0xbbff0ff80fff03f8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z7,z4,z5,z6]),(0,[z8,z1,z2,z3,z4,z5,z6]),(0,[z9,z10,z2,z3,z4,z5,z6]),(0,[z1,z3,z11,z4,z12,z5,z6]),(0,[z13,z1,z2,z4,z5,z14,z6]),(0,[z1,z15,z3,z16,z4,z5,z6])],[(0,[z1,z2,z3,z17,z4,z5,z6]),(0,[z18,z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z3,z4,z20,z21,z6]),(1,[z1,z2,z3,z22,z5,z23]),(0,[z24,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z25,z5,z6])],[(0,[z26,z1,z2,z3,z4,z5,z6]),(0,[z13,z1,z2,z4,z5,z27,z6]),(0,[z13,z1,z2,z4,z5,z6,z28]),(0,[z1,z2,z3,z4,z5,z29,z6]),(0,[z30,z1,z31,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z32])],[(0,[z13,z1,z2,z4,z33,z5,z6]),(0,[z10,z1,z2,z34,z4,z5,z6]),(0,[z35,z1,z2,z11,z4,z5,z6]),(0,[z13,z36,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z37,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z38])],[(0,[z39,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z40,z3,z4,z5,z6]),(0,[z1,z2,z11,z11,z4,z5,z6]),(0,[z13,z41,z1,z2,z4,z5,z6]),(0,[z42,z41,z1,z3,z4,z5,z6]),(0,[z43,z44,z1,z2,z4,z5,z6]),(0,[z44,z1,z2,z4,z45,z5,z6]),(0,[z1,z2,z46,z19,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z47])],[(0,[z48,z1,z2,z3,z4,z5,z6]),(0,[z49,z44,z1,z2,z4,z5,z6]),(0,[z1,z2,z11,z4,z5,z50,z6]),(0,[z13,z1,z2,z4,z20,z5,z6]),(0,[z51,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z52,z6]),(0,[z1,z2,z3,z53,z4,z5,z6])],[(0,[z1,z2,z3,z4,z54,z5,z6]),(0,[z1,z2,z11,z4,z5,z21,z6]),(0,[z36,z55,z1,z3,z4,z5,z6]),(0,[z1,z2,z19,z4,z5,z6,z56]),(0,[z1,z2,z19,z4,z57,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z58]),(0,[z59,z1,z2,z3,z4,z6,z60])]],
   [[(0,[z49,z1,z2,z61,z4,z5,z6]),(0,[z10,z2,z3,z4,z5,z21,z6]),(1,[z13,z1,z2,z4,z5,z6]),(0,[z1,z62,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z63]),(0,[z1,z2,z3,z4,z64,z5,z6]),(0,[z1,z2,z3,z4,z65,z5,z6])],[(0,[z1,z2,z3,z4,z66,z5,z6]),(0,[z13,z1,z2,z4,z5,z6,z60]),(0,[z67,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z68]),(0,[z1,z2,z19,z69,z4,z5,z6])],[(0,[z70,z1,z2,z3,z4,z5,z6]),(0,[z71,z1,z2,z3,z4,z5,z6]),(0,[z72,z73,z1,z2,z4,z5,z6]),(0,[z74,z1,z2,z3,z4,z5,z75]),(1,[z13,z1,z11,z4,z5,z6]),(0,[z76,z1,z2,z3,z4,z5,z6]),(0,[z77,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z19,z4,z5,z78,z6]),(0,[z79,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z44,z1,z2,z80,z4,z5,z6]),(0,[z1,z81,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z82,z5,z6]),(0,[z83,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z84,z4,z5,z6]),(0,[z85,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z11,z4,z5,z86,z6]),(0,[z87,z1,z2,z88,z4,z5,z6]),(0,[z43,z1,z2,z3,z5,z78,z6]),(0,[z1,z2,z3,z4,z5,z89,z6])],[(0,[z1,z2,z3,z4,z5,z90,z6]),(1,[z1,z2,z91,z4,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z92,z6])]],
   [[(0,[z44,z13,z1,z2,z4,z5,z6]),(0,[z44,z1,z2,z93,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z94,z6])],[(0,[z1,z2,z3,z95,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z96]),(0,[z1,z97,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z98,z4,z5,z6]),(0,[z99,z1,z2,z3,z4,z5,z6]),(1,[z100,z1,z2,z4,z5,z6])],[(0,[z101,z1,z2,z3,z4,z5,z6]),(0,[z102,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z103,z5,z6]),(0,[z44,z42,z1,z2,z4,z5,z6]),(1,[z44,z1,z104,z4,z5,z6]),(0,[z1,z2,z19,z4,z5,z23,z6])],[(0,[z72,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z105]),(0,[z106,z1,z2,z3,z4,z5,z6])],[(0,[z49,z107,z1,z2,z4,z5,z6]),(0,[z108,z1,z2,z3,z4,z5,z6]),(0,[z13,z73,z1,z2,z4,z5,z6]),(0,[z1,z2,z11,z19,z4,z5,z6]),(1,[z1,z2,z93,z19,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z109]),(0,[z1,z2,z3,z4,z5,z110,z6]),(0,[z1,z2,z3,z4,z5,z6,z111])],[],[(0,[z1,z112,z2,z3,z4,z5,z6]),(0,[z36,z1,z2,z11,z4,z5,z6]),(0,[z113,z1,z3,z4,z114,z5,z6]),(1,[z87,z1,z3,z12,z5,z6]),(0,[z1,z2,z115,z19,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z116,z6]),(1,[z1,z2,z117,z4,z5,z6])],[(0,[z44,z118,z1,z2,z4,z5,z6]),(0,[z1,z2,z11,z16,z4,z5,z6]),(0,[z55,z1,z2,z3,z4,z114,z6]),(0,[z24,z1,z2,z4,z5,z23,z6])]],
   [[(0,[z119,z1,z2,z3,z4,z5,z6]),(0,[z120,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z121,z6]),(0,[z122,z1,z2,z3,z4,z5,z6]),(0,[z123,z1,z2,z3,z4,z5,z6]),(0,[z124,z1,z2,z19,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z125,z6]),(0,[z1,z2,z3,z4,z5,z6,z126]),(0,[z1,z15,z2,z11,z4,z5,z6]),(0,[z44,z1,z2,z4,z12,z5,z6])],[(0,[z9,z1,z2,z3,z33,z5,z6]),(0,[z13,z1,z2,z4,z127,z5,z6]),(0,[z1,z2,z3,z4,z5,z128,z6]),(0,[z87,z1,z3,z4,z12,z5,z6]),(0,[z44,z1,z2,z4,z64,z5,z6]),(1,[z129,z1,z2,z3,z4,z5]),(0,[z59,z1,z2,z3,z4,z5,z6])],[(0,[z124,z30,z1,z2,z4,z5,z6])],[(0,[z48,z130,z1,z3,z4,z5,z6]),(0,[z48,z1,z2,z7,z4,z5,z6]),(0,[z131,z1,z2,z3,z4,z5,z6])],[(0,[z2,z3,z132,z4,z33,z5,z6]),(0,[z118,z2,z3,z4,z33,z5,z6]),(0,[z1,z2,z93,z19,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z133,z6]),(0,[z134,z1,z2,z3,z4,z5,z6])],[(0,[z135,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z136,z6]),(0,[z1,z2,z3,z4,z5,z6,z137]),(0,[z0,z13,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z138,z4,z5,z6]),(0,[z1,z2,z3,z22,z4,z5,z6])],[(0,[z118,z1,z2,z3,z4,z127,z6]),(0,[z1,z2,z3,z4,z5,z139,z6]),(0,[z1,z2,z140,z3,z4,z5,z6]),(0,[z1,z2,z19,z4,z5,z6,z38])]],
   [[(0,[z141,z1,z2,z3,z4,z5,z6]),(0,[z142,z73,z1,z3,z4,z5,z6]),(0,[z30,z1,z2,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z143,z6]),(1,[z144,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z145,z6])],[(0,[z1,z2,z3,z146,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z147,z6]),(0,[z1,z2,z3,z4,z5,z148,z6]),(0,[z129,z1,z2,z3,z4,z5,z6]),(0,[z1,z149,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z132,z4,z5,z6]),(0,[z43,z1,z2,z11,z4,z5,z6]),(0,[z42,z1,z3,z4,z5,z50,z6]),(0,[z1,z2,z150,z3,z4,z5,z6]),(0,[z44,z1,z104,z2,z4,z5,z6])],[(0,[z49,z1,z2,z11,z4,z5,z6]),(0,[z73,z2,z3,z4,z5,z6,z137]),(0,[z1,z2,z3,z4,z151,z5,z6]),(0,[z36,z1,z2,z3,z4,z152,z6]),(0,[z1,z2,z153,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z75,z6]),(0,[z73,z1,z2,z3,z4,z5,z137]),(0,[z13,z1,z2,z4,z114,z5,z6]),(0,[z1,z2,z3,z4,z5,z152,z6])],[(0,[z154,z1,z2,z3,z4,z5,z6]),(0,[z113,z13,z1,z3,z4,z5,z6]),(0,[z155,z1,z2,z3,z4,z5,z6]),(0,[z1,z156,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z157]),(0,[z13,z1,z2,z4,z158,z5,z6])],[(0,[z1,z2,z3,z4,z5,z50,z137]),(0,[z1,z2,z11,z4,z5,z6,z159]),(0,[z160,z1,z2,z3,z4,z5,z6]),(0,[z161,z55,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z162,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z163])]],
   [[(0,[z13,z1,z164,z2,z4,z5,z6]),(0,[z1,z165,z2,z3,z4,z5,z6]),(0,[z166,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z34,z4,z5,z6]),(0,[z1,z2,z11,z4,z167,z5,z6]),(0,[z1,z2,z3,z4,z5,z168,z6]),(0,[z44,z124,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z169]),(0,[z100,z1,z2,z4,z20,z5,z6])],[(0,[z10,z1,z2,z3,z132,z5,z6]),(0,[z1,z2,z3,z4,z5,z170,z6]),(0,[z1,z2,z3,z171,z4,z5,z6]),(0,[z172,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z27,z6,z60])],[(0,[z1,z2,z3,z4,z5,z6,z173]),(0,[z87,z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z174]),(0,[z1,z2,z3,z4,z5,z175,z6]),(0,[z176,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z11,z4,z177,z5,z6]),(0,[z13,z30,z1,z2,z4,z5,z6]),(0,[z178,z1,z2,z3,z4,z5,z6])],[(0,[z179,z1,z2,z3,z4,z5,z6]),(0,[z44,z48,z1,z2,z4,z5,z6]),(0,[z180,z1,z2,z3,z4,z5,z6]),(1,[z181,z1,z2,z4,z5,z6]),(0,[z182,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z183])],[(0,[z1,z2,z3,z184,z4,z5,z6]),(0,[z1,z2,z11,z4,z5,z14,z6]),(0,[z87,z1,z2,z185,z4,z5,z6]),(0,[z1,z2,z3,z22,z4,z5,z23])],[(0,[z2,z3,z4,z5,z75,z6,z137]),(0,[z44,z1,z2,z4,z5,z6,z137]),(0,[z55,z1,z2,z11,z4,z5,z6]),(0,[z13,z1,z186,z2,z4,z5,z6]),(0,[z13,z1,z2,z4,z45,z5,z6]),(0,[z44,z1,z2,z22,z4,z5,z6]),(0,[z30,z1,z2,z19,z4,z5,z6]),(0,[z187,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z44,z188,z1,z2,z4,z5,z6]),(1,[z1,z11,z4,z114,z5,z6]),(0,[z1,z2,z3,z4,z189,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z190])],[(0,[z1,z2,z11,z4,z5,z27,z6]),(0,[z1,z2,z11,z4,z5,z6,z28]),(0,[z43,z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z19,z4,z5,z116,z6])],[(0,[z191,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z11,z4,z33,z5,z6]),(1,[z1,z2,z34,z4,z5,z6]),(1,[z74,z2,z3,z4,z5,z75]),(0,[z192,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z193,z5,z6])],[(0,[z44,z1,z2,z132,z4,z5,z6]),(0,[z118,z2,z3,z4,z127,z5,z6]),(1,[z1,z2,z171,z4,z5,z6]),(1,[z1,z91,z3,z4,z5,z6]),(0,[z194,z1,z3,z4,z5,z78,z6])],[(0,[z10,z1,z2,z11,z4,z5,z6]),(0,[z195,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z11,z4,z20,z5,z6]),(0,[z1,z2,z3,z196,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z197]),(0,[z42,z198,z1,z2,z4,z5,z6])],[(0,[z48,z2,z80,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z199,z6]),(0,[z113,z1,z3,z4,z12,z5,z6])],[(0,[z1,z164,z2,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z200]),(0,[z1,z2,z3,z4,z201,z5,z6])],[(0,[z18,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z202,z6]),(0,[z203,z1,z2,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z204,z5,z6]),(0,[z205,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z206,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z207,z5,z6]),(0,[z1,z2,z11,z4,z5,z6,z60]),(0,[z59,z13,z1,z2,z4,z5,z6]),(1,[z208,z2,z3,z4,z5,z6]),(1,[z209,z2,z3,z4,z5,z6])],[(0,[z1,z2,z19,z4,z5,z6,z137]),(0,[z1,z2,z210,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z211,z6]),(0,[z1,z2,z3,z4,z5,z6,z212]),(0,[z1,z2,z3,z4,z213,z5,z6]),(0,[z1,z2,z19,z22,z4,z5,z6]),(0,[z59,z1,z2,z153,z4,z5,z6])],[(0,[z13,z13,z1,z2,z4,z5,z6]),(0,[z13,z1,z2,z93,z4,z5,z6])],[(0,[z130,z2,z80,z3,z4,z5,z6]),(0,[z9,z1,z2,z3,z4,z214,z6]),(0,[z44,z1,z91,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z215,z78,z6]),(0,[z1,z2,z3,z4,z158,z5,z27])],[(0,[z41,z1,z2,z11,z4,z5,z6]),(0,[z13,z42,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z216,z4,z5,z6]),(0,[z55,z1,z2,z3,z4,z152,z6])],[(0,[z217,z1,z2,z3,z4,z5,z6]),(0,[z9,z18,z2,z3,z4,z5,z6]),(0,[z1,z2,z19,z132,z4,z5,z6]),(0,[z218,z1,z2,z3,z4,z5,z6]),(0,[z13,z55,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z219])],[(0,[z130,z1,z80,z3,z4,z5,z6]),(0,[z1,z2,z80,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z220]),(0,[z221,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z222,z3,z4,z5,z6])],[(0,[z9,z13,z1,z2,z4,z5,z6]),(0,[z1,z2,z19,z4,z5,z75,z6]),(0,[z223,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z19,z4,z5,z152,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z224,z6]),(0,[z44,z1,z2,z4,z5,z6,z56]),(0,[z1,z2,z3,z69,z4,z78,z6])],[(0,[z188,z48,z2,z3,z4,z5,z6]),(0,[z13,z118,z1,z2,z4,z5,z6]),(0,[z74,z1,z2,z11,z4,z5,z6]),(0,[z44,z1,z2,z3,z19,z5,z6])],[(0,[z118,z10,z2,z3,z4,z5,z6])],[(0,[z225,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z226,z4,z5,z6]),(0,[z227,z1,z2,z3,z4,z5,z6]),(0,[z1,z228,z2,z3,z4,z5,z6]),(0,[z229,z1,z2,z3,z4,z5,z6]),(0,[z13,z1,z2,z4,z12,z5,z6]),(0,[z1,z2,z230,z3,z4,z5,z6]),(0,[z155,z41,z2,z3,z4,z5,z6]),(0,[z44,z1,z2,z69,z4,z5,z6])],[(0,[z231,z1,z2,z3,z4,z5,z6]),(0,[z44,z1,z2,z4,z5,z78,z6]),(0,[z1,z2,z232,z3,z4,z5,z6]),(0,[z233,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z234,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z235,z6]),(0,[z1,z164,z2,z19,z4,z5,z6]),(0,[z1,z2,z3,z4,z236,z5,z6]),(0,[z181,z1,z2,z16,z4,z5,z6]),(1,[z41,z1,z3,z4,z5,z159]),(1,[z44,z1,z2,z4,z5,z6]),(1,[z1,z31,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z237])],[(0,[z113,z1,z2,z19,z4,z5,z6]),(0,[z238,z44,z1,z2,z4,z5,z6]),(0,[z124,z1,z2,z3,z4,z5,z116]),(0,[z59,z1,z2,z117,z4,z5,z6])],[]],
   [[(0,[z1,z2,z11,z4,z127,z5,z6]),(0,[z144,z1,z15,z2,z4,z5,z6]),(0,[z30,z1,z2,z3,z4,z14,z6]),(0,[z1,z2,z3,z4,z239,z5,z6]),(1,[z194,z1,z3,z4,z5,z6])],[(0,[z188,z1,z2,z11,z4,z5,z6]),(0,[z49,z107,z2,z3,z4,z5,z6]),(1,[z72,z1,z2,z4,z5,z6]),(0,[z161,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z47,z56])],[(0,[z240,z1,z2,z3,z4,z5,z6]),(0,[z18,z2,z3,z132,z4,z5,z6]),(0,[z1,z2,z3,z4,z241,z5,z6]),(0,[z242,z1,z2,z3,z4,z5,z6]),(0,[z44,z1,z243,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z244,z6]),(0,[z209,z1,z2,z3,z4,z5,z6])],[(0,[z13,z191,z1,z2,z4,z5,z6]),(0,[z245,z1,z2,z11,z4,z5,z6]),(0,[z179,z13,z1,z2,z4,z5,z6]),(0,[z41,z1,z2,z19,z4,z5,z6]),(0,[z44,z1,z2,z4,z5,z23,z6]),(0,[z1,z2,z4,z5,z116,z6,z28]),(0,[z1,z2,z3,z4,z158,z27,z6])],[(0,[z42,z1,z2,z11,z4,z5,z6]),(0,[z30,z1,z2,z4,z5,z6,z28]),(0,[z1,z2,z246,z3,z4,z5,z6])],[(0,[z247,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z248,z5,z6])],[(0,[z1,z2,z3,z4,z5,z75,z159]),(0,[z87,z1,z2,z3,z16,z5,z6]),(0,[z42,z1,z2,z249,z4,z5,z6]),(0,[z124,z1,z2,z3,z4,z5,z6]),(0,[z59,z1,z2,z3,z22,z4,z5]),(0,[z59,z1,z2,z3,z4,z158,z6])],[(0,[z130,z1,z2,z3,z4,z5,z6]),(0,[z44,z1,z2,z61,z4,z5,z6]),(1,[z1,z11,z4,z12,z5,z6]),(0,[z250,z13,z1,z2,z4,z5,z6]),(0,[z251,z1,z2,z3,z4,z5,z6]),(0,[z194,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z252])]],
   [[(0,[z253,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z254,z5,z6]),(0,[z43,z1,z2,z3,z69,z5,z6]),(0,[z35,z1,z2,z3,z22,z5,z6])],[(0,[z1,z2,z3,z4,z5,z255,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z55,z1,z3,z4,z114,z5,z6]),(0,[z1,z2,z3,z4,z256,z5,z6])],[(0,[z1,z2,z11,z4,z114,z5,z6]),(0,[z13,z1,z2,z4,z5,z257,z6]),(0,[z1,z2,z3,z4,z5,z258,z6]),(0,[z1,z2,z3,z4,z5,z259,z6])],[(0,[z13,z124,z1,z2,z4,z5,z6]),(0,[z1,z2,z93,z3,z4,z5,z6]),(0,[z44,z260,z1,z2,z4,z5,z6])],[(0,[z1,z2,z261,z3,z4,z5,z6]),(0,[z262,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z263,z3,z4,z5,z6]),(0,[z1,z2,z11,z4,z158,z5,z6]),(0,[z1,z2,z3,z4,z5,z264,z6])],[(0,[z18,z13,z1,z2,z4,z5,z6]),(0,[z265,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z91,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z266]),(1,[z245,z1,z2,z4,z14,z6]),(0,[z1,z2,z3,z267,z4,z5,z6]),(0,[z59,z1,z2,z3,z4,z5,z60])],[(0,[z1,z268,z2,z4,z33,z5,z6]),(0,[z35,z1,z2,z19,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z269,z6]),(0,[z73,z1,z2,z3,z4,z5,z6]),(0,[z55,z1,z2,z270,z4,z5,z6]),(0,[z271,z41,z1,z2,z4,z5,z6]),(0,[z272,z1,z2,z19,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z273,z5,z6]),(0,[z274,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z275,z6])],[(0,[z276,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z199,z5,z6]),(0,[z44,z10,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z277,z5,z6]),(0,[z44,z1,z2,z91,z4,z5,z6]),(0,[z44,z1,z2,z3,z45,z5,z6])],[(0,[z278,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z279,z5,z6]),(0,[z1,z2,z3,z280,z4,z5,z6]),(0,[z281,z1,z2,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z50,z6]),(0,[z245,z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z3,z282,z4,z5,z6]),(0,[z283,z1,z2,z3,z4,z5,z6])],[(0,[z44,z107,z1,z2,z4,z5,z6]),(0,[z284,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z285,z5,z6]),(0,[z1,z2,z3,z4,z5,z21,z6]),(0,[z1,z2,z3,z4,z5,z286,z6]),(0,[z87,z1,z15,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z287,z6]),(0,[z1,z2,z3,z249,z4,z5,z6]),(0,[z42,z1,z2,z19,z4,z5,z6]),(0,[z288,z1,z2,z3,z4,z5,z6]),(0,[z289,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z290])],[(0,[z291,z1,z2,z3,z4,z5,z6]),(0,[z292,z1,z2,z3,z4,z5,z6]),(1,[z1,z15,z11,z4,z5,z6]),(0,[z13,z1,z2,z293,z4,z5,z6])],[(0,[z1,z2,z3,z4,z294,z5,z6]),(0,[z1,z2,z11,z4,z45,z5,z6]),(0,[z1,z2,z3,z4,z295,z5,z6]),(0,[z296,z1,z2,z3,z4,z5,z6]),(1,[z297,z2,z3,z4,z5,z6]),(0,[z245,z30,z1,z2,z4,z5,z6]),(0,[z298,z1,z2,z3,z4,z5,z6]),(0,[z1,z208,z2,z3,z4,z5,z6]),(0,[z43,z1,z2,z3,z4,z20,z6])],[(0,[z299,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z300]),(0,[z1,z2,z3,z4,z5,z6,z301]),(0,[z1,z2,z3,z4,z5,z302,z6]),(0,[z1,z2,z3,z303,z4,z5,z6]),(0,[z304,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z305,z4,z5,z6])],[(0,[z1,z2,z3,z306,z4,z5,z6]),(0,[z307,z1,z2,z3,z4,z5,z6]),(0,[z13,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z93,z3,z19,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z308,z6]),(0,[z309,z1,z2,z3,z4,z5,z6]),(0,[z310,z1,z2,z3,z4,z5,z6])],[(0,[z191,z2,z3,z61,z4,z5,z6]),(0,[z118,z1,z2,z11,z4,z5,z6]),(0,[z87,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z311,z5,z6]),(0,[z1,z2,z3,z4,z312,z5,z6]),(0,[z260,z1,z2,z3,z4,z5,z28])],[(0,[z118,z1,z2,z3,z4,z21,z6]),(1,[z1,z2,z11,z4,z5,z6]),(0,[z260,z1,z2,z11,z4,z5,z6]),(0,[z313,z13,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z314,z5,z6]),(0,[z1,z2,z3,z4,z5,z315,z6]),(0,[z316,z1,z2,z3,z4,z5,z6]),(0,[z317,z1,z2,z3,z4,z5,z6]),(0,[z318,z1,z2,z3,z4,z5,z6]),(0,[z319,z1,z2,z3,z4,z5,z6])],[(0,[z9,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z320,z3,z4,z5,z6]),(0,[z1,z2,z3,z321,z4,z5,z6]),(1,[z1,z2,z249,z4,z5,z6])],[(0,[z322,z1,z2,z3,z4,z5,z6]),(0,[z323,z1,z2,z3,z4,z5,z6]),(0,[z13,z1,z2,z4,z5,z6,z324]),(0,[z1,z2,z3,z4,z5,z325,z6]),(0,[z326,z1,z2,z3,z4,z5,z6]),(0,[z30,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z327,z5,z6]),(0,[z328,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z329,z6])],[(0,[z1,z2,z3,z4,z5,z330,z6]),(0,[z1,z2,z331,z3,z4,z5,z6])]],
   [[(1,[z191,z2,z61,z4,z5,z6]),(0,[z124,z1,z2,z61,z4,z5,z6]),(0,[z1,z2,z11,z46,z4,z5,z6]),(0,[z332,z1,z2,z3,z4,z5,z6]),(0,[z36,z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z3,z19,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z333,z6]),(0,[z1,z2,z3,z334,z4,z5,z6])],[(0,[z1,z2,z3,z4,z335,z5,z6]),(0,[z13,z1,z3,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z336,z5,z6]),(1,[z44,z1,z2,z45,z5,z6])],[(0,[z1,z337,z2,z3,z4,z5,z6]),(0,[z13,z1,z2,z4,z5,z6,z56]),(0,[z13,z1,z2,z4,z57,z5,z6]),(0,[z44,z1,z2,z4,z5,z116,z6]),(0,[z35,z1,z2,z3,z4,z5,z56])],[(0,[z1,z2,z3,z16,z4,z5,z6]),(0,[z1,z15,z2,z19,z4,z5,z6]),(0,[z1,z2,z3,z4,z338,z5,z6])],[(0,[z9,z1,z2,z3,z4,z199,z6]),(0,[z44,z1,z2,z4,z5,z21,z6]),(0,[z1,z2,z3,z4,z5,z6,z339]),(0,[z340,z44,z1,z2,z4,z5,z6]),(0,[z124,z260,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z341])],[(0,[z342,z1,z2,z3,z4,z5,z6]),(0,[z13,z1,z2,z69,z4,z5,z6]),(0,[z1,z15,z2,z343,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z344,z6]),(1,[z2,z3,z4,z5,z345,z6])],[(0,[z1,z2,z3,z4,z5,z346,z6]),(0,[z13,z1,z2,z4,z5,z78,z6]),(0,[z347,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z348,z6]),(0,[z1,z2,z3,z4,z349,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z350]),(0,[z1,z2,z351,z3,z4,z5,z6]),(1,[z42,z1,z3,z4,z5,z50])]],
   [[(0,[z352,z1,z2,z3,z4,z5,z6]),(0,[z118,z1,z2,z19,z4,z5,z6]),(0,[z30,z1,z2,z4,z57,z5,z6]),(0,[z1,z2,z3,z4,z353,z5,z6])],[(0,[z1,z2,z3,z354,z4,z5,z6]),(0,[z1,z2,z3,z4,z355,z5,z6]),(0,[z1,z2,z11,z4,z12,z5,z6]),(0,[z1,z2,z3,z4,z5,z356,z6]),(0,[z357,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z358])],[(1,[z359,z1,z2,z4,z5,z6]),(0,[z360,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z361,z6]),(1,[z155,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z362,z5,z6]),(0,[z1,z3,z4,z5,z50,z6,z159]),(0,[z123,z44,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z115,z4,z5,z6]),(0,[z245,z1,z2,z3,z4,z14,z6])],[(0,[z250,z1,z2,z3,z4,z5,z6]),(0,[z245,z1,z2,z4,z5,z14,z6])],[(0,[z363,z1,z2,z3,z4,z5,z6]),(0,[z48,z1,z3,z4,z5,z6,z159]),(0,[z49,z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z364,z3,z4,z5,z6]),(0,[z13,z1,z2,z4,z5,z23,z6]),(0,[z1,z2,z3,z4,z365,z5,z6]),(0,[z1,z2,z19,z4,z5,z50,z6]),(0,[z59,z44,z1,z2,z4,z5,z6]),(1,[z366,z2,z3,z4,z5,z6]),(1,[z367,z1,z2,z4,z5,z6]),(1,[z35,z1,z2,z3,z5,z56])],[(0,[z1,z2,z3,z4,z5,z214,z6]),(0,[z2,z3,z132,z4,z127,z5,z6]),(0,[z1,z2,z19,z4,z5,z21,z6]),(0,[z368,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z369,z5,z6]),(0,[z113,z1,z15,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z370]),(0,[z1,z2,z93,z3,z45,z5,z6])]],
   [[(0,[z371,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z372]),(0,[z1,z2,z3,z4,z5,z6,z373]),(0,[z359,z1,z2,z3,z4,z5,z6]),(0,[z374,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z21,z78,z6]),(0,[z44,z1,z2,z4,z5,z75,z6]),(0,[z181,z1,z2,z3,z4,z5,z6]),(0,[z44,z1,z2,z4,z5,z152,z6]),(0,[z1,z2,z3,z4,z5,z6,z375])],[(0,[z13,z1,z2,z80,z4,z5,z6]),(0,[z13,z1,z2,z61,z4,z5,z6]),(0,[z376,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z377,z5,z6]),(0,[z378,z1,z2,z3,z4,z5,z6]),(0,[z379,z1,z2,z19,z4,z5,z6])],[(1,[z9,z2,z3,z33,z5,z6]),(1,[z118,z2,z3,z4,z127,z6]),(0,[z1,z2,z3,z4,z5,z380,z6]),(0,[z1,z2,z3,z4,z381,z5,z6]),(0,[z44,z245,z1,z2,z4,z5,z6]),(0,[z1,z382,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z383,z5,z6]),(0,[z384,z1,z2,z3,z4,z5,z6])],[(0,[z385,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z159]),(0,[z1,z2,z3,z4,z5,z6,z386]),(0,[z1,z2,z3,z4,z5,z387,z6]),(0,[z1,z2,z3,z4,z5,z6,z388]),(0,[z1,z2,z389,z3,z4,z5,z6])],[(0,[z113,z1,z2,z3,z4,z5,z6]),(0,[z203,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z19,z4,z312,z5,z6])],[(0,[z44,z130,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z167,z5,z6]),(0,[z13,z260,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z390,z5,z6])],[(0,[z107,z1,z2,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z391]),(0,[z1,z2,z3,z4,z5,z392,z6])],[(1,[z18,z2,z3,z4,z21,z6]),(0,[z87,z13,z1,z2,z4,z5,z6]),(0,[z393,z1,z2,z3,z4,z5,z6]),(1,[z260,z1,z2,z4,z5,z28]),(0,[z1,z2,z394,z3,z4,z5,z6])]],
   [[(0,[z395,z130,z1,z2,z4,z5,z6]),(0,[z396,z1,z2,z3,z4,z5,z6]),(0,[z1,z397,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z177,z5,z6]),(1,[z1,z2,z196,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z398,z6])],[(0,[z1,z2,z3,z4,z399,z5,z6]),(0,[z1,z2,z3,z4,z400,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z401]),(0,[z1,z2,z3,z402,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z403]),(0,[z1,z2,z3,z270,z4,z5,z6]),(0,[z55,z1,z2,z19,z4,z5,z6]),(0,[z404,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z405])],[(0,[z1,z297,z2,z3,z4,z5,z6]),(0,[z406,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z407,z5,z6]),(0,[z1,z2,z3,z4,z5,z14,z6]),(0,[z100,z1,z2,z3,z4,z5,z6])],[(0,[z408,z1,z2,z3,z4,z5,z6]),(0,[z409,z1,z2,z3,z4,z5,z6]),(0,[z13,z10,z1,z2,z4,z5,z6]),(0,[z18,z2,z3,z4,z5,z21,z6]),(0,[z76,z1,z2,z11,z4,z5,z6]),(0,[z410,z1,z2,z3,z4,z5,z6]),(0,[z1,z411,z2,z19,z4,z5,z6]),(0,[z1,z2,z19,z19,z4,z5,z6]),(0,[z124,z1,z2,z4,z5,z116,z6]),(0,[z35,z1,z2,z3,z4,z158,z5])],[(0,[z1,z2,z3,z4,z5,z412,z6])],[(0,[z13,z107,z1,z2,z4,z5,z6]),(0,[z43,z13,z1,z2,z4,z5,z6]),(0,[z413,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z28]),(0,[z1,z2,z3,z4,z5,z27,z6])],[(0,[z1,z2,z3,z4,z33,z5,z6]),(0,[z10,z1,z2,z19,z4,z5,z6]),(0,[z13,z414,z1,z2,z4,z5,z6]),(0,[z1,z2,z19,z16,z4,z5,z6]),(1,[z1,z2,z3,z69,z20,z6])],[(0,[z313,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z20,z5,z6]),(0,[z1,z2,z3,z22,z5,z23,z6])],[(0,[z340,z1,z2,z11,z4,z5,z6])],[(0,[z415,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z416,z4,z5,z6]),(1,[z1,z2,z270,z4,z5,z6])],[(0,[z130,z1,z2,z3,z4,z5,z157]),(0,[z1,z2,z3,z4,z5,z417,z6]),(0,[z418,z1,z2,z3,z4,z5,z6]),(0,[z1,z186,z2,z3,z4,z5,z6])],[(0,[z10,z2,z3,z132,z4,z5,z6]),(0,[z1,z419,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z420]),(0,[z35,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z421,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z60])],[(0,[z107,z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z1,z2,z422,z3,z4,z5,z6]),(0,[z1,z2,z3,z88,z4,z5,z6]),(1,[z198,z1,z2,z4,z5,z6]),(0,[z44,z1,z2,z4,z5,z6,z212]),(0,[z272,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z423,z6])],[(0,[z1,z15,z2,z3,z16,z5,z6])],[(1,[z1,z2,z226,z4,z5,z6]),(0,[z191,z1,z2,z61,z4,z5,z6])]],
   [[(0,[z424,z13,z1,z2,z4,z5,z6]),(0,[z44,z44,z1,z2,z4,z5,z6]),(0,[z1,z243,z2,z3,z4,z5,z6]),(0,[z245,z1,z2,z3,z4,z5,z6]),(0,[z425,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z426])],[(0,[z188,z130,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z427]),(0,[z1,z2,z428,z3,z4,z5,z6]),(0,[z18,z118,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z137,z159]),(0,[z42,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z429]),(0,[z430,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z127,z20,z6]),(0,[z1,z2,z3,z4,z5,z345,z6])],[(0,[z2,z80,z3,z4,z5,z6,z137]),(0,[z74,z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z431,z6])],[(0,[z13,z1,z2,z4,z5,z116,z6]),(0,[z1,z2,z3,z432,z4,z5,z6]),(1,[z44,z1,z2,z19,z5,z6]),(0,[z1,z2,z3,z4,z433,z5,z6]),(0,[z1,z2,z3,z4,z5,z215,z6])],[],[(0,[z1,z2,z3,z434,z4,z5,z6]),(0,[z44,z18,z1,z2,z4,z5,z6]),(0,[z74,z1,z2,z3,z4,z5,z137]),(0,[z435,z1,z2,z3,z4,z5,z6]),(0,[z181,z13,z1,z2,z4,z5,z6]),(1,[z1,z2,z88,z4,z5,z6]),(1,[z1,z2,z436,z4,z5,z6]),(0,[z1,z2,z19,z4,z5,z6,z159]),(0,[z437,z1,z2,z3,z4,z5,z6]),(0,[z44,z1,z2,z4,z5,z27,z6]),(1,[z43,z1,z2,z3,z78,z6]),(0,[z438,z1,z2,z3,z4,z5,z6]),(0,[z1,z439,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z440,z6]),(0,[z188,z48,z1,z3,z4,z5,z6]),(0,[z44,z1,z2,z4,z33,z5,z6]),(1,[z328,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z441,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z442,z6]),(0,[z1,z2,z443,z3,z4,z5,z6])]],
   [[(0,[z9,z2,z3,z4,z33,z5,z6]),(1,[z76,z1,z2,z4,z5,z6]),(0,[z1,z2,z11,z4,z5,z6,z56]),(0,[z1,z2,z11,z4,z57,z5,z6]),(0,[z1,z2,z444,z3,z4,z5,z6]),(0,[z36,z1,z62,z2,z4,z5,z6]),(0,[z44,z41,z1,z2,z4,z5,z6]),(0,[z340,z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z445]),(0,[z1,z446,z2,z3,z4,z5,z6])],[(1,[z130,z80,z3,z4,z5,z6]),(0,[z1,z2,z447,z3,z4,z5,z6]),(0,[z1,z2,z448,z3,z4,z5,z6]),(0,[z1,z2,z3,z449,z4,z5,z6]),(0,[z1,z2,z3,z450,z4,z5,z6]),(0,[z73,z1,z2,z3,z4,z5,z75]),(0,[z87,z1,z2,z3,z12,z5,z6]),(0,[z1,z2,z3,z4,z451,z5,z6]),(0,[z452,z1,z2,z3,z4,z5,z6])],[(0,[z453,z1,z2,z3,z4,z5,z6]),(0,[z13,z48,z1,z2,z4,z5,z6]),(1,[z49,z107,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z454]),(0,[z113,z13,z1,z2,z4,z5,z6]),(0,[z455,z1,z2,z3,z4,z5,z6])],[(0,[z188,z1,z2,z19,z4,z5,z6]),(0,[z1,z456,z2,z3,z4,z5,z6]),(0,[z1,z2,z11,z69,z4,z5,z6]),(0,[z1,z457,z2,z3,z4,z5,z6]),(0,[z1,z2,z19,z4,z5,z398,z6])],[(0,[z1,z2,z3,z4,z127,z5,z6]),(0,[z13,z1,z2,z4,z5,z6,z137]),(0,[z1,z2,z11,z4,z5,z78,z6]),(0,[z13,z1,z2,z22,z4,z5,z6]),(0,[z1,z2,z185,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z458,z5,z6])],[(0,[z142,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z459,z6]),(0,[z13,z1,z2,z4,z5,z139,z6]),(0,[z460,z1,z2,z3,z4,z5,z6]),(0,[z44,z1,z2,z4,z5,z6,z60]),(0,[z461,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z462]),(0,[z1,z2,z19,z4,z5,z14,z6]),(0,[z463,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z5,z215,z6])],[(0,[z1,z2,z3,z464,z4,z5,z6]),(0,[z36,z1,z2,z3,z4,z5,z6]),(0,[z44,z461,z1,z2,z4,z5,z6])],[(0,[z281,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z465,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z1,z2,z3,z4,z5,z466,z6]),(0,[z160,z1,z2,z11,z4,z5,z6])]],
   [[(0,[z13,z1,z2,z132,z4,z5,z6]),(0,[z73,z1,z2,z171,z4,z5,z6]),(0,[z1,z467,z2,z3,z4,z5,z6]),(0,[z1,z2,z19,z4,z5,z27,z6]),(0,[z1,z2,z19,z4,z5,z6,z28]),(1,[z1,z2,z4,z5,z442,z6])],[(0,[z1,z2,z19,z4,z33,z5,z6]),(0,[z1,z15,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z468,z5,z6]),(1,[z1,z2,z4,z5,z6,z445])],[(0,[z1,z2,z3,z4,z5,z469,z6]),(0,[z470,z1,z2,z3,z4,z5,z6]),(0,[z13,z1,z2,z4,z5,z75,z6]),(0,[z13,z1,z2,z4,z5,z152,z6]),(1,[z1,z2,z4,z451,z5,z6]),(0,[z1,z2,z4,z5,z14,z6,z28])],[(0,[z1,z2,z11,z4,z5,z23,z6]),(0,[z471,z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z19,z4,z20,z5,z6])],[(0,[z1,z2,z3,z4,z5,z86,z6]),(0,[z44,z1,z15,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z472,z6]),(0,[z1,z2,z3,z4,z5,z6,z473]),(0,[z1,z2,z3,z20,z5,z78,z6])],[(0,[z474,z1,z2,z3,z4,z5,z6]),(1,[z1,z104,z3,z4,z5,z6]),(0,[z1,z2,z3,z475,z4,z5,z6])],[(0,[z118,z1,z2,z3,z4,z5,z6]),(0,[z1,z476,z2,z3,z4,z5,z6]),(0,[z477,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z114,z5,z6]),(0,[z44,z1,z2,z4,z5,z258,z6]),(0,[z1,z2,z3,z4,z5,z478,z6]),(0,[z366,z2,z3,z4,z5,z78,z6])],[(0,[z13,z130,z1,z2,z4,z5,z6]),(0,[z479,z1,z2,z3,z4,z5,z6]),(1,[z1,z480,z2,z4,z5,z6]),(0,[z1,z2,z11,z61,z4,z5,z6]),(0,[z1,z2,z19,z4,z5,z6,z60]),(0,[z1,z2,z3,z4,z481,z5,z6]),(0,[z482,z1,z2,z3,z4,z5,z6]),(0,[z483,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z484]),(1,[z59,z1,z2,z3,z4,z60])]],
   [[(0,[z1,z2,z485,z3,z4,z5,z6]),(0,[z1,z2,z19,z4,z4,z5,z6]),(0,[z1,z2,z19,z4,z5,z423,z6]),(0,[z1,z2,z3,z4,z158,z5,z6])],[(0,[z1,z2,z3,z4,z5,z486,z6]),(0,[z1,z2,z436,z3,z4,z5,z6]),(0,[z289,z1,z2,z4,z5,z6,z56])],[(0,[z107,z1,z2,z4,z5,z6,z28]),(0,[z35,z13,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z487,z5,z6]),(0,[z1,z2,z31,z3,z4,z5,z6]),(0,[z43,z1,z2,z3,z4,z5,z6])],[(0,[z49,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z488,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z489]),(0,[z1,z2,z3,z4,z5,z6,z490]),(0,[z1,z2,z3,z4,z491,z5,z6]),(0,[z492,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z493,z5,z6]),(1,[z1,z3,z4,z5,z494,z6])],[(0,[z1,z2,z3,z4,z5,z495,z6])],[(0,[z1,z2,z3,z4,z5,z6,z496]),(0,[z44,z1,z2,z11,z4,z5,z6]),(0,[z1,z2,z3,z343,z4,z5,z6]),(0,[z1,z2,z3,z4,z497,z5,z6]),(0,[z44,z1,z104,z3,z4,z5,z6])],[(0,[z498,z1,z2,z3,z4,z5,z6]),(0,[z9,z2,z3,z4,z127,z5,z6]),(0,[z44,z1,z2,z4,z5,z50,z6]),(0,[z1,z2,z434,z19,z4,z5,z6]),(0,[z499,z1,z2,z3,z4,z5,z6])],[(0,[z500,z1,z2,z3,z4,z5,z6]),(0,[z107,z191,z1,z2,z4,z5,z6]),(0,[z107,z2,z3,z61,z4,z5,z6]),(0,[z379,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z501,z6]),(0,[z1,z2,z3,z4,z5,z6,z502])]],
   [[(0,[z1,z2,z3,z4,z503,z5,z6]),(0,[z1,z2,z3,z504,z4,z5,z6]),(0,[z18,z1,z2,z3,z4,z127,z6]),(0,[z505,z1,z2,z3,z4,z5,z6]),(0,[z506,z1,z2,z3,z4,z5,z6])],[(0,[z130,z1,z2,z226,z4,z5,z6]),(0,[z48,z42,z1,z3,z4,z5,z6]),(0,[z1,z268,z2,z3,z4,z5,z6]),(0,[z271,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z507,z5,z6]),(0,[z1,z2,z3,z4,z45,z5,z6]),(0,[z508,z1,z2,z19,z4,z5,z6]),(0,[z509,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z494,z78,z6]),(1,[z1,z2,z3,z4,z158,z27])],[(0,[z1,z2,z3,z4,z5,z510,z6]),(0,[z1,z2,z3,z511,z4,z5,z6])],[(0,[z1,z2,z3,z512,z4,z5,z6]),(1,[z1,z513,z3,z4,z5,z6]),(1,[z113,z13,z1,z4,z5,z6]),(1,[z55,z1,z3,z4,z114,z6]),(0,[z514,z1,z2,z3,z4,z5,z6])],[(1,[z395,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z7,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z515]),(0,[z516,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z517,z5,z6]),(1,[z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z19,z4,z451,z5,z6]),(0,[z260,z1,z2,z19,z4,z5,z6])],[(0,[z74,z2,z80,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z33,z5,z6]),(0,[z424,z1,z2,z3,z4,z5,z6]),(0,[z43,z208,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z518,z5,z6]),(0,[z1,z2,z519,z3,z4,z5,z6])],[(0,[z1,z2,z80,z11,z4,z5,z6]),(0,[z520,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z521,z4,z5,z6]),(1,[z1,z164,z11,z4,z5,z6]),(0,[z1,z2,z222,z11,z4,z5,z6]),(1,[z1,z2,z343,z4,z5,z6]),(0,[z36,z1,z3,z4,z5,z152,z6]),(0,[z522,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z19,z4,z127,z5,z6]),(0,[z1,z2,z3,z4,z523,z5,z6]),(1,[z1,z2,z185,z4,z5,z6]),(0,[z55,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z524,z1,z2,z3,z4,z5,z6]),(0,[z525,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z526])],[(0,[z527,z1,z2,z3,z4,z5,z6]),(0,[z36,z1,z2,z528,z4,z5,z6]),(0,[z1,z2,z3,z528,z4,z5,z6]),(0,[z1,z411,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z529,z6]),(0,[z1,z2,z530,z3,z4,z5,z6]),(0,[z1,z2,z3,z22,z4,z5,z56])],[],[(0,[z1,z80,z3,z4,z5,z6,z159]),(0,[z1,z2,z3,z4,z5,z6,z531]),(0,[z1,z2,z3,z532,z4,z5,z6]),(0,[z1,z2,z3,z533,z4,z5,z6]),(0,[z44,z1,z164,z2,z4,z5,z6]),(0,[z534,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z535,z6]),(1,[z289,z1,z2,z4,z5,z6])],[(0,[z536,z1,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z46,z4,z5,z6]),(0,[z87,z44,z1,z2,z4,z5,z6]),(0,[z537,z1,z2,z3,z4,z5,z6]),(1,[z271,z1,z2,z4,z5,z6]),(0,[z44,z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z538]),(0,[z30,z1,z2,z3,z4,z57,z6])],[(0,[z1,z2,z11,z95,z4,z5,z6]),(0,[z1,z2,z11,z4,z5,z6,z96]),(0,[z539,z1,z2,z3,z4,z5,z6])],[(0,[z1,z540,z2,z3,z4,z5,z6]),(0,[z1,z2,z61,z19,z4,z5,z6]),(0,[z541,z1,z2,z3,z4,z5,z6]),(0,[z1,z164,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z542,z6]),(0,[z328,z30,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z543,z5,z6]),(0,[z1,z2,z3,z4,z5,z32,z78])],[(0,[z9,z44,z1,z2,z4,z5,z6]),(0,[z44,z1,z2,z16,z4,z5,z6]),(0,[z44,z30,z1,z2,z4,z5,z6]),(0,[z544,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z188,z1,z80,z3,z4,z5,z6]),(0,[z545,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z546,z6]),(0,[z1,z2,z3,z4,z5,z547,z6]),(0,[z1,z2,z3,z4,z5,z6,z548])],[(0,[z48,z1,z2,z11,z4,z5,z6]),(1,[z1,z2,z3,z4,z214,z6]),(0,[z1,z2,z3,z4,z5,z549,z6]),(0,[z550,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z19,z4,z114,z5,z6]),(0,[z2,z3,z4,z5,z345,z78,z6])],[(0,[z1,z2,z11,z4,z5,z116,z6]),(1,[z1,z2,z528,z4,z5,z6]),(0,[z41,z1,z2,z551,z4,z5,z6]),(0,[z552,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z553,z6])],[(0,[z554,z1,z2,z3,z4,z5,z6]),(0,[z42,z1,z80,z3,z4,z5,z6]),(0,[z48,z1,z480,z2,z4,z5,z6]),(0,[z107,z1,z2,z3,z4,z5,z6]),(0,[z44,z74,z1,z2,z4,z5,z6]),(0,[z13,z1,z2,z4,z236,z5,z6]),(0,[z1,z2,z19,z4,z158,z5,z6])],[(0,[z477,z13,z1,z2,z4,z5,z6]),(0,[z41,z1,z2,z3,z4,z5,z6]),(0,[z555,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z556])],[(0,[z1,z2,z80,z19,z4,z5,z6]),(1,[z142,z1,z3,z4,z5,z6]),(1,[z1,z2,z46,z4,z5,z6]),(0,[z1,z2,z3,z4,z12,z5,z6]),(0,[z1,z2,z46,z16,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z557,z6]),(0,[z124,z1,z2,z3,z4,z5,z28]),(0,[z366,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z558,z5,z6]),(0,[z559,z1,z2,z3,z4,z5,z6]),(0,[z124,z1,z2,z11,z4,z5,z6]),(0,[z560,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z19,z4,z493,z5,z6]),(1,[z1,z2,z153,z4,z5,z6])],[(0,[z130,z1,z2,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z561,z6]),(0,[z1,z2,z2,z11,z4,z5,z6]),(0,[z562,z1,z2,z3,z4,z5,z6]),(0,[z563,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z564,z5,z6])]],
   [[(0,[z1,z164,z3,z11,z4,z5,z6]),(0,[z565,z1,z2,z3,z4,z5,z6]),(0,[z566,z1,z2,z3,z4,z5,z6]),(0,[z1,z567,z2,z3,z4,z5,z6])],[(0,[z49,z13,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z568,z5,z6]),(0,[z74,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z11,z4,z5,z6,z137]),(0,[z1,z2,z11,z22,z4,z5,z6]),(0,[z1,z3,z4,z114,z5,z152,z6]),(0,[z1,z2,z3,z117,z4,z5,z6])],[(0,[z1,z2,z3,z4,z569,z5,z6]),(0,[z1,z2,z3,z4,z570,z5,z6]),(0,[z571,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z93,z11,z4,z5,z6]),(0,[z1,z2,z196,z4,z12,z5,z6]),(0,[z1,z2,z3,z4,z572,z5,z6]),(0,[z1,z2,z4,z57,z5,z14,z6]),(1,[z30,z1,z2,z4,z57,z6]),(0,[z1,z2,z573,z3,z4,z5,z6]),(1,[z24,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z157,z6]),(0,[z49,z191,z2,z3,z4,z5,z6]),(0,[z1,z2,z11,z4,z5,z143,z6]),(0,[z1,z2,z574,z3,z4,z5,z6]),(0,[z44,z1,z2,z4,z5,z535,z6]),(0,[z1,z2,z19,z4,z45,z5,z6])],[(0,[z1,z2,z3,z4,z575,z5,z6]),(0,[z1,z2,z3,z4,z5,z494,z6])],[(0,[z340,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z11,z132,z4,z5,z6]),(0,[z1,z2,z3,z4,z576,z5,z6]),(0,[z1,z2,z3,z4,z577,z5,z6]),(0,[z13,z1,z15,z2,z4,z5,z6]),(2,[z1,z91,z4,z5,z6]),(0,[z578,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z579,z3,z4,z5,z6])],[(0,[z73,z1,z2,z11,z4,z5,z6]),(0,[z44,z1,z2,z4,z5,z6,z159]),(0,[z1,z2,z3,z4,z5,z580,z6]),(0,[z1,z581,z2,z3,z4,z5,z6])]],
   [[(1,[z188,z48,z3,z4,z5,z6]),(0,[z48,z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z11,z4,z5,z75,z6]),(0,[z113,z1,z164,z3,z4,z5,z6]),(0,[z1,z2,z11,z4,z5,z152,z6]),(0,[z1,z2,z436,z4,z12,z5,z6]),(0,[z44,z55,z1,z2,z4,z5,z6]),(0,[z582,z1,z2,z3,z4,z5,z6])],[(0,[z188,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z583,z6]),(1,[z1,z15,z3,z16,z5,z6]),(0,[z260,z1,z2,z4,z5,z6,z28]),(0,[z1,z2,z3,z584,z4,z5,z6]),(0,[z35,z59,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z585,z5,z6]),(0,[z9,z1,z2,z3,z132,z5,z6]),(0,[z1,z586,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z22,z4,z158,z5])],[(0,[z587,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z588,z6]),(0,[z589,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z590,z4,z5,z6]),(0,[z1,z2,z3,z4,z591,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z592]),(0,[z181,z44,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z593,z6]),(0,[z1,z2,z3,z4,z594,z5,z6])],[(0,[z13,z1,z2,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z257,z6]),(0,[z87,z36,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z595,z6]),(0,[z1,z2,z513,z3,z4,z5,z6]),(1,[z36,z1,z11,z4,z5,z6]),(0,[z59,z1,z2,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z596,z6]),(0,[z198,z1,z2,z3,z4,z5,z6]),(0,[z597,z1,z2,z3,z4,z5,z6])],[(0,[z130,z1,z2,z19,z4,z5,z6]),(0,[z598,z1,z2,z3,z4,z5,z6]),(0,[z599,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z600,z6]),(0,[z601,z1,z2,z3,z4,z5,z6]),(0,[z44,z1,z2,z4,z5,z14,z6]),(1,[z124,z1,z2,z4,z5,z116]),(0,[z1,z2,z3,z602,z4,z5,z6]),(0,[z1,z2,z3,z4,z603,z5,z6])],[(0,[z188,z74,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z33,z5,z21,z6]),(0,[z604,z1,z2,z3,z4,z5,z6]),(0,[z13,z1,z2,z11,z4,z5,z6]),(0,[z113,z44,z1,z2,z4,z5,z6]),(0,[z527,z13,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z605,z4,z5,z6])]],
   [[(0,[z13,z1,z2,z4,z5,z50,z6]),(0,[z1,z606,z2,z3,z4,z5,z6]),(0,[z1,z3,z16,z4,z114,z5,z6]),(0,[z607,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z608,z6]),(0,[z1,z2,z3,z4,z609,z5,z6]),(0,[z13,z1,z2,z4,z5,z21,z6]),(0,[z87,z1,z2,z11,z4,z5,z6]),(0,[z1,z15,z2,z3,z12,z5,z6]),(0,[z144,z1,z2,z3,z4,z5,z6]),(0,[z44,z1,z2,z4,z5,z6,z28]),(0,[z471,z1,z2,z3,z4,z5,z6])],[(0,[z610,z1,z2,z3,z4,z5,z6]),(0,[z611,z1,z2,z3,z4,z5,z6]),(0,[z612,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z613,z5,z6]),(0,[z44,z36,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z614,z5,z6]),(0,[z1,z2,z3,z615,z4,z5,z6]),(0,[z367,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z23,z6,z56])],[(0,[z1,z2,z61,z4,z5,z6,z28]),(0,[z1,z2,z3,z4,z5,z616,z6]),(0,[z617,z1,z2,z3,z4,z5,z6]),(0,[z396,z44,z1,z2,z4,z5,z6])],[(0,[z130,z1,z2,z3,z4,z5,z370]),(0,[z1,z2,z3,z4,z618,z5,z6]),(0,[z9,z1,z2,z11,z4,z5,z6]),(0,[z1,z619,z2,z3,z4,z5,z6]),(0,[z404,z44,z1,z2,z4,z5,z6]),(0,[z44,z1,z2,z4,z20,z5,z6])],[(0,[z620,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z621]),(0,[z73,z1,z513,z3,z4,z5,z6]),(0,[z622,z1,z2,z3,z4,z5,z6]),(0,[z323,z1,z2,z11,z4,z5,z6]),(0,[z414,z1,z2,z3,z4,z5,z6]),(0,[z406,z44,z1,z2,z4,z5,z6]),(0,[z623,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z624,z5,z6]),(0,[z625,z1,z2,z3,z4,z5,z6]),(0,[z626,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z370]),(0,[z44,z191,z1,z2,z4,z5,z6]),(0,[z73,z1,z2,z19,z4,z5,z6]),(0,[z74,z2,z3,z4,z5,z75,z6]),(0,[z1,z2,z3,z293,z4,z5,z6]),(1,[z161,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z627]),(0,[z409,z44,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z628,z6]),(0,[z1,z2,z504,z4,z33,z5,z6]),(0,[z359,z10,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z50,z75]),(0,[z1,z2,z3,z4,z5,z6,z629]),(0,[z1,z2,z3,z551,z4,z5,z6]),(0,[z35,z1,z2,z3,z4,z5,z23]),(0,[z1,z2,z3,z4,z630,z5,z6])]],
   [[(0,[z188,z2,z3,z4,z5,z6,z137]),(0,[z1,z2,z631,z3,z4,z5,z6]),(0,[z1,z2,z19,z4,z12,z5,z6]),(0,[z1,z2,z3,z4,z5,z632,z6])],[(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z1,z3,z11,z4,z114,z5,z6]),(0,[z41,z1,z2,z3,z4,z5,z50]),(0,[z44,z1,z2,z4,z4,z5,z6]),(0,[z1,z633,z2,z3,z4,z5,z6])],[(0,[z634,z1,z2,z3,z4,z5,z6]),(0,[z635,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z636,z5,z6]),(0,[z1,z2,z3,z637,z4,z5,z6]),(1,[z36,z1,z3,z4,z152,z6]),(0,[z260,z1,z2,z3,z4,z5,z116])],[(0,[z1,z2,z638,z19,z4,z5,z6]),(0,[z1,z2,z3,z4,z158,z5,z60])],[(1,[z73,z2,z3,z4,z5,z137]),(1,[z1,z62,z2,z4,z5,z6]),(0,[z59,z1,z2,z19,z4,z5,z6])],[(0,[z639,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z69,z4,z20,z6]),(0,[z1,z640,z2,z3,z4,z5,z6])],[(0,[z1,z2,z641,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z642]),(0,[z13,z1,z2,z19,z4,z5,z6]),(0,[z418,z44,z1,z2,z4,z5,z6])],[(0,[z508,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z293,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z324]),(0,[z13,z245,z1,z2,z4,z5,z6]),(0,[z35,z44,z1,z2,z4,z5,z6]),(0,[z245,z1,z2,z3,z4,z57,z6])]],
   [[(0,[z1,z2,z3,z4,z643,z5,z6]),(0,[z2,z3,z4,z127,z5,z21,z6]),(0,[z180,z1,z2,z11,z4,z5,z6]),(1,[z1,z2,z551,z4,z5,z6]),(0,[z1,z2,z644,z3,z4,z5,z6])],[(0,[z13,z1,z2,z16,z4,z5,z6]),(0,[z1,z645,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z646]),(0,[z367,z1,z2,z4,z5,z78,z6]),(0,[z129,z1,z2,z3,z4,z5,z78])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z44,z73,z1,z2,z4,z5,z6]),(0,[z260,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z69,z20,z5,z6]),(0,[z1,z2,z3,z4,z5,z647,z6])],[(0,[z9,z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z648,z3,z4,z5,z6]),(0,[z36,z1,z3,z11,z4,z5,z6]),(0,[z238,z1,z2,z3,z4,z5,z6]),(0,[z35,z1,z2,z3,z5,z6,z56]),(0,[z1,z2,z3,z4,z5,z649,z6])],[(1,[z1,z268,z2,z4,z5,z6]),(0,[z340,z13,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z57,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z56]),(0,[z1,z2,z4,z5,z23,z6,z445]),(0,[z650,z1,z2,z3,z4,z5,z6])],[(0,[z191,z1,z2,z11,z4,z5,z6]),(0,[z651,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z127,z78,z6]),(0,[z1,z2,z3,z4,z5,z6,z652]),(0,[z13,z74,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z653,z6])],[(0,[z654,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z655]),(0,[z368,z1,z2,z11,z4,z5,z6]),(0,[z1,z15,z3,z11,z4,z5,z6]),(0,[z1,z2,z656,z3,z4,z5,z6]),(0,[z41,z1,z2,z3,z4,z5,z159]),(0,[z1,z2,z3,z4,z5,z657,z6])],[(0,[z188,z13,z1,z2,z4,z5,z6]),(0,[z1,z480,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z658,z5,z6]),(0,[z1,z2,z659,z3,z4,z5,z6]),(0,[z660,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z661]),(0,[z113,z36,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z638,z4,z5,z6]),(0,[z1,z2,z662,z3,z4,z5,z6]),(0,[z124,z1,z2,z4,z5,z14,z6]),(0,[z1,z2,z3,z69,z4,z5,z6])]],
   [[(0,[z663,z1,z2,z3,z4,z5,z6]),(0,[z44,z1,z2,z4,z127,z5,z6]),(0,[z664,z1,z2,z3,z4,z5,z6]),(0,[z41,z1,z3,z4,z5,z6,z159]),(0,[z1,z2,z3,z4,z5,z665,z6]),(0,[z1,z2,z3,z4,z5,z6,z666]),(0,[z1,z2,z3,z4,z5,z78,z6]),(0,[z59,z1,z2,z3,z4,z5,z27])],[(0,[z667,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z668,z5,z6]),(0,[z42,z1,z2,z3,z4,z5,z50]),(0,[z1,z2,z3,z4,z5,z669,z6])],[(0,[z18,z1,z2,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z670,z6]),(0,[z671,z1,z2,z3,z4,z5,z6]),(0,[z44,z1,z2,z3,z4,z5,z6]),(0,[z672,z1,z2,z3,z4,z5,z6])],[(0,[z18,z1,z2,z3,z4,z21,z6])],[(0,[z673,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z674,z4,z5,z6]),(1,[z10,z2,z3,z132,z5,z6]),(0,[z1,z2,z3,z4,z5,z675,z6]),(0,[z113,z1,z2,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z676,z6]),(0,[z41,z297,z2,z3,z4,z5,z6]),(1,[z44,z1,z91,z4,z5,z6]),(0,[z1,z104,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z20,z5,z442,z6]),(0,[z677,z1,z2,z3,z4,z5,z6])],[(0,[z395,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z678,z6]),(0,[z679,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z680,z4,z5,z6]),(0,[z681,z1,z2,z3,z4,z5,z6])],[(0,[z74,z73,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z682,z5,z6]),(0,[z683,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z684,z5,z6]),(0,[z1,z2,z3,z4,z5,z32,z6])],[(0,[z685,z1,z2,z3,z4,z5,z6]),(0,[z13,z1,z2,z4,z377,z5,z6]),(0,[z1,z3,z16,z4,z12,z5,z6]),(0,[z1,z2,z3,z4,z5,z23,z6])]],
   [[(0,[z357,z1,z2,z19,z4,z5,z6]),(0,[z686,z1,z2,z3,z4,z5,z6]),(0,[z1,z687,z2,z3,z4,z5,z6]),(0,[z43,z209,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z688,z6])],[(0,[z1,z2,z3,z689,z4,z5,z6]),(0,[z1,z2,z3,z4,z690,z5,z6]),(0,[z221,z1,z2,z11,z4,z5,z6]),(0,[z13,z1,z2,z4,z5,z6,z159]),(0,[z1,z2,z3,z4,z5,z6,z691])],[(0,[z107,z124,z1,z2,z4,z5,z6]),(0,[z44,z1,z2,z4,z114,z5,z6]),(0,[z1,z2,z3,z4,z692,z5,z6])],[(0,[z1,z2,z3,z61,z4,z5,z6]),(0,[z1,z2,z3,z693,z4,z5,z6]),(0,[z87,z1,z3,z4,z114,z5,z6]),(0,[z694,z1,z2,z3,z4,z5,z6]),(0,[z43,z1,z2,z3,z4,z78,z6]),(0,[z695,z1,z2,z3,z4,z5,z6])],[(0,[z191,z1,z2,z19,z4,z5,z6]),(1,[z1,z2,z504,z4,z5,z6]),(0,[z44,z1,z2,z4,z158,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z696]),(0,[z1,z2,z3,z4,z5,z6,z47]),(0,[z697,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z698,z5,z6]),(0,[z36,z1,z3,z16,z4,z5,z6]),(0,[z1,z2,z3,z4,z699,z5,z6]),(0,[z44,z1,z2,z4,z57,z5,z6]),(0,[z700,z1,z2,z3,z4,z5,z6]),(0,[z701,z1,z2,z3,z4,z5,z6])],[(0,[z702,z1,z2,z3,z4,z5,z6]),(0,[z36,z1,z2,z3,z4,z114,z6]),(0,[z1,z2,z703,z3,z4,z5,z6]),(0,[z42,z1,z2,z3,z4,z5,z159]),(0,[z1,z2,z704,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z705,z6])],[(0,[z1,z2,z3,z4,z5,z6,z706])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z226,z4,z5,z370]),(0,[z707,z1,z2,z4,z5,z6]),(0,[z477,z1,z2,z4,z139,z6])],[(0,[z708,z1,z2,z4,z5,z6]),(0,[z709,z1,z2,z4,z5,z6]),(0,[z710,z1,z2,z4,z5,z6]),(0,[z1,z2,z711,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z712]),(0,[z1,z2,z4,z713,z5,z6]),(0,[z1,z91,z4,z20,z5,z6]),(0,[z714,z1,z2,z4,z5,z6])],[(0,[z191,z186,z2,z4,z5,z6]),(0,[z13,z1,z261,z4,z5,z6]),(0,[z413,z44,z1,z2,z5,z6]),(0,[z44,z1,z715,z4,z5,z6])],[(0,[z1,z2,z716,z4,z5,z6]),(0,[z717,z191,z2,z4,z5,z6]),(0,[z13,z1,z513,z4,z5,z6]),(0,[z180,z1,z3,z4,z114,z6]),(0,[z181,z1,z91,z4,z5,z6]),(0,[z13,z1,z2,z22,z5,z23]),(0,[z1,z2,z718,z4,z5,z6]),(0,[z1,z2,z719,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z720])],[(0,[z44,z10,z2,z132,z5,z6]),(0,[z144,z1,z2,z4,z5,z6])],[(0,[z721,z1,z2,z3,z4,z5]),(0,[z1,z46,z4,z114,z5,z6]),(0,[z1,z640,z11,z4,z5,z6]),(0,[z13,z1,z2,z4,z5,z32])],[(0,[z1,z2,z722,z4,z5,z6]),(0,[z723,z1,z2,z11,z4,z6]),(0,[z724,z1,z2,z4,z5,z6]),(0,[z725,z1,z19,z4,z5,z6])],[(0,[z13,z498,z1,z4,z5,z6]),(0,[z1,z11,z4,z451,z5,z6]),(0,[z1,z567,z11,z4,z5,z6]),(0,[z36,z1,z3,z4,z325,z6]),(0,[z44,z1,z2,z4,z5,z726])]],
   [[(0,[z1,z2,z3,z4,z5,z727]),(0,[z1,z2,z728,z4,z5,z6]),(0,[z130,z1,z91,z4,z5,z6]),(0,[z729,z1,z3,z4,z5,z6]),(0,[z44,z1,z2,z69,z20,z6]),(0,[z35,z1,z2,z19,z5,z56])],[(0,[z1,z2,z730,z4,z5,z6]),(0,[z731,z1,z2,z4,z5,z6]),(0,[z732,z1,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z733,z137]),(0,[z734,z1,z2,z4,z5,z6]),(0,[z1,z2,z735,z4,z5,z6]),(0,[z245,z1,z2,z4,z258,z6]),(0,[z24,z1,z2,z22,z5,z23])],[(0,[z1,z2,z3,z4,z5,z157]),(0,[z1,z2,z736,z4,z5,z6]),(0,[z1,z11,z4,z458,z5,z6]),(0,[z1,z2,z19,z464,z5,z6]),(0,[z87,z1,z185,z12,z5,z6]),(0,[z737,z2,z3,z4,z5,z6]),(0,[z738,z1,z4,z5,z494,z6]),(0,[z739,z2,z3,z4,z5,z6])],[(0,[z73,z2,z3,z4,z5,z137]),(0,[z1,z62,z2,z4,z5,z6]),(0,[z740,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z741,z6]),(0,[z297,z2,z19,z4,z5,z6]),(0,[z44,z1,z2,z441,z5,z6]),(0,[z1,z2,z19,z742,z5,z6])],[(0,[z1,z2,z3,z4,z5,z743]),(0,[z113,z1,z91,z4,z5,z6]),(0,[z181,z1,z2,z236,z5,z6]),(0,[z44,z1,z744,z4,z5,z6])],[(0,[z1,z2,z745,z4,z5,z6]),(0,[z746,z1,z3,z4,z5,z6])],[(0,[z747,z1,z2,z4,z5,z6]),(0,[z42,z1,z11,z4,z5,z50]),(0,[z1,z62,z11,z4,z5,z6]),(0,[z748,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z749]),(1,[z1,z2,z4,z750,z6]),(0,[z1,z2,z4,z5,z751,z28])],[(0,[z1,z2,z3,z4,z5,z752]),(0,[z1,z337,z11,z4,z5,z6]),(0,[z76,z1,z4,z114,z5,z6]),(0,[z1,z2,z551,z4,z5,z6])]],
   [[(0,[z44,z1,z2,z674,z5,z6]),(0,[z49,z323,z2,z4,z5,z6]),(0,[z753,z1,z2,z4,z5,z6]),(0,[z281,z323,z2,z4,z5,z6]),(0,[z368,z1,z11,z4,z114,z6]),(0,[z754,z2,z3,z4,z5,z6]),(0,[z755,z1,z2,z4,z5,z6]),(0,[z42,z1,z249,z4,z5,z50]),(0,[z1,z715,z3,z4,z5,z6]),(0,[z272,z1,z2,z4,z398,z6]),(0,[z1,z2,z3,z20,z756,z6])],[(0,[z188,z2,z3,z4,z5,z370]),(0,[z757,z1,z2,z4,z5,z6]),(0,[z1,z2,z758,z4,z5,z6]),(0,[z181,z1,z2,z4,z5,z6]),(0,[z155,z2,z11,z4,z5,z6]),(0,[z1,z3,z16,z5,z356,z6]),(0,[z1,z3,z4,z5,z6,z759])],[(0,[z1,z2,z3,z760,z5,z6]),(0,[z160,z1,z2,z4,z5,z96]),(0,[z1,z2,z761,z4,z5,z6]),(0,[z271,z297,z2,z4,z5,z6]),(0,[z208,z2,z3,z4,z20,z6]),(0,[z3,z4,z5,z494,z345,z6]),(0,[z1,z2,z69,z20,z442,z6])],[(0,[z1,z2,z3,z4,z5,z762]),(0,[z1,z268,z2,z4,z5,z6]),(0,[z129,z366,z2,z3,z4,z5]),(0,[z367,z1,z4,z5,z494,z6]),(0,[z2,z3,z4,z5,z6,z763]),(0,[z1,z2,z3,z4,z158,z764])],[(0,[z1,z11,z4,z114,z5,z6]),(0,[z366,z2,z11,z4,z5,z6]),(0,[z44,z1,z765,z4,z5,z6]),(0,[z766,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z764,z60])],[(0,[z366,z2,z3,z4,z21,z6]),(0,[z1,z91,z4,z127,z5,z6]),(0,[z1,z11,z4,z481,z5,z6]),(0,[z13,z729,z1,z4,z5,z6]),(0,[z13,z2,z4,z5,z345,z6]),(0,[z1,z2,z767,z4,z5,z6]),(0,[z768,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z756,z6])],[(0,[z769,z1,z2,z4,z5,z6]),(0,[z1,z2,z11,z4,z5,z370]),(0,[z717,z1,z2,z4,z5,z6]),(0,[z1,z2,z34,z4,z5,z6])],[(0,[z395,z1,z2,z4,z5,z157]),(0,[z1,z2,z171,z4,z5,z6]),(0,[z1,z770,z3,z4,z5,z6]),(0,[z43,z1,z2,z11,z78,z6]),(0,[z1,z91,z3,z4,z5,z6]),(0,[z260,z1,z2,z4,z5,z212])]],
   [[(0,[z1,z2,z3,z4,z771,z6]),(0,[z1,z2,z3,z4,z772,z6]),(0,[z2,z3,z4,z127,z125,z6]),(0,[z1,z773,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z774]),(0,[z1,z2,z3,z4,z199,z6]),(0,[z9,z2,z11,z33,z5,z6]),(0,[z1,z2,z775,z4,z5,z6]),(0,[z118,z2,z11,z4,z127,z6]),(0,[z776,z1,z2,z4,z5,z6]),(0,[z777,z1,z91,z4,z5,z6])],[(0,[z1,z778,z3,z4,z5,z6]),(0,[z118,z2,z3,z4,z779,z6]),(0,[z780,z1,z2,z4,z5,z6]),(0,[z44,z1,z104,z45,z5,z6]),(0,[z366,z3,z4,z5,z494,z6]),(0,[z781,z1,z2,z4,z5,z6])],[(0,[z10,z2,z3,z132,z5,z6]),(0,[z44,z142,z1,z4,z5,z6]),(0,[z44,z1,z91,z4,z5,z6])],[(0,[z209,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z33,z214,z6]),(0,[z208,z2,z3,z4,z5,z6]),(0,[z44,z18,z2,z4,z21,z6]),(0,[z36,z1,z46,z4,z5,z6]),(0,[z1,z782,z2,z4,z5,z6]),(0,[z1,z2,z93,z742,z5,z6])],[(0,[z74,z2,z3,z4,z5,z486]),(0,[z1,z11,z4,z5,z6,z502])],[(0,[z1,z2,z783,z4,z5,z6]),(0,[z1,z784,z3,z4,z5,z6]),(0,[z18,z2,z11,z4,z21,z6]),(0,[z1,z2,z785,z4,z5,z6]),(0,[z1,z786,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z787]),(0,[z509,z1,z2,z19,z5,z6]),(0,[z1,z2,z788,z4,z5,z6])],[(0,[z1,z2,z19,z532,z5,z6]),(0,[z1,z782,z11,z4,z5,z6]),(0,[z113,z144,z1,z4,z5,z6]),(0,[z1,z91,z4,z114,z5,z6]),(0,[z789,z1,z2,z4,z5,z6])]],
   [[(0,[z1,z2,z790,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z733]),(0,[z492,z2,z3,z4,z5,z137]),(0,[z155,z2,z19,z4,z5,z6]),(0,[z477,z1,z31,z4,z5,z6])],[(0,[z13,z102,z1,z4,z5,z6]),(0,[z1,z2,z791,z4,z5,z6]),(0,[z44,z1,z2,z4,z5,z792]),(0,[z44,z328,z1,z4,z5,z6])],[(0,[z130,z80,z226,z4,z5,z6]),(0,[z1,z2,z793,z4,z5,z6]),(0,[z1,z11,z4,z517,z5,z6]),(0,[z1,z644,z11,z4,z5,z6]),(0,[z161,z55,z1,z4,z114,z6]),(0,[z1,z91,z4,z57,z5,z6]),(0,[z194,z1,z4,z5,z215,z6])],[(0,[z794,z1,z2,z4,z5,z6]),(0,[z795,z2,z3,z4,z5,z6]),(0,[z366,z2,z19,z4,z5,z6]),(0,[z1,z2,z4,z5,z796,z6]),(0,[z1,z2,z4,z5,z6,z797])],[(0,[z1,z798,z3,z4,z5,z6]),(0,[z1,z799,z2,z4,z5,z6]),(0,[z44,z1,z2,z236,z5,z6]),(0,[z800,z1,z2,z4,z5,z6]),(0,[z1,z2,z742,z45,z5,z6]),(0,[z801,z1,z2,z4,z5,z6])],[(0,[z1,z2,z19,z4,z5,z370]),(0,[z1,z2,z11,z69,z20,z6]),(0,[z802,z2,z3,z4,z5,z6])],[(0,[z803,z1,z2,z3,z4,z6]),(0,[z74,z2,z3,z4,z5,z733]),(0,[z1,z436,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z804]),(0,[z36,z1,z3,z4,z805,z6]),(0,[z1,z2,z3,z4,z5,z806]),(0,[z30,z1,z2,z4,z543,z6])],[(0,[z44,z1,z91,z19,z5,z6]),(0,[z1,z2,z3,z4,z5,z807])]],
   [[(0,[z13,z1,z2,z4,z5,z157]),(0,[z9,z2,z19,z33,z5,z6]),(0,[z1,z2,z3,z4,z5,z808]),(0,[z59,z1,z2,z11,z4,z60]),(0,[z203,z1,z2,z4,z5,z116]),(0,[z1,z2,z809,z4,z5,z6]),(0,[z1,z2,z4,z5,z810,z6]),(0,[z1,z2,z811,z4,z5,z6])],[(0,[z812,z1,z2,z4,z5,z6]),(0,[z1,z2,z813,z4,z5,z6]),(0,[z44,z1,z2,z241,z5,z6]),(0,[z76,z1,z2,z5,z23,z6]),(0,[z366,z13,z2,z4,z5,z6]),(0,[z1,z88,z4,z114,z5,z6]),(0,[z87,z1,z91,z4,z5,z6]),(0,[z461,z1,z91,z4,z5,z6]),(0,[z43,z1,z2,z19,z78,z6])],[(0,[z87,z1,z3,z814,z5,z6]),(0,[z1,z91,z4,z45,z5,z6]),(0,[z1,z2,z3,z4,z5,z32])],[(0,[z815,z1,z3,z4,z5,z6]),(0,[z1,z411,z46,z4,z5,z6]),(0,[z816,z1,z2,z4,z5,z6])],[(0,[z1,z81,z11,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z817]),(0,[z368,z1,z2,z4,z86,z6]),(0,[z180,z1,z2,z4,z57,z6]),(0,[z1,z2,z4,z5,z6,z47]),(0,[z1,z818,z3,z4,z5,z6])],[(0,[z72,z1,z2,z4,z5,z6]),(0,[z18,z2,z19,z4,z21,z6]),(0,[z819,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z820,z6])],[(0,[z1,z2,z3,z4,z5,z821]),(0,[z1,z2,z4,z822,z5,z6]),(0,[z1,z2,z4,z5,z6,z823]),(0,[z76,z1,z4,z12,z5,z6]),(0,[z824,z1,z2,z4,z5,z6]),(0,[z406,z1,z91,z4,z5,z6])],[(0,[z44,z74,z2,z4,z5,z75]),(0,[z87,z13,z1,z12,z5,z6]),(0,[z1,z15,z91,z4,z5,z6]),(0,[z1,z2,z825,z4,z5,z6]),(0,[z1,z2,z826,z4,z5,z6]),(0,[z827,z2,z3,z4,z5,z6]),(0,[z1,z2,z828,z4,z5,z6])]],
   [[(0,[z829,z1,z2,z4,z5,z6]),(0,[z36,z1,z88,z4,z5,z6]),(0,[z1,z15,z3,z814,z5,z6]),(0,[z1,z830,z3,z4,z5,z6]),(0,[z1,z2,z4,z831,z5,z6])],[(0,[z1,z91,z80,z4,z5,z6]),(0,[z271,z41,z1,z4,z5,z159]),(0,[z44,z1,z2,z4,z832,z6]),(0,[z44,z209,z2,z4,z5,z6]),(0,[z1,z2,z4,z312,z14,z6]),(0,[z1,z2,z833,z4,z5,z6])],[(0,[z2,z3,z4,z127,z214,z6]),(0,[z1,z2,z834,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z835]),(0,[z1,z836,z3,z4,z5,z6]),(0,[z107,z544,z2,z4,z5,z6]),(0,[z1,z11,z4,z12,z5,z6]),(0,[z2,z3,z4,z5,z837,z6]),(0,[z838,z2,z3,z4,z5,z6]),(0,[z44,z1,z2,z4,z158,z27])],[(0,[z1,z839,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z423,z28]),(0,[z43,z1,z3,z494,z78,z6])],[(0,[z1,z2,z3,z4,z5,z840]),(0,[z9,z2,z3,z33,z214,z6]),(0,[z1,z2,z3,z841,z5,z6]),(0,[z1,z3,z4,z5,z6,z842]),(0,[z142,z1,z171,z4,z5,z6]),(0,[z2,z3,z4,z5,z75,z733]),(0,[z1,z2,z91,z4,z5,z6]),(0,[z1,z91,z93,z4,z5,z6]),(0,[z1,z2,z843,z4,z5,z6])],[(0,[z107,z461,z2,z4,z5,z6]),(0,[z1,z2,z222,z46,z5,z6]),(0,[z328,z1,z11,z4,z5,z6]),(0,[z13,z155,z2,z4,z5,z6]),(0,[z1,z3,z4,z114,z344,z6]),(0,[z1,z31,z19,z4,z5,z6]),(0,[z844,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z845]),(0,[z13,z1,z2,z4,z199,z6]),(0,[z1,z2,z3,z4,z5,z846]),(0,[z44,z1,z15,z16,z5,z6])]],
   [[(0,[z130,z80,z11,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z847]),(0,[z1,z703,z11,z4,z5,z6]),(0,[z848,z1,z2,z4,z5,z6]),(0,[z59,z1,z91,z4,z5,z6])],[(0,[z1,z2,z849,z4,z5,z6]),(0,[z1,z397,z11,z4,z5,z6]),(0,[z265,z1,z11,z4,z5,z6]),(0,[z1,z11,z4,z572,z5,z6]),(0,[z124,z1,z2,z4,z5,z257]),(0,[z850,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z851]),(0,[z245,z1,z2,z4,z14,z6]),(0,[z852,z1,z2,z4,z5,z6])],[(0,[z1,z2,z853,z4,z5,z6]),(0,[z1,z540,z11,z4,z5,z6]),(0,[z44,z854,z2,z4,z5,z6]),(0,[z59,z1,z2,z19,z4,z60]),(0,[z35,z289,z1,z2,z5,z56])],[(0,[z141,z2,z3,z4,z5,z137]),(0,[z9,z44,z2,z33,z5,z6]),(0,[z1,z11,z4,z5,z494,z6]),(0,[z1,z2,z4,z5,z855,z6])],[(0,[z1,z2,z856,z4,z5,z6]),(0,[z2,z3,z4,z5,z733,z6]),(0,[z87,z44,z1,z12,z5,z6]),(0,[z725,z1,z3,z4,z5,z6])],[(0,[z76,z1,z2,z46,z5,z6]),(0,[z87,z1,z3,z12,z5,z6]),(0,[z2,z3,z4,z5,z857,z6]),(0,[z1,z2,z3,z4,z5,z751])],[(0,[z1,z2,z858,z4,z5,z6]),(1,[z2,z3,z4,z779,z6]),(0,[z1,z91,z4,z12,z5,z6]),(0,[z36,z1,z11,z4,z152,z6]),(0,[z1,z2,z4,z5,z859,z6]),(0,[z1,z2,z860,z4,z5,z6]),(1,[z297,z3,z4,z5,z159])],[(0,[z1,z40,z11,z4,z5,z6]),(0,[z297,z2,z551,z4,z5,z6]),(0,[z1,z91,z4,z64,z5,z6]),(0,[z44,z1,z91,z45,z5,z6])]],
   [[(0,[z1,z2,z861,z4,z5,z6]),(1,[z717,z2,z4,z5,z6]),(0,[z1,z2,z428,z19,z5,z6]),(1,[z729,z1,z4,z5,z6]),(0,[z13,z1,z232,z4,z5,z6]),(0,[z250,z1,z2,z4,z5,z324]),(0,[z1,z862,z2,z4,z5,z6]),(0,[z863,z1,z2,z4,z5,z6]),(0,[z44,z1,z2,z22,z5,z23])],[(0,[z297,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z864,z5,z6]),(0,[z1,z11,z4,z5,z593,z6]),(0,[z1,z2,z4,z5,z865,z6]),(0,[z1,z11,z4,z594,z5,z6]),(0,[z866,z1,z2,z4,z5,z6]),(0,[z129,z44,z1,z2,z4,z5]),(0,[z1,z2,z3,z742,z5,z6])],[(0,[z492,z80,z3,z4,z5,z6]),(0,[z1,z2,z867,z4,z5,z6]),(0,[z868,z2,z3,z4,z5,z6])],[(0,[z44,z1,z2,z4,z214,z6]),(1,[z1,z2,z4,z5,z751])],[(0,[z72,z1,z513,z4,z5,z6]),(0,[z1,z104,z11,z4,z5,z6]),(0,[z13,z463,z1,z4,z5,z6]),(0,[z869,z1,z2,z4,z5,z6]),(0,[z1,z870,z4,z20,z5,z6])],[(0,[z180,z1,z2,z4,z177,z6]),(0,[z44,z1,z104,z19,z5,z6]),(0,[z124,z1,z2,z4,z5,z535]),(0,[z194,z1,z871,z4,z5,z6])],[(0,[z872,z1,z2,z4,z5,z6]),(0,[z1,z2,z293,z12,z5,z6]),(0,[z13,z99,z1,z4,z5,z6]),(0,[z1,z2,z873,z4,z5,z6]),(0,[z1,z2,z874,z4,z5,z6]),(0,[z875,z2,z19,z4,z5,z6])],[(0,[z130,z80,z19,z4,z5,z6]),(0,[z1,z876,z3,z4,z5,z6]),(0,[z191,z243,z2,z4,z5,z6]),(0,[z1,z877,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z878,z6]),(0,[z13,z1,z579,z4,z5,z6]),(0,[z44,z208,z2,z4,z5,z6]),(1,[z1,z2,z742,z5,z6]),(0,[z43,z367,z1,z2,z78,z6]),(0,[z1,z2,z879,z4,z5,z6]),(0,[z1,z2,z880,z4,z5,z6])]],
   [[(0,[z322,z80,z3,z4,z5,z6]),(0,[z2,z3,z132,z841,z5,z6]),(0,[z1,z2,z11,z4,z6,z881]),(0,[z1,z88,z4,z12,z5,z6]),(0,[z245,z1,z91,z4,z5,z6])],[(0,[z13,z1,z31,z4,z5,z6]),(0,[z882,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z883,z6])],[(0,[z144,z1,z11,z4,z5,z6]),(0,[z1,z2,z4,z5,z884,z6]),(0,[z1,z91,z4,z5,z6,z885]),(0,[z35,z1,z2,z5,z47,z56])],[(0,[z1,z2,z886,z4,z5,z6]),(0,[z717,z2,z3,z4,z5,z6]),(0,[z1,z2,z887,z4,z5,z6]),(0,[z888,z1,z2,z4,z5,z6])],[(0,[z191,z2,z61,z4,z5,z6]),(0,[z221,z2,z61,z4,z5,z6]),(0,[z889,z1,z2,z4,z5,z6]),(0,[z13,z55,z1,z4,z114,z6]),(0,[z35,z13,z1,z2,z5,z56]),(0,[z396,z461,z2,z4,z5,z6])],[(0,[z130,z80,z3,z4,z5,z370]),(0,[z2,z3,z4,z127,z779,z6]),(0,[z73,z2,z3,z4,z5,z733]),(0,[z368,z1,z2,z4,z14,z6]),(0,[z1,z2,z3,z4,z5,z890]),(0,[z1,z2,z4,z5,z891,z6]),(0,[z1,z2,z892,z4,z5,z6]),(0,[z245,z1,z2,z4,z750,z6]),(0,[z1,z893,z3,z4,z5,z6])],[(0,[z395,z130,z80,z4,z5,z6]),(0,[z483,z2,z61,z4,z5,z6]),(0,[z74,z1,z91,z4,z5,z6]),(0,[z44,z1,z894,z4,z5,z6]),(0,[z1,z2,z4,z5,z895,z6]),(0,[z1,z2,z3,z4,z6,z764])],[(0,[z896,z1,z2,z4,z5,z6]),(0,[z1,z2,z897,z4,z5,z6]),(0,[z1,z581,z11,z4,z5,z6]),(0,[z30,z1,z31,z4,z57,z6]),(0,[z366,z2,z4,z5,z215,z6])]],
   [[(0,[z1,z2,z3,z4,z898,z6]),(0,[z2,z3,z4,z5,z779,z6]),(0,[z1,z2,z11,z4,z158,z27])],[(0,[z1,z899,z2,z4,z5,z6]),(0,[z2,z3,z4,z5,z345,z6]),(0,[z900,z1,z2,z4,z5,z6]),(0,[z44,z1,z2,z98,z5,z6]),(0,[z43,z129,z1,z2,z3,z78])],[(0,[z44,z1,z2,z362,z5,z6]),(0,[z1,z513,z11,z4,z5,z6]),(0,[z55,z1,z11,z4,z114,z6]),(0,[z179,z414,z2,z4,z5,z6]),(0,[z1,z3,z16,z814,z5,z6]),(0,[z44,z2,z4,z5,z345,z6])],[(0,[z1,z2,z3,z4,z5,z901]),(0,[z499,z2,z3,z4,z127,z6]),(0,[z1,z2,z4,z5,z6,z902]),(0,[z1,z104,z19,z4,z5,z6]),(0,[z379,z2,z4,z493,z5,z6]),(0,[z1,z31,z4,z5,z6,z28]),(0,[z903,z1,z2,z4,z5,z6])],[(0,[z1,z2,z904,z4,z5,z6]),(0,[z73,z2,z171,z4,z5,z137]),(0,[z1,z91,z4,z5,z6,z137]),(0,[z1,z91,z22,z4,z5,z6]),(0,[z1,z905,z3,z4,z5,z6]),(0,[z1,z2,z906,z4,z5,z6]),(0,[z1,z2,z907,z4,z5,z6])],[(0,[z908,z1,z2,z4,z5,z6])],[(0,[z359,z1,z2,z4,z5,z6]),(0,[z1,z909,z3,z4,z5,z6]),(0,[z118,z2,z3,z4,z636,z6]),(0,[z1,z2,z910,z4,z5,z6]),(0,[z44,z1,z911,z4,z5,z6]),(0,[z424,z1,z91,z4,z5,z6])],[(0,[z912,z1,z2,z4,z5,z6]),(0,[z913,z1,z2,z4,z5,z6]),(0,[z854,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z91,z132,z4,z5,z6]),(0,[z13,z36,z1,z4,z152,z6]),(0,[z1,z2,z3,z4,z5,z914]),(0,[z915,z2,z3,z4,z5,z6])],[(0,[z1,z2,z916,z4,z5,z6]),(0,[z74,z2,z3,z4,z5,z75]),(0,[z1,z2,z917,z4,z5,z6]),(0,[z1,z2,z918,z4,z5,z6]),(0,[z35,z1,z2,z3,z5,z56])],[(0,[z42,z1,z3,z4,z5,z628]),(0,[z49,z1,z91,z4,z5,z6]),(0,[z1,z2,z19,z267,z5,z6]),(0,[z1,z2,z919,z4,z5,z6]),(0,[z1,z2,z3,z5,z920,z56])],[(0,[z1,z2,z3,z921,z5,z6]),(1,[z2,z3,z4,z5,z733]),(0,[z922,z1,z2,z4,z5,z6])],[(0,[z2,z3,z4,z779,z21,z6]),(0,[z36,z1,z11,z4,z114,z6]),(0,[z1,z2,z923,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z924]),(0,[z925,z1,z2,z4,z5,z6]),(0,[z44,z1,z2,z5,z6,z391]),(0,[z926,z1,z3,z4,z5,z6])],[(0,[z9,z2,z3,z33,z5,z6]),(0,[z1,z3,z4,z5,z927,z6]),(0,[z1,z2,z3,z4,z5,z928]),(0,[z13,z297,z2,z4,z5,z6]),(0,[z929,z1,z2,z3,z4,z6]),(0,[z930,z1,z2,z4,z5,z6]),(0,[z297,z2,z3,z4,z5,z50])],[(0,[z513,z3,z4,z5,z6,z137]),(0,[z1,z11,z4,z5,z669,z6]),(0,[z1,z2,z4,z5,z6,z931]),(0,[z55,z1,z3,z4,z805,z6]),(0,[z1,z2,z4,z5,z6,z932]),(0,[z129,z2,z3,z4,z5,z345])]],
   [[(0,[z107,z717,z2,z4,z5,z6]),(0,[z1,z2,z11,z4,z214,z6]),(0,[z9,z268,z2,z33,z5,z6]),(0,[z42,z1,z19,z4,z5,z50]),(0,[z933,z2,z3,z4,z5,z6]),(0,[z934,z1,z2,z4,z5,z6])],[(0,[z1,z935,z2,z4,z5,z6]),(0,[z10,z2,z3,z354,z5,z6]),(0,[z936,z1,z2,z4,z5,z6]),(0,[z1,z513,z937,z4,z5,z6]),(0,[z1,z513,z19,z4,z5,z6]),(0,[z2,z513,z3,z4,z5,z137]),(0,[z938,z1,z2,z4,z5,z6]),(0,[z939,z1,z2,z4,z5,z6]),(0,[z55,z1,z19,z4,z114,z6]),(0,[z44,z827,z2,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z940]),(0,[z59,z1,z2,z3,z4,z764])],[(0,[z124,z1,z2,z4,z5,z255]),(0,[z1,z941,z2,z4,z5,z6]),(0,[z221,z2,z95,z4,z5,z6]),(0,[z508,z1,z4,z451,z5,z6]),(0,[z124,z1,z31,z4,z5,z6]),(0,[z124,z1,z2,z4,z5,z244])],[(0,[z1,z942,z3,z4,z5,z6]),(0,[z1,z2,z943,z4,z5,z6]),(0,[z10,z2,z34,z132,z5,z6]),(0,[z18,z2,z3,z4,z21,z6]),(0,[z36,z1,z3,z4,z549,z6]),(0,[z13,z1,z4,z5,z494,z6]),(0,[z1,z2,z944,z4,z5,z6]),(0,[z945,z1,z2,z4,z5,z6]),(0,[z1,z2,z946,z4,z5,z6])],[(0,[z48,z1,z3,z4,z5,z370]),(0,[z18,z1,z91,z4,z5,z6]),(0,[z1,z513,z3,z4,z5,z137]),(0,[z142,z1,z11,z4,z5,z6]),(0,[z1,z2,z196,z4,z5,z6]),(0,[z1,z2,z19,z277,z5,z6]),(0,[z1,z2,z4,z5,z947,z6]),(0,[z948,z2,z3,z4,z5,z6]),(0,[z44,z1,z2,z4,z5,z949]),(0,[z1,z19,z4,z5,z883,z6])],[(0,[z44,z1,z2,z4,z5,z157]),(0,[z131,z1,z2,z4,z5,z28]),(0,[z9,z2,z3,z241,z5,z6]),(0,[z740,z1,z2,z11,z5,z6]),(0,[z1,z2,z950,z4,z5,z6]),(0,[z36,z1,z91,z4,z5,z6]),(0,[z1,z91,z4,z5,z6,z56])],[(0,[z1,z2,z3,z4,z6,z951]),(0,[z41,z1,z91,z4,z5,z6]),(0,[z952,z1,z2,z4,z5,z6])],[(0,[z1,z953,z3,z4,z5,z6]),(0,[z44,z1,z2,z569,z5,z6]),(0,[z1,z11,z4,z690,z5,z6]),(0,[z1,z2,z954,z4,z5,z6]),(0,[z1,z2,z4,z955,z5,z6]),(0,[z425,z1,z2,z4,z14,z6])]],
   [[(0,[z395,z1,z2,z4,z5,z370]),(0,[z1,z956,z3,z4,z5,z6]),(0,[z1,z2,z19,z294,z5,z6]),(0,[z30,z1,z2,z4,z377,z6]),(0,[z1,z2,z4,z5,z957,z6]),(0,[z44,z1,z836,z4,z5,z6]),(0,[z1,z91,z69,z4,z5,z6]),(0,[z404,z1,z91,z4,z5,z6]),(0,[z1,z2,z19,z4,z958,z6])],[(0,[z1,z959,z2,z4,z5,z6]),(0,[z76,z1,z2,z16,z5,z6]),(0,[z960,z1,z2,z4,z5,z6]),(0,[z1,z91,z4,z5,z78,z6]),(0,[z1,z2,z3,z5,z23,z920])],[(0,[z961,z1,z2,z4,z5,z6]),(0,[z41,z1,z551,z4,z5,z159]),(0,[z1,z2,z3,z5,z756,z6])],[(0,[z118,z2,z19,z4,z127,z6]),(0,[z297,z2,z3,z4,z5,z159]),(0,[z1,z962,z2,z4,z5,z6])],[(0,[z44,z1,z2,z4,z5,z6]),(0,[z1,z31,z3,z4,z5,z6]),(0,[z41,z1,z3,z4,z5,z159]),(0,[z1,z2,z3,z4,z963,z6]),(0,[z2,z19,z4,z5,z345,z6])],[(0,[z142,z1,z897,z4,z5,z6]),(0,[z964,z2,z3,z4,z5,z6]),(0,[z208,z2,z3,z4,z78,z6])],[(0,[z76,z1,z91,z4,z5,z6]),(0,[z1,z2,z270,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z965]),(0,[z966,z1,z91,z4,z5,z6])],[(0,[z188,z48,z11,z4,z5,z6]),(0,[z1,z2,z19,z4,z214,z6]),(0,[z679,z1,z2,z3,z78,z6]),(0,[z13,z118,z2,z4,z127,z6]),(0,[z1,z2,z16,z293,z5,z6]),(0,[z194,z1,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z967,z4,z5,z6]),(0,[z9,z2,z504,z33,z5,z6]),(0,[z1,z15,z11,z16,z5,z6]),(0,[z1,z91,z4,z5,z23,z6]),(0,[z43,z1,z2,z3,z756,z6]),(0,[z43,z194,z1,z3,z78,z6])],[(0,[z198,z1,z2,z4,z5,z6]),(0,[z1,z2,z19,z5,z329,z6])],[(0,[z1,z2,z968,z4,z5,z6]),(0,[z2,z3,z132,z5,z136,z6]),(0,[z969,z1,z91,z4,z5,z6]),(0,[z1,z2,z4,z5,z116,z751])],[(0,[z1,z2,z226,z4,z5,z6]),(0,[z366,z2,z3,z4,z214,z6]),(0,[z142,z1,z19,z4,z5,z6]),(0,[z44,z1,z2,z4,z772,z6]),(0,[z44,z1,z2,z433,z5,z6])],[(0,[z970,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z971]),(0,[z1,z91,z61,z4,z5,z6]),(0,[z44,z1,z2,z4,z199,z6]),(0,[z1,z972,z3,z4,z5,z6]),(0,[z925,z1,z513,z4,z5,z6]),(0,[z1,z3,z4,z814,z5,z6]),(0,[z1,z2,z4,z5,z6,z973]),(0,[z124,z1,z2,z4,z5,z751])],[(0,[z73,z1,z91,z4,z5,z6]),(0,[z0,z186,z2,z4,z5,z6]),(0,[z1,z2,z115,z4,z312,z6]),(0,[z1,z2,z4,z5,z974,z6])],[(0,[z1,z2,z975,z4,z5,z6]),(0,[z976,z1,z2,z4,z5,z6]),(0,[z43,z2,z3,z345,z78,z6])],[(0,[z1,z2,z11,z5,z6,z977]),(0,[z1,z2,z19,z69,z20,z6]),(0,[z1,z31,z4,z57,z5,z6]),(0,[z1,z2,z978,z4,z5,z6])]],
   [[(0,[z1,z979,z2,z4,z5,z6]),(0,[z980,z1,z2,z4,z5,z6]),(0,[z913,z1,z15,z4,z5,z6]),(0,[z1,z586,z11,z4,z5,z6]),(0,[z409,z243,z2,z4,z5,z6]),(0,[z44,z1,z2,z19,z5,z6]),(0,[z44,z868,z2,z4,z5,z6])],[(0,[z13,z1,z2,z4,z5,z370]),(0,[z1,z2,z981,z4,z5,z6]),(0,[z1,z2,z982,z4,z5,z6]),(0,[z142,z73,z3,z4,z5,z137]),(0,[z1,z2,z983,z4,z5,z6]),(0,[z1,z270,z4,z114,z5,z6]),(0,[z1,z2,z984,z4,z5,z6])],[(0,[z1,z2,z985,z4,z5,z6]),(0,[z1,z2,z436,z4,z5,z6]),(0,[z55,z1,z270,z4,z114,z6]),(0,[z44,z1,z986,z4,z5,z6]),(0,[z1,z2,z987,z4,z5,z6])],[(0,[z1,z2,z988,z4,z5,z6]),(0,[z424,z1,z2,z293,z5,z6]),(0,[z43,z1,z91,z4,z5,z6]),(0,[z340,z1,z91,z4,z5,z6]),(0,[z1,z2,z3,z756,z78,z6])],[(0,[z1,z2,z989,z4,z5,z6]),(0,[z1,z2,z3,z4,z990,z6]),(0,[z1,z11,z4,z5,z90,z6]),(0,[z991,z1,z2,z4,z5,z6]),(0,[z537,z1,z11,z4,z5,z6]),(0,[z1,z2,z992,z4,z5,z6]),(0,[z30,z1,z2,z4,z64,z6]),(0,[z875,z2,z3,z4,z5,z6])],[(0,[z1,z2,z993,z4,z5,z6]),(0,[z1,z2,z3,z4,z994,z6]),(0,[z729,z1,z2,z4,z5,z6]),(0,[z1,z15,z3,z464,z5,z6]),(0,[z13,z41,z1,z4,z5,z159]),(0,[z995,z2,z3,z4,z5,z6]),(0,[z1,z2,z996,z4,z5,z6])],[(0,[z188,z48,z19,z4,z5,z6]),(0,[z59,z13,z1,z2,z4,z60]),(0,[z997,z2,z3,z4,z5,z6]),(0,[z1,z91,z91,z4,z5,z6]),(0,[z1,z2,z998,z4,z5,z6])],[(0,[z35,z76,z1,z2,z5,z6]),(0,[z1,z15,z19,z16,z5,z6]),(0,[z43,z1,z2,z215,z78,z6])]],
   [[(0,[z1,z999,z3,z4,z5,z6]),(0,[z1,z11,z4,z103,z5,z6]),(0,[z729,z1,z11,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z920])],[(0,[z1,z2,z1000,z4,z5,z6]),(0,[z1,z2,z1001,z4,z5,z6]),(0,[z1,z2,z1002,z4,z5,z6]),(0,[z120,z1,z3,z4,z5,z159]),(0,[z203,z1,z2,z4,z5,z143]),(0,[z1,z15,z343,z16,z5,z6]),(0,[z44,z366,z2,z4,z5,z6]),(0,[z357,z2,z434,z4,z5,z6])],[(0,[z1003,z1,z2,z3,z4,z6]),(0,[z1,z2,z1004,z4,z5,z6]),(0,[z76,z1,z3,z12,z5,z6]),(0,[z1,z3,z4,z805,z152,z6]),(0,[z155,z41,z3,z4,z5,z159]),(0,[z1005,z1,z3,z4,z5,z6]),(0,[z43,z209,z2,z3,z78,z6]),(0,[z1,z2,z3,z4,z27,z764])],[(0,[z1,z1006,z2,z4,z5,z6]),(0,[z44,z1,z513,z4,z5,z6]),(0,[z73,z2,z11,z4,z5,z137]),(0,[z1,z15,z11,z4,z5,z6])],[(0,[z10,z2,z3,z4,z214,z6]),(0,[z13,z10,z2,z132,z5,z6])],[(0,[z1,z2,z4,z5,z6,z1007]),(0,[z527,z1,z2,z4,z5,z257]),(0,[z44,z1,z773,z4,z5,z6]),(0,[z44,z1,z2,z4,z5,z32]),(0,[z1,z2,z4,z5,z6,z445])],[(0,[z113,z729,z1,z4,z5,z6]),(0,[z1008,z1,z2,z4,z5,z6]),(0,[z1,z3,z4,z5,z1009,z6])],[(1,[z1,z3,z4,z805,z6])]],
   [[(0,[z430,z1,z11,z4,z5,z6]),(0,[z13,z1,z2,z69,z20,z6]),(0,[z1,z3,z814,z12,z5,z6]),(0,[z328,z1,z19,z4,z5,z6]),(0,[z194,z1,z3,z4,z5,z32]),(0,[z1,z2,z3,z4,z158,z553])],[(0,[z1,z2,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1010]),(0,[z1,z104,z3,z4,z5,z6]),(0,[z1,z164,z91,z4,z5,z6]),(0,[z13,z42,z1,z4,z5,z50]),(0,[z1,z3,z4,z5,z805,z6]),(0,[z44,z55,z1,z4,z114,z6]),(0,[z41,z1,z3,z4,z5,z914]),(0,[z44,z1,z2,z4,z5,z821]),(0,[z44,z1,z2,z487,z5,z6])],[(0,[z2,z80,z3,z4,z5,z370]),(0,[z1011,z2,z3,z4,z5,z6]),(0,[z1012,z1,z2,z3,z4,z5]),(0,[z1,z2,z1013,z4,z5,z6]),(0,[z1,z2,z1014,z4,z5,z6])],[(0,[z1,z480,z2,z4,z5,z6]),(0,[z1,z2,z249,z4,z5,z6]),(0,[z43,z1,z2,z3,z32,z78]),(0,[z59,z1,z2,z3,z4,z60]),(0,[z1015,z1,z2,z4,z5,z6])],[(0,[z1,z2,z1016,z4,z5,z6])],[(0,[z1,z80,z3,z4,z5,z370]),(0,[z1017,z1,z2,z4,z5,z6]),(0,[z1,z3,z4,z5,z914,z6]),(0,[z30,z1,z91,z4,z5,z6])],[(0,[z1018,z1,z2,z4,z5,z6]),(0,[z514,z2,z3,z4,z5,z75])],[(0,[z1,z3,z4,z5,z494,z6]),(0,[z1,z2,z1019,z4,z5,z6]),(0,[z1,z91,z4,z5,z116,z6])]],
   [[(0,[z1020,z1,z2,z4,z5,z6]),(0,[z87,z1,z196,z12,z5,z6]),(0,[z36,z1,z19,z4,z152,z6]),(0,[z1,z3,z4,z114,z805,z6]),(0,[z44,z1,z2,z45,z5,z6])],[(0,[z1,z2,z3,z1021,z5,z6]),(0,[z44,z1,z2,z17,z5,z6]),(0,[z1022,z1,z3,z4,z5,z6]),(0,[z1023,z1,z2,z4,z5,z6]),(0,[z1,z91,z4,z5,z21,z6]),(0,[z73,z513,z3,z4,z5,z137]),(0,[z1,z91,z4,z1024,z5,z6]),(0,[z482,z1,z2,z4,z5,z28]),(0,[z328,z30,z1,z4,z57,z6])],[(0,[z73,z2,z19,z4,z5,z137]),(0,[z13,z1,z662,z4,z5,z6]),(0,[z1025,z2,z3,z4,z5,z6]),(0,[z30,z1,z2,z4,z750,z6])],[(0,[z342,z2,z3,z4,z5,z137]),(0,[z10,z2,z11,z132,z5,z6]),(0,[z738,z1,z2,z4,z5,z6]),(0,[z1,z2,z1026,z4,z5,z6]),(0,[z44,z1,z956,z4,z5,z6]),(0,[z44,z1,z2,z162,z5,z6])],[(0,[z1027,z1,z2,z4,z5,z6]),(0,[z208,z2,z11,z4,z5,z6]),(0,[z113,z1,z436,z4,z5,z6]),(0,[z13,z1,z573,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1028]),(0,[z1029,z1,z91,z4,z5,z6]),(0,[z1030,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z5,z6,z1031]),(0,[z1032,z1,z2,z4,z5,z6]),(0,[z1,z11,z4,z5,z6,z163]),(0,[z44,z36,z1,z4,z152,z6]),(0,[z155,z271,z2,z4,z5,z6])],[(0,[z42,z1,z3,z4,z5,z50]),(0,[z1033,z1,z3,z4,z5,z6])],[(0,[z1,z513,z3,z4,z5,z6]),(0,[z1034,z1,z2,z4,z5,z6]),(0,[z1,z2,z1035,z4,z5,z6]),(0,[z155,z2,z551,z4,z5,z6]),(0,[z1,z2,z4,z5,z1036,z6]),(0,[z1,z2,z4,z5,z751,z6])]],
   [[(0,[z1,z2,z19,z4,z5,z6]),(0,[z1,z2,z1037,z4,z5,z6]),(0,[z1,z2,z937,z4,z5,z6]),(0,[z1,z476,z11,z4,z5,z6]),(0,[z43,z208,z2,z3,z78,z6]),(0,[z59,z1,z2,z3,z4,z94])],[(0,[z155,z2,z3,z4,z5,z6]),(0,[z1,z765,z3,z4,z5,z6]),(0,[z1038,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1039])],[(1,[z76,z1,z12,z5,z6]),(0,[z1,z2,z343,z4,z5,z6]),(0,[z409,z1,z91,z4,z5,z6]),(0,[z700,z1,z2,z19,z5,z6])],[(0,[z13,z142,z1,z4,z5,z6]),(0,[z1,z2,z185,z4,z5,z6]),(0,[z129,z1,z2,z11,z4,z5]),(0,[z13,z1,z91,z4,z5,z6]),(0,[z44,z297,z2,z4,z5,z6]),(0,[z41,z297,z3,z4,z5,z159]),(0,[z1,z2,z3,z22,z5,z89])],[(0,[z1,z2,z1040,z4,z5,z6]),(0,[z366,z2,z3,z4,z5,z6]),(0,[z1041,z1,z2,z4,z5,z6]),(0,[z35,z44,z1,z2,z5,z56]),(0,[z367,z1,z2,z4,z5,z6]),(0,[z44,z1,z2,z742,z5,z6]),(0,[z2,z4,z5,z215,z345,z6])],[(0,[z74,z513,z3,z4,z5,z6]),(0,[z1042,z1,z2,z4,z5,z6]),(0,[z1,z91,z4,z5,z75,z6]),(0,[z913,z1,z11,z4,z5,z6]),(0,[z76,z1,z15,z4,z5,z6]),(0,[z802,z2,z11,z4,z5,z6]),(0,[z1,z91,z4,z5,z152,z6]),(0,[z42,z1,z91,z4,z5,z6]),(0,[z1,z870,z3,z4,z5,z6]),(0,[z1043,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z370]),(0,[z1,z2,z3,z4,z958,z6]),(0,[z1,z97,z11,z4,z5,z6]),(0,[z55,z1,z91,z4,z5,z6]),(0,[z260,z1,z2,z4,z5,z751])],[(0,[z1,z2,z1044,z4,z5,z6]),(0,[z1045,z1,z2,z4,z5,z6]),(0,[z13,z194,z1,z4,z5,z6]),(0,[z289,z1,z2,z4,z5,z6]),(0,[z194,z3,z4,z5,z345,z6])]],
   [[(0,[z1,z2,z1046,z4,z5,z6]),(0,[z271,z1,z2,z4,z5,z6]),(0,[z1,z11,z4,z193,z5,z6]),(0,[z1,z2,z11,z22,z5,z23]),(0,[z113,z1,z4,z451,z5,z6]),(0,[z1,z91,z4,z5,z1047,z6]),(0,[z44,z1048,z2,z4,z5,z6]),(0,[z1049,z2,z19,z4,z5,z6])],[(0,[z118,z2,z3,z4,z127,z6])],[(0,[z13,z130,z80,z4,z5,z6]),(0,[z10,z2,z19,z132,z5,z6]),(0,[z118,z1,z91,z4,z5,z6]),(0,[z1,z2,z11,z4,z5,z32]),(0,[z1050,z1,z91,z4,z5,z6]),(0,[z1,z2,z19,z4,z158,z27])],[(0,[z1,z2,z4,z1051,z5,z6]),(0,[z1052,z2,z3,z4,z5,z6]),(0,[z1,z2,z1053,z4,z5,z6]),(0,[z100,z1,z870,z4,z5,z6])],[(0,[z1054,z1,z2,z4,z5,z6]),(0,[z44,z1,z2,z280,z5,z6]),(0,[z1,z2,z19,z4,z1055,z6])],[(0,[z1,z2,z3,z4,z214,z6]),(0,[z1056,z1,z2,z4,z5,z6]),(0,[z129,z1,z2,z4,z5,z215]),(1,[z1,z2,z3,z5,z920])],[(0,[z1057,z1,z2,z4,z5,z6]),(0,[z76,z36,z1,z4,z5,z6]),(0,[z1,z3,z4,z5,z50,z914]),(0,[z1058,z1,z91,z4,z5,z6]),(0,[z260,z1,z2,z4,z5,z28])],[(0,[z366,z194,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z1059,z4,z5,z6]),(0,[z1060,z1,z3,z4,z5,z6]),(0,[z717,z2,z61,z4,z5,z6]),(0,[z1061,z2,z3,z4,z5,z6]),(0,[z166,z1,z11,z4,z5,z6]),(0,[z1,z3,z4,z5,z494,z32])],[(0,[z9,z2,z3,z33,z199,z6]),(0,[z1,z2,z1062,z4,z5,z6])],[(0,[z1,z2,z1063,z4,z5,z6]),(0,[z424,z1,z11,z4,z5,z6]),(0,[z1,z19,z4,z5,z494,z6])],[(0,[z1064,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z1065,z5,z6]),(0,[z1066,z1,z2,z4,z5,z6]),(0,[z44,z1,z2,z4,z898,z6])],[(0,[z1067,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z726]),(0,[z191,z1,z91,z4,z5,z6]),(0,[z679,z2,z3,z33,z5,z6]),(0,[z44,z118,z2,z4,z127,z6]),(0,[z723,z1,z2,z3,z4,z6]),(0,[z1068,z1,z2,z4,z5,z6]),(0,[z35,z1,z2,z3,z5,z920])],[(0,[z188,z664,z3,z4,z5,z6]),(0,[z1,z1069,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1070,z6]),(0,[z1071,z2,z3,z4,z5,z6]),(0,[z129,z1,z2,z19,z4,z5]),(0,[z1,z2,z3,z69,z20,z6]),(0,[z2,z3,z4,z5,z345,z32]),(0,[z1072,z1,z2,z4,z5,z6])],[(1,[z1073,z3,z4,z5,z6]),(0,[z1074,z1,z2,z4,z5,z6]),(0,[z1,z2,z1075,z4,z5,z6])],[(0,[z1,z2,z226,z4,z5,z157]),(0,[z1076,z1,z2,z4,z5,z6]),(0,[z76,z1,z2,z167,z5,z6]),(0,[z1,z645,z11,z4,z5,z6]),(0,[z1,z2,z19,z22,z5,z23]),(0,[z1,z2,z19,z5,z6,z473]),(0,[z1,z2,z1077,z4,z5,z6])]],
   [[(0,[z1073,z80,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z1078,z6]),(0,[z43,z13,z1,z2,z78,z6]),(0,[z297,z3,z4,z5,z6,z159]),(0,[z123,z1,z2,z4,z64,z6]),(0,[z59,z1,z2,z117,z4,z60]),(0,[z1079,z1,z2,z4,z5,z6])],[(0,[z70,z2,z3,z4,z21,z6]),(0,[z360,z2,z3,z4,z21,z6]),(0,[z1,z2,z1080,z4,z5,z6]),(0,[z1,z91,z4,z5,z6,z159]),(0,[z44,z1,z1081,z4,z5,z6]),(0,[z1048,z2,z3,z4,z5,z6]),(0,[z1,z2,z19,z4,z5,z32]),(0,[z129,z194,z1,z3,z4,z5])],[(0,[z1082,z1,z2,z4,z5,z6]),(0,[z328,z1,z62,z4,z5,z6]),(0,[z1,z91,z4,z5,z6,z212])],[(1,[z2,z3,z841,z5,z6]),(0,[z2,z3,z4,z841,z5,z6]),(0,[z1,z2,z4,z5,z1083,z6]),(0,[z1,z11,z4,z236,z5,z6]),(0,[z35,z1,z2,z11,z5,z56]),(0,[z1084,z1,z2,z4,z5,z6]),(0,[z13,z1,z2,z4,z158,z27])],[(0,[z1,z2,z3,z4,z1085,z6]),(0,[z1,z2,z3,z1086,z5,z6]),(0,[z124,z1,z91,z4,z5,z6])],[(0,[z87,z1,z11,z12,z5,z6]),(0,[z1,z46,z4,z451,z5,z6]),(0,[z1,z15,z3,z16,z5,z6]),(0,[z1,z2,z1087,z4,z5,z6]),(0,[z366,z2,z3,z4,z5,z32]),(0,[z367,z1,z2,z4,z5,z32])],[(0,[z1,z2,z1088,z4,z5,z6]),(0,[z44,z155,z2,z4,z5,z6]),(0,[z1,z911,z3,z4,z5,z6])],[(0,[z1,z2,z1089,z4,z5,z6]),(0,[z1,z633,z11,z4,z5,z6]),(0,[z13,z1,z15,z16,z5,z6]),(0,[z1,z2,z4,z5,z6,z1090]),(0,[z1,z15,z88,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1091]),(0,[z1,z3,z4,z5,z914,z159])]],
   [[(0,[z1092,z1,z3,z4,z5,z6]),(0,[z1,z2,z1093,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1094]),(0,[z1,z2,z4,z1095,z5,z6]),(0,[z1096,z1,z3,z4,z5,z6]),(0,[z1097,z1,z2,z4,z5,z6])],[(0,[z130,z80,z3,z4,z5,z157]),(0,[z297,z2,z11,z4,z5,z6]),(0,[z13,z1,z104,z4,z5,z6]),(0,[z1,z2,z1098,z4,z5,z6]),(0,[z1099,z1,z2,z4,z5,z6]),(0,[z1,z91,z1100,z4,z5,z6]),(0,[z59,z1,z2,z153,z4,z60])],[(0,[z1,z2,z3,z4,z5,z1101]),(0,[z1,z2,z4,z1102,z5,z6]),(0,[z1103,z1,z2,z4,z5,z6]),(0,[z36,z1,z62,z4,z152,z6]),(0,[z1104,z2,z3,z4,z5,z6]),(0,[z44,z41,z1,z4,z5,z159]),(0,[z1,z2,z4,z57,z398,z6]),(0,[z1,z4,z5,z865,z494,z6])],[(0,[z188,z1,z91,z4,z5,z6]),(0,[z1,z15,z11,z12,z5,z6]),(0,[z1105,z1,z2,z4,z5,z6]),(0,[z1,z91,z4,z5,z27,z6]),(1,[z1,z2,z3,z756,z6]),(0,[z1033,z100,z1,z4,z5,z6])],[(0,[z1,z91,z4,z33,z5,z6]),(0,[z13,z73,z2,z4,z5,z137]),(0,[z1,z619,z3,z4,z5,z50]),(0,[z1,z2,z1106,z4,z5,z6]),(0,[z1,z1107,z3,z4,z5,z6]),(0,[z1,z2,z22,z5,z23,z445])],[(0,[z48,z534,z3,z4,z5,z6]),(0,[z1,z2,z4,z1108,z5,z6]),(0,[z589,z1,z2,z19,z5,z6]),(0,[z2,z3,z4,z1109,z5,z6]),(0,[z1110,z1,z2,z4,z5,z6]),(0,[z1,z149,z11,z4,z5,z6]),(0,[z1,z2,z88,z4,z5,z6]),(0,[z87,z1,z4,z451,z5,z6]),(0,[z43,z44,z1,z2,z78,z6]),(0,[z1111,z1,z2,z3,z4,z5]),(0,[z1,z2,z19,z584,z5,z6]),(0,[z43,z1,z2,z3,z78,z6])],[(0,[z1,z2,z3,z1112,z5,z6]),(0,[z328,z1,z3,z4,z5,z6]),(0,[z180,z1,z11,z4,z114,z6]),(0,[z1113,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1114]),(0,[z1,z894,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1115,z6]),(0,[z76,z1,z2,z4,z5,z6]),(0,[z1116,z2,z3,z4,z5,z6]),(0,[z406,z1,z2,z4,z5,z535])]],
   [[(0,[z130,z80,z3,z4,z5,z6]),(0,[z1,z1081,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z779,z6]),(0,[z1,z2,z93,z293,z5,z6]),(0,[z1,z297,z3,z4,z5,z159]),(0,[z42,z1,z3,z4,z5,z914]),(0,[z366,z367,z2,z4,z5,z6]),(0,[z1,z2,z1117,z4,z5,z6]),(0,[z1118,z1,z2,z4,z5,z6])],[(0,[z1073,z2,z3,z4,z5,z6]),(0,[z49,z107,z2,z4,z5,z6]),(0,[z18,z2,z3,z4,z214,z6]),(0,[z123,z1,z91,z4,z5,z6])],[(0,[z1,z2,z4,z1119,z5,z6]),(0,[z1,z1120,z3,z4,z5,z6]),(0,[z1121,z1,z2,z4,z5,z6]),(0,[z161,z1,z2,z4,z5,z6]),(0,[z729,z1,z164,z4,z5,z6]),(0,[z313,z1,z2,z4,z377,z6]),(0,[z1122,z1,z2,z4,z5,z6]),(0,[z1,z91,z4,z5,z6,z60])],[(0,[z13,z1,z2,z4,z214,z6]),(0,[z1,z2,z1123,z4,z5,z6]),(0,[z1,z91,z4,z4,z5,z6]),(0,[z1,z2,z3,z22,z5,z920])],[(0,[z1,z2,z222,z19,z5,z6]),(0,[z87,z1,z19,z12,z5,z6]),(0,[z1124,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z215,z6])],[(0,[z1,z2,z11,z4,z5,z157]),(0,[z2,z3,z4,z241,z21,z6]),(0,[z260,z1,z2,z4,z5,z324]),(0,[z1125,z1,z2,z4,z5,z6]),(0,[z1,z2,z1126,z4,z5,z6]),(0,[z1,z2,z3,z4,z750,z6]),(0,[z367,z2,z4,z5,z345,z6]),(1,[z1,z870,z4,z5,z6])],[(0,[z477,z1,z11,z4,z5,z6]),(1,[z1,z91,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1127]),(0,[z36,z1,z3,z4,z152,z6]),(0,[z44,z42,z1,z4,z5,z50]),(0,[z1,z2,z3,z4,z5,z792]),(0,[z1,z2,z3,z4,z5,z949]),(0,[z1,z2,z4,z5,z750,z6])],[(0,[z44,z188,z48,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1128]),(0,[z13,z208,z2,z4,z5,z6]),(1,[z1,z3,z814,z5,z6]),(0,[z44,z1,z2,z4,z963,z6]),(0,[z1,z2,z4,z5,z442,z6])]],
   [[(1,[z80,z3,z4,z5,z370]),(0,[z1,z2,z1129,z4,z5,z6]),(0,[z1,z411,z11,z4,z5,z6]),(0,[z1,z2,z1130,z4,z5,z6])],[(0,[z1,z11,z4,z285,z5,z6]),(0,[z1,z2,z4,z451,z5,z6]),(0,[z160,z1,z2,z4,z5,z28]),(0,[z44,z1,z31,z4,z5,z6])],[(0,[z1131,z1,z2,z4,z5,z6]),(0,[z188,z48,z7,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1132]),(0,[z142,z908,z1,z4,z5,z6]),(0,[z1133,z1,z2,z4,z5,z6]),(0,[z44,z1,z1134,z4,z5,z6]),(0,[z1135,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1136])],[(0,[z1,z2,z293,z4,z5,z6]),(0,[z76,z1,z2,z19,z5,z6]),(0,[z1137,z1,z2,z4,z5,z6]),(0,[z1,z91,z4,z5,z258,z6]),(0,[z129,z367,z1,z2,z4,z5])],[(0,[z1,z2,z1138,z4,z5,z6]),(0,[z9,z2,z3,z841,z5,z6])],[(0,[z1,z2,z1139,z4,z5,z6]),(0,[z1,z2,z1140,z4,z5,z6]),(0,[z1,z2,z3,z1141,z5,z6]),(0,[z1142,z2,z3,z4,z5,z6]),(0,[z1,z2,z1143,z4,z5,z6]),(0,[z35,z1,z91,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z651,z1,z11,z4,z5,z6]),(0,[z1,z2,z1144,z4,z5,z6]),(0,[z59,z44,z1,z2,z4,z60]),(0,[z35,z1,z2,z3,z630,z5])],[(0,[z1,z2,z3,z4,z1145,z6]),(0,[z120,z1,z11,z4,z5,z6]),(0,[z1146,z1,z2,z4,z5,z6]),(0,[z1,z11,z4,z311,z5,z6]),(0,[z144,z1,z15,z16,z5,z6]),(0,[z1,z2,z1147,z4,z5,z6])]],
   [[(0,[z1,z1148,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z881]),(0,[z1,z2,z19,z5,z557,z6]),(0,[z1,z2,z4,z57,z750,z6])],[(0,[z1149,z1,z3,z4,z5,z6]),(0,[z10,z2,z3,z841,z5,z6]),(0,[z74,z2,z11,z4,z5,z75]),(0,[z1,z443,z11,z4,z5,z6]),(0,[z144,z1,z104,z4,z5,z6])],[(0,[z1150,z1,z2,z4,z5,z6]),(0,[z366,z2,z3,z4,z127,z6]),(0,[z1,z91,z11,z4,z5,z6]),(0,[z1,z436,z91,z4,z5,z6]),(0,[z43,z366,z2,z3,z78,z6])],[(0,[z80,z3,z4,z5,z137,z159]),(0,[z1,z15,z46,z16,z5,z6]),(0,[z1,z91,z4,z5,z50,z6])],[(0,[z1,z2,z19,z4,z5,z157]),(0,[z1073,z1,z3,z4,z5,z6]),(0,[z49,z717,z2,z4,z5,z6]),(0,[z1,z2,z11,z4,z199,z6]),(0,[z1151,z1,z2,z4,z5,z6]),(0,[z1,z11,z4,z327,z5,z6]),(0,[z100,z1,z2,z69,z20,z6]),(0,[z1,z2,z4,z5,z6,z1152])],[(0,[z1,z2,z4,z1153,z5,z6]),(0,[z1,z2,z1154,z4,z5,z6]),(0,[z36,z1,z782,z4,z5,z6]),(0,[z1,z243,z91,z4,z5,z6]),(0,[z238,z1,z91,z4,z5,z6]),(0,[z44,z1,z2,z684,z5,z6]),(0,[z1155,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1156,z6]),(0,[z1157,z1,z2,z4,z5,z6]),(0,[z1158,z1,z2,z4,z5,z6]),(0,[z1159,z1,z2,z4,z5,z6]),(0,[z245,z1,z2,z4,z139,z6]),(0,[z42,z198,z1,z4,z5,z50]),(0,[z418,z1,z91,z4,z5,z6]),(0,[z1,z2,z3,z4,z832,z6]),(0,[z1049,z2,z3,z4,z5,z6])],[(0,[z209,z2,z11,z4,z5,z6]),(0,[z129,z1,z3,z4,z5,z494])]],
   [[(0,[z44,z1,z2,z690,z5,z6]),(0,[z1160,z2,z3,z4,z5,z6]),(0,[z1161,z1,z2,z4,z5,z6]),(0,[z1162,z1,z2,z4,z5,z6]),(0,[z1163,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z158,z27])],[(0,[z13,z1,z234,z4,z5,z6]),(0,[z1,z2,z1164,z4,z5,z6]),(0,[z1,z513,z3,z4,z5,z75]),(0,[z1165,z1,z2,z4,z5,z6]),(0,[z2,z11,z4,z5,z820,z6]),(0,[z87,z1,z3,z311,z5,z6]),(0,[z1,z2,z1166,z4,z5,z6]),(0,[z238,z1,z2,z4,z258,z6]),(0,[z44,z1,z2,z305,z5,z6])],[(0,[z1167,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z1055,z6]),(0,[z113,z13,z1,z4,z5,z6]),(0,[z55,z1,z3,z4,z114,z6]),(0,[z1,z2,z1168,z4,z5,z6]),(0,[z1,z2,z4,z1169,z5,z6]),(0,[z1170,z1,z91,z4,z5,z6]),(0,[z1,z4,z5,z215,z494,z6]),(0,[z1,z2,z4,z5,z1171,z6])],[(0,[z395,z1,z2,z4,z5,z6]),(0,[z1172,z1,z2,z4,z5,z6]),(0,[z1,z2,z1173,z4,z5,z6]),(0,[z1174,z1,z2,z4,z5,z6])],[(0,[z1,z2,z1175,z4,z5,z6]),(0,[z1,z2,z3,z4,z1176,z5]),(0,[z18,z2,z3,z4,z779,z6]),(0,[z113,z1,z62,z4,z5,z6]),(0,[z181,z1,z15,z16,z5,z6]),(0,[z44,z194,z1,z4,z5,z6]),(0,[z194,z1,z998,z4,z5,z6])],[(0,[z80,z3,z4,z5,z6,z370]),(0,[z1,z2,z1177,z4,z5,z6]),(0,[z1,z164,z11,z4,z5,z6]),(0,[z1,z2,z1178,z4,z5,z6]),(0,[z1,z2,z4,z5,z215,z32]),(0,[z1179,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1180,z6])],[(0,[z1181,z1,z3,z4,z5,z6]),(0,[z1,z2,z1182,z4,z5,z6]),(0,[z1,z91,z4,z158,z5,z6]),(0,[z181,z1,z104,z4,z5,z6]),(0,[z260,z1,z91,z4,z5,z6]),(0,[z1,z2,z4,z750,z14,z6])],[(0,[z44,z130,z80,z4,z5,z6]),(0,[z9,z1,z91,z4,z5,z6]),(0,[z1183,z1,z2,z4,z5,z6]),(0,[z1,z11,z4,z5,z356,z6]),(0,[z1,z2,z3,z4,z5,z764])]],
   [[(0,[z188,z48,z480,z4,z5,z6]),(0,[z1,z2,z504,z4,z5,z6]),(0,[z1,z2,z3,z4,z1184,z6]),(0,[z1,z2,z4,z5,z1185,z6]),(0,[z1,z2,z4,z5,z6,z1186]),(0,[z1,z2,z1187,z4,z5,z6]),(0,[z1,z513,z171,z4,z5,z6]),(0,[z74,z2,z19,z4,z5,z75]),(0,[z1188,z1,z2,z4,z5,z6])],[(0,[z1,z320,z11,z4,z5,z6]),(0,[z1,z46,z4,z12,z5,z6]),(0,[z36,z1,z270,z4,z5,z6]),(0,[z36,z1,z528,z4,z152,z6]),(0,[z1,z91,z19,z4,z5,z6])],[(1,[z513,z3,z4,z5,z137]),(0,[z1189,z2,z3,z4,z5,z6]),(0,[z13,z672,z1,z4,z5,z6]),(0,[z1190,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1191]),(0,[z48,z1073,z3,z4,z5,z6]),(0,[z1,z2,z19,z4,z199,z6]),(0,[z44,z1,z2,z693,z5,z6]),(0,[z1,z2,z4,z5,z1192,z6]),(0,[z76,z1,z2,z45,z5,z6]),(0,[z1,z91,z4,z5,z1193,z6]),(0,[z44,z1,z4,z5,z494,z6]),(0,[z1,z2,z1194,z4,z5,z6])],[(0,[z1,z2,z7,z4,z5,z6]),(0,[z1195,z1,z2,z4,z5,z6]),(0,[z10,z1,z91,z4,z5,z6]),(0,[z1,z31,z11,z4,z5,z6]),(0,[z41,z1,z11,z4,z5,z159]),(0,[z1,z2,z4,z5,z1196,z6]),(0,[z13,z328,z1,z4,z5,z6]),(0,[z1,z91,z16,z4,z5,z6]),(0,[z1197,z1,z2,z4,z5,z6]),(0,[z404,z1,z2,z4,z5,z212]),(0,[z1,z744,z3,z4,z5,z6]),(0,[z44,z1,z2,z239,z5,z6]),(0,[z471,z1,z2,z4,z5,z38])],[(0,[z1073,z130,z3,z4,z5,z6]),(0,[z1,z488,z11,z4,z5,z6]),(0,[z1,z2,z1198,z4,z5,z6]),(0,[z181,z1,z2,z293,z5,z6]),(0,[z1,z2,z3,z22,z5,z23]),(0,[z1199,z1,z2,z4,z5,z6])],[(0,[z188,z1073,z3,z4,z5,z6]),(0,[z357,z2,z61,z4,z5,z6]),(0,[z107,z1,z91,z4,z5,z6]),(0,[z1,z15,z46,z4,z5,z6]),(0,[z1,z11,z4,z5,z6,z375]),(0,[z1,z1200,z2,z4,z5,z6]),(0,[z1,z1134,z3,z4,z5,z6]),(0,[z208,z2,z19,z4,z5,z6]),(0,[z209,z2,z19,z4,z5,z6])],[(0,[z1,z11,z4,z377,z5,z6]),(0,[z194,z1,z11,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z1201]),(0,[z1,z1202,z2,z4,z5,z6]),(0,[z1,z2,z1203,z4,z5,z6]),(0,[z525,z1,z11,z4,z5,z6]),(0,[z1,z2,z4,z1204,z5,z6]),(0,[z1,z2,z4,z5,z6,z1205])],[(0,[z2,z3,z841,z33,z5,z6]),(0,[z1,z2,z528,z4,z5,z6]),(0,[z87,z1,z88,z12,z5,z6]),(0,[z1206,z2,z3,z4,z5,z6]),(0,[z87,z1,z436,z12,z5,z6]),(1,[z1,z3,z4,z5,z914])],[(0,[z1207,z1,z2,z4,z5,z6])],[(0,[z9,z13,z2,z33,z5,z6]),(0,[z1,z2,z4,z5,z6,z1208]),(0,[z42,z297,z3,z4,z5,z6])],[(0,[z13,z1,z2,z4,z5,z6]),(0,[z142,z1,z3,z4,z5,z6]),(0,[z1,z2,z46,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1209,z6]),(0,[z1,z1210,z2,z4,z5,z6]),(0,[z49,z2,z4,z493,z5,z6]),(0,[z2,z3,z4,z1211,z5,z6]),(0,[z701,z1,z11,z4,z5,z6]),(0,[z1,z2,z4,z742,z5,z6]),(0,[z1212,z2,z3,z4,z5,z6]),(0,[z1,z2,z153,z4,z5,z6])],[(0,[z141,z1,z3,z4,z5,z159]),(0,[z359,z10,z2,z132,z5,z6]),(0,[z1,z687,z11,z4,z5,z6]),(0,[z1213,z2,z3,z4,z5,z6]),(0,[z1,z2,z1214,z4,z5,z6])],[(0,[z13,z1,z11,z4,z5,z6]),(0,[z1,z2,z638,z4,z5,z423]),(1,[z1,z2,z3,z4,z764])]],
   [[(0,[z120,z80,z3,z4,z5,z6]),(0,[z18,z13,z2,z4,z21,z6]),(0,[z1215,z1,z2,z4,z5,z6]),(0,[z1,z2,z1216,z4,z5,z6]),(0,[z1,z2,z1217,z4,z5,z6]),(0,[z1,z104,z91,z4,z5,z6])],[(0,[z129,z13,z1,z2,z4,z5]),(0,[z1,z91,z4,z5,z535,z6]),(0,[z1218,z1,z3,z4,z5,z6]),(0,[z1219,z2,z3,z4,z5,z6]),(0,[z1,z2,z870,z4,z5,z6])],[(0,[z13,z74,z2,z4,z5,z75]),(0,[z683,z13,z1,z4,z5,z6]),(0,[z1,z91,z46,z4,z5,z6]),(0,[z24,z1,z2,z4,z5,z6]),(0,[z30,z1,z2,z4,z57,z6]),(0,[z1,z2,z1220,z4,z5,z6])],[(0,[z1,z1221,z2,z4,z5,z6]),(0,[z1,z2,z3,z402,z20,z6]),(0,[z142,z72,z1,z4,z5,z6]),(0,[z1,z2,z1222,z4,z5,z6]),(0,[z1,z222,z11,z12,z5,z6]),(0,[z1,z2,z1223,z4,z5,z6]),(0,[z1,z2,z3,z4,z1224,z6]),(0,[z1,z2,z3,z814,z5,z6]),(0,[z41,z1,z19,z4,z5,z159])],[(0,[z1,z2,z1225,z4,z5,z6]),(0,[z611,z1,z3,z4,z5,z159]),(0,[z13,z209,z2,z4,z5,z6]),(0,[z1,z2,z1226,z4,z5,z6]),(0,[z1,z2,z1227,z4,z5,z6]),(0,[z1,z2,z4,z5,z1228,z6])],[(0,[z1229,z1,z2,z4,z5,z6]),(0,[z100,z1,z2,z4,z5,z6])],[(0,[z1,z2,z1230,z4,z5,z6]),(0,[z1,z1231,z3,z4,z5,z6]),(0,[z1,z2,z1232,z4,z5,z6]),(0,[z1,z2,z3,z4,z805,z6]),(0,[z44,z1,z104,z4,z5,z6]),(0,[z194,z1,z19,z4,z5,z6]),(0,[z245,z1,z31,z4,z5,z6])],[(0,[z188,z48,z3,z4,z5,z6]),(0,[z76,z1,z2,z12,z5,z6]),(0,[z2,z3,z4,z5,z6,z1233])]],
   [[(0,[z1234,z1,z2,z4,z5,z6]),(0,[z1,z2,z1235,z4,z5,z6]),(0,[z1,z2,z93,z19,z5,z6]),(0,[z194,z367,z1,z4,z5,z6])],[(0,[z44,z1,z2,z4,z5,z370]),(0,[z188,z13,z48,z4,z5,z6]),(0,[z44,z73,z2,z4,z5,z137]),(0,[z1,z2,z3,z1236,z5,z6]),(0,[z1,z2,z4,z5,z116,z38]),(0,[z1237,z2,z3,z4,z5,z6])],[(0,[z76,z1,z11,z12,z5,z6]),(0,[z44,z1,z953,z4,z5,z6]),(0,[z1,z2,z117,z4,z5,z6])],[(0,[z48,z1,z91,z4,z5,z6]),(0,[z1,z1238,z3,z4,z5,z6]),(0,[z1,z2,z1239,z4,z5,z6]),(0,[z1,z91,z4,z5,z14,z6]),(0,[z2,z3,z4,z5,z1240,z6]),(0,[z1,z2,z19,z5,z6,z666]),(0,[z1,z871,z2,z4,z5,z6])],[(0,[z1241,z1,z2,z4,z5,z6]),(0,[z36,z1,z11,z4,z5,z6]),(0,[z396,z1,z91,z4,z5,z6]),(0,[z1,z1242,z3,z4,z5,z6])],[(0,[z1,z228,z11,z4,z5,z6]),(0,[z72,z73,z2,z4,z5,z137]),(0,[z2,z11,z4,z5,z345,z6]),(0,[z44,z1,z2,z293,z5,z6]),(0,[z124,z1,z2,z4,z5,z116]),(0,[z1,z2,z4,z5,z6,z1243])],[(0,[z107,z414,z2,z4,z5,z6]),(0,[z1,z2,z1244,z4,z5,z6]),(0,[z1,z16,z4,z451,z5,z6]),(0,[z1,z91,z4,z5,z6,z28]),(0,[z129,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z69,z756,z6])],[(0,[z1245,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z1246,z6]),(0,[z1,z2,z1247,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z977]),(0,[z1248,z2,z3,z4,z5,z6]),(0,[z1,z986,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z920])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 509) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 509).take 514) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1023).take 310) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1333)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [509, 514, 310] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 77).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 77).take 71).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 148).take 73).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 221).take 35).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [77, 71, 73, 35] = true :=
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

end PEqualNP.Outside.L_meta_86007

theorem PEqualNP.Outside.L_meta_86007 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241832 * 2 ^ 32 + 4008239232) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 4008239232) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_86007.solve