import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61048_aux
namespace Transfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)

def pick (b t f : Bool) : Bool := Bool.rec (motive := fun _ => Bool) f t b

theorem pick_eq (b t f : Bool) : pick b t f = if b then t else f := by cases b <;> rfl

def bitN (s c : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight s c) 1) 1

theorem bitN_eq (s c : ℕ) : bitN s c = s.testBit c := by
  have h1 : Nat.land (Nat.shiftRight s c) 1 = (s >>> c) % 2 := Nat.and_one_is_mod _
  have h2 : s.testBit c = decide ((s >>> c) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rw [h2]
  unfold bitN
  rw [h1]
  by_cases h : (s >>> c) % 2 = 1
  · rw [h]; rfl
  · rw [decide_eq_false h]
    exact Bool.eq_false_iff.2 fun hh => h (Nat.eq_of_beq_eq_true hh)

def ext1 (c s : ℕ) (L : List ℕ) (k : List ℕ → ℕ → Bool) : Bool :=
  pick (bitN s c) (k L s) (st (Nat.lor s (Nat.pow 2 c)) fun s' => k (c :: L) s')

def grow (z : ℕ) (ws : List ℕ) : ℕ → List ℕ → (List ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → List ℕ → (List ℕ → ℕ → Bool) → Bool) (fun s L k => k L s)
    (fun b _ ih s L k => st (Nat.land z b) fun p => ext1 p s L fun L s =>
      st (Nat.lor z b) fun q => ext1 q s L fun L s => ih s L k) ws

def anyb (goal z : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun b _ ih => pick (Nat.beq (Nat.land z b) goal) true
      (pick (Nat.beq (Nat.lor z b) goal) true ih)) ws

def chk (M goal : ℕ) (ws L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun z _ ih => pick (Nat.beq z goal) true (pick (Nat.beq (Nat.xor z M) goal) true
      (pick (anyb goal z ws) true ih))) L

def loop (goal : ℕ) (f : ℕ → List ℕ → Bool) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun z post ih => pick (Nat.beq z goal) true (pick (f z post) true ih)) L

def srch (M goal : ℕ) (j : ℕ) : List ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → ℕ → List ℕ → Bool) (fun ws _ L => chk M goal ws L)
    (fun _ ih ws s L => loop goal (fun z post => st (Nat.xor z M) fun q => ext1 q s post fun L s =>
      grow z ws s L fun L s => ih (z :: ws) s L) L) j

theorem ext1_spec (c s : ℕ) (L : List ℕ) : ∃ L' s', (∀ k, ext1 c s L k = k L' s') ∧
    (∀ d ∈ L, d ∈ L') ∧ (c ∈ L' ∨ s.testBit c = true) ∧
    (∀ d, s'.testBit d = true → s.testBit d = true ∨ d ∈ L') := by
  by_cases h : s.testBit c = true
  · refine ⟨L, s, fun k => ?_, fun d hd => hd, .inr h, fun d hd => .inl hd⟩
    unfold ext1
    rw [bitN_eq, h]; rfl
  · refine ⟨c :: L, s ||| 2 ^ c, fun k => ?_, fun d hd => List.mem_cons_of_mem _ hd,
      .inl List.mem_cons_self, fun d hd => ?_⟩
    · unfold ext1
      rw [bitN_eq, Bool.eq_false_iff.2 h]; rfl
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hd
      rcases hd with hd | hd
      · exact .inl hd
      · have : c = d := of_decide_eq_true hd
        exact .inr (this ▸ List.mem_cons_self)

theorem grow_spec (z : ℕ) : ∀ (ws : List ℕ) (s : ℕ) (L : List ℕ), ∃ L' s',
    (∀ k, grow z ws s L k = k L' s') ∧ (∀ d ∈ L, d ∈ L') ∧
    (∀ b ∈ ws, (z &&& b ∈ L' ∨ s.testBit (z &&& b) = true) ∧
      (z ||| b ∈ L' ∨ s.testBit (z ||| b) = true)) ∧
    (∀ d, s'.testBit d = true → s.testBit d = true ∨ d ∈ L') := by
  intro ws
  induction ws with
  | nil => intro s L; exact ⟨L, s, fun k => rfl, fun d hd => hd, by simp, fun d hd => .inl hd⟩
  | cons b ws ih =>
    intro s L
    obtain ⟨L1, s1, e1, m1, c1, t1⟩ := ext1_spec (z &&& b) s L
    obtain ⟨L2, s2, e2, m2, c2, t2⟩ := ext1_spec (z ||| b) s1 L1
    obtain ⟨L3, s3, e3, m3, c3, t3⟩ := ih s2 L2
    have back1 : ∀ d, s1.testBit d = true → d ∈ L3 ∨ s.testBit d = true := fun d hd =>
      (t1 d hd).elim .inr fun h => .inl (m3 d (m2 d h))
    have back2 : ∀ d, s2.testBit d = true → d ∈ L3 ∨ s.testBit d = true := fun d hd =>
      (t2 d hd).elim (back1 d) fun h => .inl (m3 d h)
    refine ⟨L3, s3, fun k => ?_, fun d hd => m3 d (m2 d (m1 d hd)), ?_, ?_⟩
    · change ext1 (z &&& b) s L (fun L s => ext1 (z ||| b) s L fun L s => grow z ws s L k) = _
      rw [e1, e2, e3]
    · intro b' hb'
      rcases List.mem_cons.1 hb' with rfl | hb'
      · refine ⟨c1.imp (fun h => m3 _ (m2 _ h)) id, ?_⟩
        rcases c2 with h | h
        · exact .inl (m3 _ h)
        · exact back1 _ h
      · obtain ⟨p, q⟩ := c3 b' hb'
        exact ⟨p.elim .inl (back2 _), q.elim .inl (back2 _)⟩
    · intro d hd
      rcases t3 d hd with h | h
      · exact (back2 d h).symm
      · exact .inr h

def Ob (M : ℕ) (ws : List ℕ) (d : ℕ) : Prop :=
  d = M ∨ (∃ a ∈ ws, d = a ^^^ M) ∨ ∃ a ∈ ws, ∃ b ∈ ws, d = a &&& b ∨ d = a ||| b

def Der (M : ℕ) : List ℕ → List ℕ → Prop
  | _, [] => True
  | ws, d :: D => (d ∈ 0 :: ws ∨ Ob M ws d) ∧ Der M (d :: ws) D

theorem Ob_mono {M : ℕ} {ws ws' : List ℕ} (h : ∀ x ∈ 0 :: ws, x ∈ 0 :: ws') {d : ℕ}
    (hd : d ∈ 0 :: ws ∨ Ob M ws d) : d ∈ 0 :: ws' ∨ Ob M ws' d := by
  have hz : ∀ x ∈ ws, x = 0 ∨ x ∈ ws' := fun x hx => List.mem_cons.1 (h x (List.mem_cons_of_mem _ hx))
  have m0 : (0 : ℕ) ∈ 0 :: ws' := List.mem_cons_self
  rcases hd with hd | rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl | rfl⟩
  · exact .inl (h d hd)
  · exact .inr (.inl rfl)
  · rcases hz a ha with rfl | ha
    · exact .inr (.inl (by simp))
    · exact .inr (.inr (.inl ⟨a, ha, rfl⟩))
  · rcases hz a ha with rfl | ha
    · exact .inl (by simp)
    · rcases hz b hb with rfl | hb
      · exact .inl (by simp)
      · exact .inr (.inr (.inr ⟨a, ha, b, hb, .inl rfl⟩))
  · rcases hz a ha with rfl | ha
    · exact .inl (by simpa using h b (List.mem_cons_of_mem _ hb))
    · rcases hz b hb with rfl | hb
      · exact .inl (by simpa using Or.inr ha)
      · exact .inr (.inr (.inr ⟨a, ha, b, hb, .inr rfl⟩))

theorem Der_mono (M : ℕ) : ∀ (D ws ws' : List ℕ), (∀ x ∈ 0 :: ws, x ∈ 0 :: ws') →
    Der M ws D → Der M ws' D := by
  intro D
  induction D with
  | nil => intro ws ws' _ _; trivial
  | cons d D ih =>
    intro ws ws' h hD
    refine ⟨Ob_mono h hD.1, ih _ _ ?_ hD.2⟩
    intro x hx
    simp only [List.mem_cons] at hx h ⊢
    rcases hx with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · rcases h x (.inr hx) with h | h
      · exact .inl h
      · exact .inr (.inr h)

theorem Der_filter (M z : ℕ) : ∀ (D ws ws' : List ℕ), (∀ x ∈ 0 :: ws, x ∈ 0 :: ws') → z ∈ ws' →
    Der M ws D → Der M ws' (D.filter fun x => decide (x ≠ z)) := by
  intro D
  induction D with
  | nil => intro ws ws' _ _ _; trivial
  | cons d D ih =>
    intro ws ws' h hz hD
    have hsub : ∀ ws'' : List ℕ, (∀ x ∈ 0 :: ws', x ∈ 0 :: ws'') → d ∈ 0 :: ws'' →
        ∀ x ∈ 0 :: d :: ws, x ∈ 0 :: ws'' := by
      intro ws'' h2 hd x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hd
        · exact h2 x (h x (List.mem_cons_of_mem _ hx))
    by_cases hdz : d = z
    · subst hdz
      rw [List.filter_cons_of_neg (by simp)]
      exact ih _ _ (hsub ws' (fun x hx => hx) (List.mem_cons_of_mem _ hz)) hz hD.2
    · rw [List.filter_cons_of_pos (by simpa using hdz)]
      refine ⟨Ob_mono h hD.1, ih _ _ (hsub (d :: ws') ?_ (by simp)) (List.mem_cons_of_mem _ hz) hD.2⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)

theorem Der_first (M goal : ℕ) (ws : List ℕ) (hg : goal ∉ 0 :: ws) : ∀ D : List ℕ, Der M ws D →
    goal ∈ D → ∃ d ∈ D, d ∉ 0 :: ws ∧ Ob M ws d := by
  intro D
  induction D with
  | nil => intro _ h; simp at h
  | cons d D ih =>
    intro hD hgD
    by_cases hd : d ∈ 0 :: ws
    · have hne : goal ≠ d := fun e => hg (e ▸ hd)
      have hD' : Der M ws D := Der_mono M D (d :: ws) ws (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact hd
          · exact List.mem_cons_of_mem _ hx) hD.2
      obtain ⟨e, he, h⟩ := ih hD' ((List.mem_cons.1 hgD).resolve_left hne)
      exact ⟨e, List.mem_cons_of_mem _ he, h⟩
    · exact ⟨d, List.mem_cons_self, hd, hD.1.resolve_left hd⟩

theorem Ob_cons {M z d : ℕ} {ws : List ℕ} (h : Ob M (z :: ws) d) :
    Ob M ws d ∨ d = z ^^^ M ∨ (∃ b ∈ ws, d = z &&& b ∨ d = z ||| b) ∨ d ∈ 0 :: z :: ws := by
  rcases h with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, hd⟩
  · exact .inl (.inl rfl)
  · rcases List.mem_cons.1 ha with rfl | ha
    · exact .inr (.inl rfl)
    · exact .inl (.inr (.inl ⟨a, ha, rfl⟩))
  · rcases List.mem_cons.1 ha with ea | ha'
    · rcases List.mem_cons.1 hb with eb | hb'
      · refine .inr (.inr (.inr ?_))
        subst ea; subst eb
        rcases hd with rfl | rfl <;> simp
      · subst ea
        exact .inr (.inr (.inl ⟨b, hb', hd⟩))
    · rcases List.mem_cons.1 hb with eb | hb'
      · refine .inr (.inr (.inl ⟨a, ha', ?_⟩))
        subst eb
        rcases hd with rfl | rfl
        · exact .inl (Nat.and_comm _ _)
        · exact .inr (Nat.or_comm _ _)
      · exact .inl (.inr (.inr ⟨a, ha', b, hb', hd⟩))

theorem pick_true {b t f : Bool} (h : b = true ∧ t = true ∨ b = false ∧ f = true) :
    pick b t f = true := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem pick_or {b f : Bool} (h : b = true ∨ f = true) : pick b true f = true := by
  cases b
  · exact (h.resolve_left (by simp))
  · rfl

theorem beq_self (a : ℕ) : Nat.beq a a = true := Nat.beq_refl a

theorem anyb_true (goal z : ℕ) (ws : List ℕ) (h : ∃ b ∈ ws, goal = z &&& b ∨ goal = z ||| b) :
    anyb goal z ws = true := by
  induction ws with
  | nil => simp at h
  | cons c ws ih =>
    change pick (Nat.beq (z &&& c) goal) true (pick (Nat.beq (z ||| c) goal) true (anyb goal z ws)) = true
    obtain ⟨b, hb, hd⟩ := h
    rcases List.mem_cons.1 hb with rfl | hb
    · rcases hd with rfl | rfl
      · exact pick_or (.inl (beq_self _))
      · exact pick_or (.inr (pick_or (.inl (beq_self _))))
    · exact pick_or (.inr (pick_or (.inr (ih ⟨b, hb, hd⟩))))

theorem chk_true (M goal : ℕ) (ws L : List ℕ)
    (h : ∃ z ∈ L, z = goal ∨ goal = z ^^^ M ∨ ∃ b ∈ ws, goal = z &&& b ∨ goal = z ||| b) :
    chk M goal ws L = true := by
  induction L with
  | nil => simp at h
  | cons c L ih =>
    change pick (Nat.beq c goal) true (pick (Nat.beq (c ^^^ M) goal) true
      (pick (anyb goal c ws) true (chk M goal ws L))) = true
    obtain ⟨z, hz, hd⟩ := h
    rcases List.mem_cons.1 hz with rfl | hz
    · rcases hd with rfl | rfl | hd
      · exact pick_or (.inl (beq_self _))
      · exact pick_or (.inr (pick_or (.inl (beq_self _))))
      · exact pick_or (.inr (pick_or (.inr (pick_or (.inl (anyb_true _ _ _ hd))))))
    · exact pick_or (.inr (pick_or (.inr (pick_or (.inr (ih ⟨z, hz, hd⟩))))))

theorem srch_sound (M goal : ℕ) : ∀ (j : ℕ) (ws : List ℕ) (s : ℕ) (L D : List ℕ),
    Der M ws D → D.length ≤ j + 2 → goal ∈ D → goal ∉ 0 :: ws →
    (∀ d ∈ D, d ∉ 0 :: ws → Ob M ws d → d ∈ L) →
    (∀ d ∈ D, d ∉ 0 :: ws → s.testBit d = true → d ∈ L) → srch M goal j ws s L = true := by
  intro j
  induction j with
  | zero =>
    intro ws s L D hD hlen hgD hg h1 _
    change chk M goal ws L = true
    obtain ⟨z, hz, hz0, hzo⟩ := Der_first M goal ws hg D hD hgD
    have hzL := h1 z hz hz0 hzo
    by_cases hgo : Ob M ws goal
    · exact chk_true _ _ _ _ ⟨goal, h1 goal hgD hg hgo, .inl rfl⟩
    · have hzg : z ≠ goal := fun e => hgo (e ▸ hzo)
      match D, hD, hlen, hgD, hz with
      | [], _, _, hgD, _ => simp at hgD
      | [a], _, _, hgD, hz =>
        exact (hzg ((List.mem_singleton.1 hz).trans (List.mem_singleton.1 hgD).symm)).elim
      | [a, b], hD, _, hgD, hz =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hgD hz
        rcases hgD with rfl | rfl
        · exact (hgo (hD.1.resolve_left hg)).elim
        · rcases hz with rfl | rfl
          · have hb := hD.2.1
            have hgz : goal ∉ 0 :: z :: ws := by
              intro hm
              simp only [List.mem_cons] at hm hg
              rcases hm with h | h | h
              · exact hg (.inl h)
              · exact hzg h.symm
              · exact hg (.inr h)
            rcases Ob_cons (hb.resolve_left hgz) with h | h | h | h
            · exact (hgo h).elim
            · exact chk_true _ _ _ _ ⟨z, hzL, .inr (.inl h)⟩
            · exact chk_true _ _ _ _ ⟨z, hzL, .inr (.inr h)⟩
            · exact (hgz h).elim
          · exact (hzg rfl).elim
      | _ :: _ :: _ :: _, _, hlen, _, _ => simp at hlen
  | succ j ih =>
    intro ws s L D hD hlen hgD hg h1 h2
    set f : ℕ → List ℕ → Bool := fun z post => st (Nat.xor z M) fun q => ext1 q s post fun L s =>
      grow z ws s L fun L s => srch M goal j (z :: ws) s L with hf
    change loop goal f L = true
    induction L with
    | nil =>
      obtain ⟨z, hz, hz0, hzo⟩ := Der_first M goal ws hg D hD hgD
      exact absurd (h1 z hz hz0 hzo) (by simp)
    | cons z post ihL =>
      change pick (Nat.beq z goal) true (pick (f z post) true (loop goal f post)) = true
      by_cases hzD : z ∈ D ∧ z ∉ 0 :: ws
      · obtain ⟨hzD, hz0⟩ := hzD
        by_cases hzg : z = goal
        · subst hzg; exact pick_or (.inl (beq_self _))
        · refine pick_or (.inr (pick_or (.inl ?_)))
          obtain ⟨L1, s1, e1, m1, c1, t1⟩ := ext1_spec (z ^^^ M) s post
          obtain ⟨L2, s2, e2, m2, c2, t2⟩ := grow_spec z ws s1 L1
          have hfz : f z post = srch M goal j (z :: ws) s2 L2 := by
            change ext1 (z ^^^ M) s post (fun L s => grow z ws s L fun L s => srch M goal j (z :: ws) s L) = _
            rw [e1, e2]
          rw [hfz]
          have hback : ∀ d ∈ D, d ∉ 0 :: z :: ws → d ∈ z :: post → d ∈ L2 := by
            intro d _ hd hm
            rcases List.mem_cons.1 hm with rfl | hm
            · exact (hd (by simp)).elim
            · exact m2 d (m1 d hm)
          have hd0 : ∀ d, d ∉ 0 :: z :: ws → d ∉ 0 :: ws := by
            intro d hd hm
            simp only [List.mem_cons] at hd hm
            exact hd (hm.elim .inl fun h => .inr (.inr h))
          have hs1 : ∀ d ∈ D, d ∉ 0 :: z :: ws → s1.testBit d = true → d ∈ L2 := by
            intro d hdD hd hb
            rcases t1 d hb with h | h
            · exact hback d hdD hd (h2 d hdD (hd0 d hd) h)
            · exact m2 d h
          have hmem : ∀ d ∈ D.filter (fun x => decide (x ≠ z)), d ∈ D := fun d hd =>
            (List.mem_filter.1 hd).1
          refine ih (z :: ws) s2 L2 (D.filter fun x => decide (x ≠ z)) ?_ ?_ ?_ ?_ ?_ ?_
          · exact Der_filter M z D ws (z :: ws) (fun x hx => by
              rcases List.mem_cons.1 hx with rfl | hx
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) List.mem_cons_self hD
          · have : (D.filter fun x => decide (x ≠ z)).length < D.length :=
              List.length_filter_lt_length_iff_exists.2 ⟨z, hzD, by simp⟩
            omega
          · exact List.mem_filter.2 ⟨hgD, by simpa using fun e => hzg e.symm⟩
          · intro hm
            simp only [List.mem_cons] at hm hg
            rcases hm with h | h | h
            · exact hg (.inl h)
            · exact hzg h.symm
            · exact hg (.inr h)
          · intro d hd hd1 hdo
            have hdD := hmem d hd
            rcases Ob_cons hdo with h | h | ⟨b, hb, h⟩ | h
            · exact hback d hdD hd1 (h1 d hdD (hd0 d hd1) h)
            · subst h
              rcases c1 with h | h
              · exact m2 _ h
              · exact hback _ hdD hd1 (h2 _ hdD (hd0 _ hd1) h)
            · rcases h with rfl | rfl
              · exact (c2 b hb).1.elim id (hs1 _ hdD hd1)
              · exact (c2 b hb).2.elim id (hs1 _ hdD hd1)
            · exact (hd1 h).elim
          · intro d hd hd1 hb
            have hdD := hmem d hd
            rcases t2 d hb with h | h
            · exact hs1 d hdD hd1 h
            · exact h
      · refine pick_or (.inr (pick_or (.inr (ihL ?_ ?_))))
        · intro d hd hd0 ho
          rcases List.mem_cons.1 (h1 d hd hd0 ho) with rfl | h
          · exact (hzD ⟨hd, hd0⟩).elim
          · exact h
        · intro d hd hd0 hb
          rcases List.mem_cons.1 (h2 d hd hd0 hb) with rfl | h
          · exact (hzD ⟨hd, hd0⟩).elim
          · exact h

def Cov (R : ℕ) (ws : List ℕ) (w : ℕ → List Bool) : Prop :=
  ∀ i, ∃ t ∈ 0 :: ws, ∀ r < R, (w r).getD i false = t.testBit r

theorem gate_cov (R M : ℕ) (hM : ∀ r < R, M.testBit r = true) (ws : List ℕ) (w : ℕ → List Bool)
    (hw : Cov R ws w) (g : Gate) (hg : Ok g) :
    ∃ z, (z ∈ 0 :: ws ∨ Ob M ws z) ∧ ∀ r < R,
      g.op.eval (g.inputs.map fun i => (w r).getD i false) = z.testBit r := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have notv : ∀ (a r : ℕ), r < R → (a ^^^ M).testBit r = !(a.testBit r) := by
    intro a r hr
    rw [Nat.testBit_xor, hM r hr]
    cases a.testBit r <;> rfl
  have z0 : (0 : ℕ) ∈ 0 :: ws := List.mem_cons_self
  have mNot : ∀ a ∈ 0 :: ws, a ^^^ M ∈ 0 :: ws ∨ Ob M ws (a ^^^ M) := by
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact .inr (.inl (by simp))
    · exact .inr (.inr (.inl ⟨a, ha, rfl⟩))
  have mAnd : ∀ a ∈ 0 :: ws, ∀ b ∈ 0 :: ws, a &&& b ∈ 0 :: ws ∨ Ob M ws (a &&& b) := by
    intro a ha b hb
    rcases List.mem_cons.1 ha with rfl | ha
    · simp
    · rcases List.mem_cons.1 hb with rfl | hb
      · simp
      · exact .inr (.inr (.inr ⟨a, ha, b, hb, .inl rfl⟩))
  have mOr : ∀ a ∈ 0 :: ws, ∀ b ∈ 0 :: ws, a ||| b ∈ 0 :: ws ∨ Ob M ws (a ||| b) := by
    intro a ha b hb
    rcases List.mem_cons.1 ha with rfl | ha
    · exact .inl (by simpa using hb)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact .inl (by simpa using Or.inr ha)
      · exact .inr (.inr (.inr ⟨a, ha, b, hb, .inr rfl⟩))
  match ins, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · exact ⟨0 ^^^ M, mNot 0 z0, fun r hr => by rw [notv 0 r hr]; simp [GateOp.eval]⟩
    · exact ⟨0, .inl z0, fun r hr => by simp [GateOp.eval]⟩
    · exact ⟨0 ^^^ M, mNot 0 z0, fun r hr => by rw [notv 0 r hr]; simp [GateOp.eval]⟩
  | [i], _ =>
    obtain ⟨a, ha, hav⟩ := hw i
    rcases hop with rfl | rfl | rfl
    · exact ⟨a, .inl ha, fun r hr => by
        simp only [List.map_cons, List.map_nil, hav r hr]; simp [GateOp.eval]⟩
    · exact ⟨a, .inl ha, fun r hr => by
        simp only [List.map_cons, List.map_nil, hav r hr]; simp [GateOp.eval]⟩
    · exact ⟨a ^^^ M, mNot a ha, fun r hr => by
        rw [notv a r hr]; simp only [List.map_cons, List.map_nil, hav r hr]; simp [GateOp.eval]⟩
  | [i, j], _ =>
    obtain ⟨a, ha, hav⟩ := hw i
    obtain ⟨b, hb, hbv⟩ := hw j
    rcases hop with rfl | rfl | rfl
    · exact ⟨a &&& b, mAnd a ha b hb, fun r hr => by
        rw [Nat.testBit_and]; simp only [List.map_cons, List.map_nil, hav r hr, hbv r hr]; simp [GateOp.eval]⟩
    · exact ⟨a ||| b, mOr a ha b hb, fun r hr => by
        rw [Nat.testBit_or]; simp only [List.map_cons, List.map_nil, hav r hr, hbv r hr]; simp [GateOp.eval]⟩
    · exact ⟨a ^^^ M, mNot a ha, fun r hr => by
        rw [notv a r hr]; simp only [List.map_cons, List.map_nil, hav r hr]; simp [GateOp.eval]⟩
  | _ :: _ :: _ :: _, hlen => simp at hlen

def raw (M : ℕ) (ws : List ℕ) : List ℕ :=
  M :: (ws.map fun a => a ^^^ M) ++ ws.flatMap fun a => ws.flatMap fun b => [a &&& b, a ||| b]

theorem raw_mem {M : ℕ} {ws : List ℕ} {d : ℕ} (h : Ob M ws d) : d ∈ raw M ws := by
  unfold raw
  rcases h with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, h⟩
  · simp
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨a, ha, rfl⟩))
  · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨b, hb, ?_⟩⟩)
    rcases h with rfl | rfl <;> simp

def maskOf (l : List ℕ) : ℕ := l.foldr (fun c m => m ||| 2 ^ c) 0

theorem maskOf_bit (l : List ℕ) (d : ℕ) (h : (maskOf l).testBit d = true) : d ∈ l := by
  induction l with
  | nil => simp [maskOf] at h
  | cons c l ih =>
    change (maskOf l ||| 2 ^ c).testBit d = true at h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (ih h)
    · have : c = d := of_decide_eq_true h
      exact this ▸ List.mem_cons_self

theorem excluded_of_search (W L : List ℕ) (seen depth : ℕ)
    (hL : ∀ d ∈ raw 511 W, d ∈ 0 :: W ∨ d ∈ L)
    (hseen : seen = maskOf (0 :: W ++ L)) (hnt : 234 ∉ 0 :: W)
    (fail : srch 511 234 depth W seen L = false) :
    ∀ D, Der 511 W D → D.length ≤ depth + 2 → 234 ∈ D → False := by
  intro D hd hlen ht
  have hp := srch_sound 511 234 depth W seen L D hd hlen ht hnt
    (fun d _ hb ho => (hL d (raw_mem ho)).resolve_left hb)
    (fun d _ hb hbit => by
      rw [hseen] at hbit
      rcases List.mem_append.1 (maskOf_bit _ _ hbit) with h | h
      · exact (hb h).elim
      · exact h)
  rw [fail] at hp
  exact Bool.noConfusion hp

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate]

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

def wAll : List ℕ := [511, 7, 56, 448, 73, 146, 292]
def firstAll : List ℕ := [504, 455, 63, 438, 365, 219, 1, 79, 2, 151, 4, 295, 8, 121, 16, 186, 32, 316, 64, 457, 128, 466, 256, 484]
def seenAll : ℕ := 6756278264645804627077973060856148259526718073466519407968896533989437490412491062901373979313941092812702659559342377725348607425508021385093378222391703
theorem first_okAll : ∀ d ∈ raw 511 wAll, d ∈ 0 :: wAll ∨ d ∈ firstAll := by decide +kernel
theorem seen_okAll : seenAll = maskOf (0 :: wAll ++ firstAll) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem no_All : srch 511 234 3 wAll seenAll firstAll = false := by decide +kernel

theorem excludeAll (D : List ℕ) (hd : Der 511 wAll D) (hsize : D.length ≤ 5)
    (ht : 234 ∈ 0 :: wAll ∨ 234 ∈ D) : False :=
  excluded_of_search _ _ _ _ first_okAll seen_okAll (by decide) no_All
    D hd (by omega) (ht.resolve_left (by decide))

def wA0B0 : List ℕ := [511, 7, 56, 73, 292]
def firstA0B0 : List ℕ := [504, 455, 438, 219, 63, 1, 79, 4, 295, 8, 121, 32, 316, 365]
def seenA0B0 : ℕ := 6756278214697636912743290047531541569092648741881969400950484071343166781035181260522388740435272687369300489736833075173920550237837419124373889134625171
theorem first_okA0B0 : ∀ d ∈ raw 511 wA0B0, d ∈ 0 :: wA0B0 ∨ d ∈ firstA0B0 := by decide +kernel
theorem seen_okA0B0 : seenA0B0 = maskOf (0 :: wA0B0 ++ firstA0B0) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem no_A0B0 : srch 511 234 4 wA0B0 seenA0B0 firstA0B0 = false := by decide +kernel

theorem excludeA0B0 (D : List ℕ) (hd : Der 511 wA0B0 D) (hsize : D.length ≤ 6)
    (ht : 234 ∈ 0 :: wA0B0 ∨ 234 ∈ D) : False :=
  excluded_of_search _ _ _ _ first_okA0B0 seen_okA0B0 (by decide) no_A0B0
    D hd (by omega) (ht.resolve_left (by decide))

def wA0B1 : List ℕ := [511, 7, 56, 146, 292]
def firstA0B1 : List ℕ := [504, 455, 365, 219, 63, 2, 151, 4, 295, 16, 186, 32, 316, 438]
def seenA0B1 : ℕ := 6756278214697636912743290047531541569092648741881969400950484071343166781035181260522388740435272785449015108097418373655716550969894329262874253236174997
theorem first_okA0B1 : ∀ d ∈ raw 511 wA0B1, d ∈ 0 :: wA0B1 ∨ d ∈ firstA0B1 := by decide +kernel
theorem seen_okA0B1 : seenA0B1 = maskOf (0 :: wA0B1 ++ firstA0B1) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem no_A0B1 : srch 511 234 4 wA0B1 seenA0B1 firstA0B1 = false := by decide +kernel

theorem excludeA0B1 (D : List ℕ) (hd : Der 511 wA0B1 D) (hsize : D.length ≤ 6)
    (ht : 234 ∈ 0 :: wA0B1 ∨ 234 ∈ D) : False :=
  excluded_of_search _ _ _ _ first_okA0B1 seen_okA0B1 (by decide) no_A0B1
    D hd (by omega) (ht.resolve_left (by decide))

def wA1B0 : List ℕ := [511, 7, 448, 73, 292]
def firstA1B0 : List ℕ := [504, 63, 438, 219, 455, 1, 79, 4, 295, 64, 457, 256, 484, 365]
def seenA1B0 : ℕ := 6756278264645614090667431313283432097586423080405865807007907018494098002565567364539195183721565904673542441564504683013320860840900750012940922329759891
theorem first_okA1B0 : ∀ d ∈ raw 511 wA1B0, d ∈ 0 :: wA1B0 ∨ d ∈ firstA1B0 := by decide +kernel
theorem seen_okA1B0 : seenA1B0 = maskOf (0 :: wA1B0 ++ firstA1B0) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem no_A1B0 : srch 511 234 4 wA1B0 seenA1B0 firstA1B0 = false := by decide +kernel

theorem excludeA1B0 (D : List ℕ) (hd : Der 511 wA1B0 D) (hsize : D.length ≤ 6)
    (ht : 234 ∈ 0 :: wA1B0 ∨ 234 ∈ D) : False :=
  excluded_of_search _ _ _ _ first_okA1B0 seen_okA1B0 (by decide) no_A1B0
    D hd (by omega) (ht.resolve_left (by decide))

def wA1B1 : List ℕ := [511, 7, 448, 146, 292]
def firstA1B1 : List ℕ := [504, 63, 365, 219, 455, 2, 151, 4, 295, 128, 466, 256, 484, 438]
def seenA1B1 : ℕ := 6756278264645804254936546221505420298272928434808197818904386362892845569409359393557422868247041582690522787897388182921782927094130205812508243009732757
theorem first_okA1B1 : ∀ d ∈ raw 511 wA1B1, d ∈ 0 :: wA1B1 ∨ d ∈ firstA1B1 := by decide +kernel
theorem seen_okA1B1 : seenA1B1 = maskOf (0 :: wA1B1 ++ firstA1B1) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem no_A1B1 : srch 511 234 4 wA1B1 seenA1B1 firstA1B1 = false := by decide +kernel

theorem excludeA1B1 (D : List ℕ) (hd : Der 511 wA1B1 D) (hsize : D.length ≤ 6)
    (ht : 234 ∈ 0 :: wA1B1 ∨ 234 ∈ D) : False :=
  excluded_of_search _ _ _ _ first_okA1B1 seen_okA1B1 (by decide) no_A1B1
    D hd (by omega) (ht.resolve_left (by decide))

def gateValue (g : Gate) (w : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

theorem fullBit {r : ℕ} (hr : r < 9) : (511 : ℕ).testBit r = true :=
  (by decide +kernel : ∀ j : Fin 9, (511 : ℕ).testBit j.val = true) ⟨r, hr⟩

def hit (U : ℕ → Bool) (g : Gate) : Bool := g.inputs.any U

theorem hit_of_mem {U : ℕ → Bool} {g : Gate} {i : ℕ}
    (h : i ∈ g.inputs) (hU : U i = true) : hit U g = true :=
  List.any_eq_true.mpr ⟨i, h, hU⟩

theorem gate_free (ws : List ℕ) (w : ℕ → List Bool) (g : Gate) (hg : NOk g)
    (hw : Cov 9 ws w) (hf : 511 ∈ ws)
    (i : ℕ) (hi : i ∈ g.inputs) (hz : ∀ r < 9, (w r).getD i false = false) :
    ∃ z ∈ 0 :: ws, ∀ r < 9, gateValue g (w r) = z.testBit r := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨⟨hop, hlen⟩, hnot⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, is⟩⟩⟩
  · simp at hi
  · simp at hi
    subst i
    rcases hop with e | e | e
    · exact ⟨0, by simp, fun r hr => by simp [-List.getD_eq_getElem?_getD, gateValue, e, GateOp.eval, hz r hr]⟩
    · exact ⟨0, by simp, fun r hr => by simp [-List.getD_eq_getElem?_getD, gateValue, e, GateOp.eval, hz r hr]⟩
    · exact ⟨511, by simp [hf], fun r hr => by simp [-List.getD_eq_getElem?_getD, gateValue, e, GateOp.eval, hz r hr, fullBit hr]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hop with e | e | e
    · refine ⟨0, by simp, fun r hr => ?_⟩
      rcases hi with rfl | rfl <;> simp [-List.getD_eq_getElem?_getD, gateValue, e, GateOp.eval, hz r hr]
    · rcases hi with rfl | rfl
      · obtain ⟨z, hm, hval⟩ := hw b
        exact ⟨z, hm, fun r hr => by simp [-List.getD_eq_getElem?_getD, gateValue, e, GateOp.eval, hz r hr, hval r hr]⟩
      · obtain ⟨z, hm, hval⟩ := hw a
        exact ⟨z, hm, fun r hr => by simp [-List.getD_eq_getElem?_getD, gateValue, e, GateOp.eval, hz r hr, hval r hr]⟩
    · have := hnot e
      simp at this
  · simp at hlen

theorem counted (U : ℕ → Bool) (hU : ∀ i, U i = true → i < 10) (o : ℕ)
    (gs : List Gate) (ws : List ℕ) (w : ℕ → List Bool) (m : ℕ) (hm : 10 ≤ m)
    (hg : ∀ g ∈ gs, NOk g) (hlen : ∀ r < 9, (w r).length = m) (hcov : Cov 9 ws w)
    (hf : 511 ∈ ws) (hz : ∀ i, U i = true → ∀ r < 9, (w r).getD i false = false) :
    ∃ D, Der 511 ws D ∧ D.length ≤ (gs.filter fun g => !hit U g).length ∧
      ∃ t, (t ∈ 0 :: ws ∨ t ∈ D) ∧
        ∀ r < 9, (wiresFrom gs (w r)).getD o false = t.testBit r := by
  induction gs generalizing ws w m with
  | nil =>
    obtain ⟨t, ht, htv⟩ := hcov o
    exact ⟨[], trivial, by simp, t, .inl ht, htv⟩
  | cons g gs ih =>
    let w' := fun r => w r ++ [gateValue g (w r)]
    have hlen' : ∀ r < 9, (w' r).length = m + 1 := fun r hr => by simp [w', hlen r hr]
    have hz' : ∀ i, U i = true → ∀ r < 9, (w' r).getD i false = false := by
      intro i hi r hr
      change (w r ++ [_]).getD i false = false
      rw [getD_snoc_ne _ _ _ _ (by have := hU i hi; rw [hlen r hr]; omega)]
      exact hz i hi r hr
    have hrest : ∀ t ∈ gs, NOk t := fun t ht => hg t (List.mem_cons_of_mem _ ht)
    have cover (z : ℕ) (hval : ∀ r < 9, gateValue g (w r) = z.testBit r)
        (W : List ℕ) (hin : ∀ t ∈ 0 :: ws, t ∈ 0 :: W) (hzin : z ∈ 0 :: W) : Cov 9 W w' := by
      intro i
      by_cases h : i = m
      · refine ⟨z, hzin, fun r hr => ?_⟩
        change (w r ++ [_]).getD i false = z.testBit r
        rw [getD_snoc_len _ _ _ _ (by rw [hlen r hr, h])]
        exact hval r hr
      · obtain ⟨t, ht, htval⟩ := hcov i
        refine ⟨t, hin t ht, fun r hr => ?_⟩
        change (w r ++ [_]).getD i false = t.testBit r
        rw [getD_snoc_ne _ _ _ _ (by rwa [hlen r hr])]
        exact htval r hr
    by_cases hh : hit U g = true
    · obtain ⟨i, hi, hiU⟩ := List.any_eq_true.mp hh
      obtain ⟨z, hzm, hzv⟩ := gate_free ws w g (hg g List.mem_cons_self) hcov hf i hi (hz i hiU)
      obtain ⟨D, hd, hb, t, ht, hv⟩ := ih ws w' (m+1) (by omega) hrest hlen'
        (cover z hzv ws (fun _ h => h) hzm) hf hz'
      exact ⟨D, hd, by simpa [hh] using hb, t, ht, hv⟩
    · obtain ⟨z, hzd, hzv⟩ := gate_cov 9 511 (fun _ => fullBit) ws w hcov g (hg g List.mem_cons_self).1
      have hmemb : ∀ t ∈ 0 :: ws, t ∈ 0 :: z :: ws := by simp; aesop
      obtain ⟨D, hd, hb, t, ht, hv⟩ := ih (z :: ws) w' (m+1) (by omega) hrest hlen'
        (cover z hzv _ hmemb (by simp)) (by simp [hf]) hz'
      refine ⟨z :: D, ⟨hzd, hd⟩, by simpa [hh] using hb, t, ?_, hv⟩
      simp only [List.mem_cons] at ht ⊢
      tauto

open PEqualNP.Represents

abbrev Selection := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

def graph (u v : Fin 5) : Bool := (16240236 : ℕ).testBit (5 * u.val + v.val)

def row (x : Selection) (j : Fin 3) : Fin 5 :=
  (![0, ⟨1 + x.1.1.val, by omega⟩, ⟨3 + x.1.2.val, by omega⟩] : Fin 3 → Fin 5) j

def col (x : Selection) (k : Fin 3) : Fin 5 :=
  (![⟨x.2.1.val, by omega⟩, ⟨2 + x.2.2.val, by omega⟩, 4] : Fin 3 → Fin 5) k

def rowIndex (r : ℕ) : Fin 3 := Fin.ofNat 3 (r / 3)
def colIndex (r : ℕ) : Fin 3 := Fin.ofNat 3 (r % 3)

def box (x : Selection) (r : ℕ) : List Bool :=
  oneEach (row x (rowIndex r)) (col x (colIndex r))

def omitted (x : Selection) (i : ℕ) : Bool :=
  decide ((1 ≤ i ∧ i < 3 ∧ i ≠ 1 + x.1.1.val) ∨
    (3 ≤ i ∧ i < 5 ∧ i ≠ 3 + x.1.2.val) ∨
    (5 ≤ i ∧ i < 7 ∧ i ≠ 5 + x.2.1.val) ∨
    (7 ≤ i ∧ i < 9 ∧ i ≠ 7 + x.2.2.val))

theorem box_len (x : Selection) (r : ℕ) : (box x r).length = 10 := by simp [box, oneEach]

theorem box_label : ∀ x : Selection, ∀ r : Fin 9,
    graph (row x (rowIndex r.val)) (col x (colIndex r.val)) = (234 : ℕ).testBit r.val := by
  decide +kernel

theorem omitted_lt (x : Selection) {i : ℕ} (hi : omitted x i = true) : i < 10 := by
  unfold omitted at hi
  simp only [decide_eq_true_eq] at hi
  omega

theorem omitted_false : ∀ x : Selection, ∀ i : Fin 10, omitted x i.val = true →
    ∀ r : Fin 9, (box x r.val).getD i.val false = false := by decide +kernel

def primary (w : ℕ → List Bool) (i : ℕ) : ℕ :=
  (List.range 9).foldr (fun r n => if (w r).getD i false then 2 ^ r + n else n) 0

def start (right second : Bool) : ℕ :=
  bif right then (bif second then 7 else 5) else (bif second then 3 else 1)

def discard (a b : Bool) (i : ℕ) : Bool :=
  decide ((start false (!a) ≤ i ∧ i < start false (!a) + 2) ∨
    (start true (!b) ≤ i ∧ i < start true (!b) + 2))

def firstBox : Selection := ((0, 0), (0, 0))

def clear (U : ℕ → Bool) (w : List Bool) : List Bool :=
  List.ofFn fun i : Fin 10 => !U i.val && w.getD i.val false

theorem clear_len (U : ℕ → Bool) (w : List Bool) : (clear U w).length = 10 := by simp [clear]

theorem covBox_input : ∀ x : Selection, ∀ i : Fin 10, primary (box x) i.val ∈ 0 :: wAll ∧
    ∀ r : Fin 9, (box x r.val).getD i.val false = (primary (box x) i.val).testBit r.val := by
  decide +kernel

theorem covA0B0_input : ∀ x : Selection, ∀ i : Fin 10,
    let w := fun r => clear (discard false false) (box x r)
    primary w i.val ∈ 0 :: wA0B0 ∧
      ∀ r : Fin 9, (w r.val).getD i.val false = (primary w i.val).testBit r.val := by
  decide +kernel

theorem covA0B1_input : ∀ x : Selection, ∀ i : Fin 10,
    let w := fun r => clear (discard false true) (box x r)
    primary w i.val ∈ 0 :: wA0B1 ∧
      ∀ r : Fin 9, (w r.val).getD i.val false = (primary w i.val).testBit r.val := by
  decide +kernel

theorem covA1B0_input : ∀ x : Selection, ∀ i : Fin 10,
    let w := fun r => clear (discard true false) (box x r)
    primary w i.val ∈ 0 :: wA1B0 ∧
      ∀ r : Fin 9, (w r.val).getD i.val false = (primary w i.val).testBit r.val := by
  decide +kernel

theorem covA1B1_input : ∀ x : Selection, ∀ i : Fin 10,
    let w := fun r => clear (discard true true) (box x r)
    primary w i.val ∈ 0 :: wA1B1 ∧
      ∀ r : Fin 9, (w r.val).getD i.val false = (primary w i.val).testBit r.val := by
  decide +kernel

theorem cov_of_finite (W : List ℕ) (w : ℕ → List Bool) (hlen : ∀ r, (w r).length = 10)
    (hpin : ∀ i : Fin 10, primary w i.val ∈ 0 :: W ∧
      ∀ r : Fin 9, (w r.val).getD i.val false = (primary w i.val).testBit r.val) : Cov 9 W w := by
  intro i
  by_cases hi : i < 10
  · obtain ⟨hm, hv⟩ := hpin ⟨i, hi⟩
    exact ⟨primary w i, hm, fun r hr => hv ⟨r, hr⟩⟩
  · refine ⟨0, by simp, fun r hr => ?_⟩
    rw [List.getD_eq_default _ _ (by rw [hlen r]; omega)]
    simp

theorem deriv_bound (ws : List ℕ) (D : List ℕ) (hd : Der 511 ws D) (hws : ∀ x ∈ ws, x < 512) :
    ∀ x ∈ D, x < 512 := by
  induction D generalizing ws with
  | nil => simp
  | cons d D ih =>
    have hdlt : d < 512 := by
      rcases hd.1 with h | h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, h | h⟩
      · rcases List.mem_cons.1 h with rfl | h
        · norm_num
        · exact hws d h
      · omega
      · rw [h]
        exact Nat.xor_lt_two_pow (n := 9) (hws a ha) (by norm_num)
      · rw [h]
        exact Nat.and_lt_two_pow (n := 9) a (hws b hb)
      · rw [h]
        exact Nat.or_lt_two_pow (n := 9) (hws a ha) (hws b hb)
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hdlt
    · exact ih (d :: ws) hd.2 (fun y hy => (List.mem_cons.1 hy).elim (fun h => h ▸ hdlt) (hws y)) x hx

theorem bound_from_box (gs : List Gate) (o : ℕ) (x : Selection)
    (w : ℕ → List Bool) (W : List ℕ) (cap : ℕ)
    (hok : ∀ g ∈ gs, NOk g) (hlen : ∀ r, (w r).length = 10) (hcov : Cov 9 W w)
    (hfull : 511 ∈ W) (hinit : ∀ z ∈ W, z < 512)
    (hz : ∀ i, omitted x i = true → ∀ r < 9, (w r).getD i false = false)
    (hbudget : (gs.filter fun g => !hit (omitted x) g).length ≤ cap)
    (heval : ∀ r < 9, (wiresFrom gs (w r)).getD o false = (234 : ℕ).testBit r)
    (exclude : ∀ D, Der 511 W D → D.length ≤ cap → (234 ∈ 0 :: W ∨ 234 ∈ D) → False) : False := by
  obtain ⟨D, hd, hD, t, ht, htv⟩ :=
    counted (omitted x) (fun _ => omitted_lt x) o gs W w 10 le_rfl hok (fun r _ => hlen r) hcov hfull hz
  have tlt : t < 512 := by
    rcases ht with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · norm_num
      · exact hinit _ h
    · exact deriv_bound W D hd hinit t h
  have hteq : t = 234 := by
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < 9
    · exact (htv r hr).symm.trans (heval r hr)
    · have big : 2 ^ 9 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le tlt big),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) big)]
  subst t
  exact exclude D hd (by omega) ht

theorem positions (gs : List Gate) (U : ℕ → Bool) (I : Finset (Fin gs.length))
    (hI : ∀ j ∈ I, hit U (gs.get j) = true) :
    (gs.filter fun g => !hit U g).length + I.card ≤ gs.length := by
  have hmap : (List.finRange gs.length).map gs.get = gs := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_getElem
  let hits := (List.finRange gs.length).filter fun j => hit U (gs.get j)
  have sub : I ⊆ hits.toFinset := by
    intro j hj
    exact List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_finRange j, hI j hj⟩)
  have hc := (Finset.card_le_card sub).trans (List.toFinset_card_le hits)
  have hlen : (gs.filter (hit U)).length = hits.length := by
    calc
      (gs.filter (hit U)).length = (((List.finRange gs.length).map gs.get).filter (hit U)).length :=
        congrArg (fun zs => (zs.filter (hit U)).length) hmap.symm
      _ = hits.length := by
        rw [List.filter_map, List.length_map]
        rfl
  have balance := List.length_eq_countP_add_countP (hit U) (l := gs)
  have predicates : (fun a => decide (¬hit U a = true)) = (fun a => !hit U a) := by
    funext a
    cases hit U a <;> rfl
  rw [predicates, List.countP_eq_length_filter, List.countP_eq_length_filter, hlen] at balance
  omega

theorem agreeOutside (U : ℕ → Bool) (gs : List Gate)
    (hgs : ∀ g ∈ gs, ∀ i ∈ g.inputs, U i = false)
    (x y : List Bool) (hlen : y.length = x.length)
    (heq : ∀ i, U i = false → x.getD i false = y.getD i false) :
    ∀ o, U o = false → (wiresFrom gs x).getD o false = (wiresFrom gs y).getD o false := by
  induction gs generalizing x y with
  | nil => exact heq
  | cons g gs ih =>
    have hg : gateValue g x = gateValue g y := by
      unfold gateValue
      congr 1
      apply List.map_congr_left
      intro i hi
      exact heq i (hgs g List.mem_cons_self i hi)
    change ∀ o, U o = false →
      (wiresFrom gs (x ++ [gateValue g x])).getD o false =
        (wiresFrom gs (y ++ [gateValue g y])).getD o false
    apply ih (fun g hg => hgs g (List.mem_cons_of_mem _ hg)) _ _ (by simp [hlen])
    intro i hi
    by_cases h : i = x.length
    · rw [getD_snoc_len _ _ _ _ h.symm, getD_snoc_len _ _ _ _ (hlen.trans h.symm), hg]
    · rw [getD_snoc_ne _ _ _ _ h, getD_snoc_ne _ _ _ _ (by rwa [hlen])]
      exact heq i hi

theorem clear_agrees (U : ℕ → Bool) (x : List Bool) (hx : x.length = 10) :
    ∀ i, U i = false → (clear U x).getD i false = x.getD i false := by
  intro i hi
  by_cases h : i < 10
  · unfold clear
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left h, Option.getD_some]
    simp [hi]
  · rw [List.getD_eq_default _ _ (by rw [clear_len]; omega), List.getD_eq_default _ _ (by omega)]

theorem discard_lt (a b : Bool) {i : ℕ} (hi : discard a b i = true) : i < 10 := by
  cases a <;> cases b <;> simp [discard, start] at hi <;> omega

def fiveWires (a b : Bool) (extra : ℕ) : Fin 5 → ℕ :=
  ![start false a, start false a + 1, start true b, start true b + 1, extra]

theorem fiveDistinct : ∀ a b : Bool, ∀ i : Fin 10, discard a b i.val = true →
    ∀ j k : Fin 5, fiveWires a b i.val j = fiveWires a b i.val k → j = k := by decide +kernel

theorem oppositeDistinct : ∀ a b : Bool, start false a ≠ start true b ∧
    start false a ≠ start true b + 1 := by decide +kernel

theorem omit_pair : ∀ a b : Bool, ∀ d e : Fin 2, ∃ x : Selection,
    omitted x (start false a + d.val) = true ∧ omitted x (start true b + e.val) = true := by decide +kernel

theorem omit_all_three : ∀ a b : Bool, ∀ i : Fin 10, discard a b i.val = true →
    ∀ d e : Fin 2, ∃ x : Selection,
      omitted x (start false a + d.val) = true ∧ omitted x (start true b + e.val) = true ∧
        omitted x i.val = true := by decide +kernel

def sample (right second : Bool) (d : Fin 2) : Fin 5 × Fin 5 :=
  bif right then (0, ⟨start true second + d.val - 5, by cases second <;> simp [start] <;> omega⟩)
  else (⟨start false second + d.val, by cases second <;> simp [start] <;> omega⟩, 2)

def changed (right : Bool) (i j k : ℕ) : Bool :=
  decide (k = start right false + i ∨ k = start right true + j)

theorem changed_example : ∀ right : Bool, ∀ i j : Fin 2,
    let x := sample right false i
    let y := sample right true j
    graph x.1 x.2 = false ∧ graph y.1 y.2 = true ∧
    ∀ k : Fin 10, changed right i.val j.val k.val = false →
      (oneEach x.1 x.2).getD k.val false = (oneEach y.1 y.2).getD k.val false := by
  decide +kernel

theorem not_input : ∀ o : Fin 10, ∃ r : Fin 9,
    (box firstBox r.val).getD o.val false ≠ (234 : ℕ).testBit r.val := by decide +kernel

def Uses (gs : List Gate) (i : ℕ) : Prop := ∃ j : Fin gs.length, i ∈ (gs.get j).inputs

theorem three_wires (g : Gate) (hsize : g.inputs.length ≤ 2) {i j k : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : i ∈ g.inputs) (hj : j ∈ g.inputs) (hk : k ∈ g.inputs) : False := by
  have sub : ({i, j, k} : Finset ℕ) ⊆ g.inputs.toFinset := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr hi
    · exact List.mem_toFinset.mpr hj
    · exact List.mem_toFinset.mpr hk
  have cardinal : ({i, j, k} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
  have hc := (Finset.card_le_card sub).trans (List.toFinset_card_le g.inputs)
  omega

theorem incompatible_positions {n : ℕ} (p : Fin 5 → Fin n)
    (not3 : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → p i = p j → p i = p k → False)
    (h02 : p 0 = p 2 ∨ p 0 = p 4 ∨ p 2 = p 4)
    (h03 : p 0 = p 3 ∨ p 0 = p 4 ∨ p 3 = p 4)
    (h12 : p 1 = p 2 ∨ p 1 = p 4 ∨ p 2 = p 4)
    (h13 : p 1 = p 3 ∨ p 1 = p 4 ∨ p 3 = p 4) : False := by
  have e401 := not3 4 0 1 (by decide) (by decide) (by decide)
  have e402 := not3 4 0 2 (by decide) (by decide) (by decide)
  have e403 := not3 4 0 3 (by decide) (by decide) (by decide)
  have e412 := not3 4 1 2 (by decide) (by decide) (by decide)
  have e413 := not3 4 1 3 (by decide) (by decide) (by decide)
  have e423 := not3 4 2 3 (by decide) (by decide) (by decide)
  have e023 := not3 0 2 3 (by decide) (by decide) (by decide)
  have e123 := not3 1 2 3 (by decide) (by decide) (by decide)
  have e201 := not3 2 0 1 (by decide) (by decide) (by decide)
  have e301 := not3 3 0 1 (by decide) (by decide) (by decide)
  grind

theorem lower : ¬ ∃ C : Circuit, FanInTwo C ∧ C.size ≤ 8 ∧ Represents graph C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  let gs := C.gates.map normGate
  let o := C.output
  have hs : gs.length ≤ 8 := by simpa [gs, Circuit.size] using hsize
  have hg : ∀ g ∈ gs, NOk g := by
    intro g hh
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hh
    exact normGate_nok g0 (hfan g0 hg0)
  have arity (p : Fin gs.length) : (gs.get p).inputs.length ≤ 2 :=
    (hg (gs.get p) (List.get_mem gs p)).1.2
  have rep (u v : Fin 5) : (wiresFrom gs (oneEach u v)).getD o false = graph u v := by
    rw [show gs = C.gates.map normGate from rfl, wiresFrom_norm]
    exact hrep u v
  have onBox (x : Selection) (r : ℕ) (hr : r < 9) :
      (wiresFrom gs (box x r)).getD o false = (234 : ℕ).testBit r :=
    (rep _ _).trans (box_label x ⟨r, hr⟩)
  have ho : 10 ≤ o := by
    by_contra! h
    obtain ⟨r, hr⟩ := not_input ⟨o, h⟩
    apply hr
    rw [← onBox firstBox r.val r.isLt, getD_wiresFrom _ _ _ (by rw [box_len]; exact h)]
  have cannot_hit_three (x : Selection) (j k l : Fin gs.length) (hjk : j ≠ k)
      (hjl : j ≠ l) (hkl : k ≠ l)
      (hj : hit (omitted x) (gs.get j) = true) (hk : hit (omitted x) (gs.get k) = true)
      (hl : hit (omitted x) (gs.get l) = true) : False := by
    have hpos := positions gs (omitted x) {j, k, l} (by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact hj
      · exact hk
      · exact hl)
    have hcard : ({j, k, l} : Finset (Fin gs.length)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hjk, hjl]), Finset.card_pair hkl]
    rw [hcard] at hpos
    apply bound_from_box gs o x (box x) wAll 5 hg (box_len x)
      (cov_of_finite wAll (box x) (box_len x) (covBox_input x)) (by decide) (by decide)
      (fun i hi r hr => omitted_false x ⟨i, omitted_lt x hi⟩ hi ⟨r, hr⟩)
      (by omega) (onBox x) excludeAll
  have across (right : Bool) (i j : Fin 2) :
      Uses gs (start right false + i.val) ∨ Uses gs (start right true + j.val) := by
    by_contra! h
    let U := changed right i.val j.val
    have hU : ∀ k, U k = true → k < 10 := by
      intro k hk
      simp only [U, changed, decide_eq_true_eq] at hk
      rcases hk with rfl | rfl <;> cases right <;> simp [start] <;> omega
    have no_input : ∀ g ∈ gs, ∀ k ∈ g.inputs, U k = false := by
      intro g hgk k hkin
      apply Bool.eq_false_iff.2
      intro hk
      obtain ⟨p, hp, he⟩ := List.getElem_of_mem hgk
      let gate : Fin gs.length := ⟨p, hp⟩
      have eq : gs.get gate = g := he
      have mem : k ∈ (gs.get gate).inputs := by rwa [eq]
      simp only [U, changed, decide_eq_true_eq] at hk
      rcases hk with rfl | rfl
      · exact h.1 ⟨gate, mem⟩
      · exact h.2 ⟨gate, mem⟩
    let a := sample right false i
    let b := sample right true j
    let x := oneEach a.1 a.2
    let y := oneEach b.1 b.2
    have hx : x.length = 10 := by simp [x, oneEach]
    have hy : y.length = 10 := by simp [y, oneEach]
    have ex := changed_example right i j
    have eqpin : ∀ k, U k = false → x.getD k false = y.getD k false := by
      intro k hk
      by_cases h : k < 10
      · exact ex.2.2 ⟨k, h⟩ hk
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    have huo : U o = false := Bool.eq_false_iff.2 (fun h => by have := hU o h; omega)
    have he := agreeOutside U gs no_input x y (by omega) eqpin o huo
    rw [(rep a.1 a.2).trans ex.1, (rep b.1 b.2).trans ex.2.1] at he
    contradiction
  have hasPair (right : Bool) : ∃ b : Bool, Uses gs (start right b) ∧ Uses gs (start right b + 1) := by
    have h0 : Uses gs (start right false) ∨ Uses gs (start right true) := by simpa using across right 0 0
    have h1 : Uses gs (start right false) ∨ Uses gs (start right true + 1) := by simpa using across right 0 1
    have h2 : Uses gs (start right false + 1) ∨ Uses gs (start right true) := by simpa using across right 1 0
    have h3 : Uses gs (start right false + 1) ∨ Uses gs (start right true + 1) := across right 1 1
    by_cases ha : Uses gs (start right false)
    · by_cases hb : Uses gs (start right false + 1)
      · exact ⟨false, ha, hb⟩
      · exact ⟨true, h2.resolve_left hb, h3.resolve_left hb⟩
    · exact ⟨true, h0.resolve_left ha, h1.resolve_left ha⟩
  obtain ⟨a, ⟨j0, hj0⟩, ⟨j1, hj1⟩⟩ := hasPair false
  obtain ⟨b, ⟨k0, hk0⟩, ⟨k1, hk1⟩⟩ := hasPair true
  have no_other : ∀ g ∈ gs, ∀ i ∈ g.inputs, discard a b i = false := by
    intro g hgm i hi
    apply Bool.eq_false_iff.2
    intro hu
    obtain ⟨pos, hplt, hp⟩ := List.getElem_of_mem hgm
    let p : Fin gs.length := ⟨pos, hplt⟩
    have eq : gs.get p = g := hp
    have hip : i ∈ (gs.get p).inputs := by rwa [eq]
    let P : Fin 5 → Fin gs.length := ![j0, j1, k0, k1, p]
    have reads : ∀ d : Fin 5, fiveWires a b i d ∈ (gs.get (P d)).inputs := by
      intro d
      fin_cases d
      exacts [hj0, hj1, hk0, hk1, hip]
    have distinct {d e : Fin 5} (h : d ≠ e) : fiveWires a b i d ≠ fiveWires a b i e :=
      fun eq => h (fiveDistinct a b ⟨i, discard_lt a b hu⟩ hu d e eq)
    have not3 (d e f : Fin 5) (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f)
        (hde : P d = P e) (hdf : P d = P f) : False :=
      three_wires (gs.get (P d)) (arity _) (distinct de) (distinct df) (distinct ef)
        (reads d) (hde.symm ▸ reads e) (hdf.symm ▸ reads f)
    have cross (d e : Fin 2) :
        let x : Fin 5 := ⟨d.val, by omega⟩
        let y : Fin 5 := ⟨2 + e.val, by omega⟩
        P x = P y ∨ P x = P 4 ∨ P y = P 4 := by
      dsimp only
      by_contra! hc
      obtain ⟨x, hx, hy, hi⟩ := omit_all_three a b ⟨i, discard_lt a b hu⟩ hu d e
      have lx : fiveWires a b i (⟨d.val, by omega⟩ : Fin 5) = start false a + d.val := by
        fin_cases d <;> simp [fiveWires]
      have ly : fiveWires a b i (⟨2 + e.val, by omega⟩ : Fin 5) = start true b + e.val := by
        fin_cases e <;> rfl
      exact cannot_hit_three x _ _ _ hc.1 hc.2.1 hc.2.2
        (hit_of_mem (reads _) (lx.symm ▸ hx)) (hit_of_mem (reads _) (ly.symm ▸ hy))
        (hit_of_mem (reads 4) hi)
    exact incompatible_positions P not3 (cross 0 0) (cross 0 1) (cross 1 0) (cross 1 1)
  have different : j0 ≠ k0 ∨ j0 ≠ k1 := by
    by_contra! h
    have hd := oppositeDistinct a b
    exact three_wires _ (arity j0) hd.1 hd.2 (by omega) hj0 (h.1.symm ▸ hk0) (h.2.symm ▸ hk1)
  have someBox : ∃ x : Selection, (gs.filter fun g => !hit (omitted x) g).length ≤ 6 := by
    have make (e : Fin 2) (k : Fin gs.length) (hk : start true b + e.val ∈ (gs.get k).inputs)
        (hne : j0 ≠ k) : ∃ x : Selection, (gs.filter fun g => !hit (omitted x) g).length ≤ 6 := by
      obtain ⟨x, hx, hy⟩ := omit_pair a b 0 e
      have hn := positions gs (omitted x) {j0, k} (by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact hit_of_mem hj0 hx
        · exact hit_of_mem hk hy)
      rw [Finset.card_pair hne] at hn
      exact ⟨x, by omega⟩
    exact different.elim (make 0 k0 (by simpa using hk0)) (make 1 k1 hk1)
  obtain ⟨x, hremain⟩ := someBox
  let w := fun r => clear (discard a b) (box x r)
  have wlen : ∀ r, (w r).length = 10 := fun r => clear_len _ _
  have wh : ∀ r < 9, (wiresFrom gs (w r)).getD o false = (234 : ℕ).testBit r := by
    intro r hr
    have hU : discard a b o = false := Bool.eq_false_iff.2 (fun h => by have := discard_lt a b h; omega)
    have eq := agreeOutside (discard a b) gs no_other (w r) (box x r)
      (by simp [box_len, wlen]) (clear_agrees _ _ (box_len _ _)) o hU
    exact eq.trans (onBox x r hr)
  have wzero : ∀ i, omitted x i = true → ∀ r < 9, (w r).getD i false = false := by
    intro i hi r hr
    have ilt := omitted_lt x hi
    have orig := omitted_false x ⟨i, ilt⟩ hi ⟨r, hr⟩
    change (clear _ _).getD i false = false
    unfold clear
    simp only [List.getD_eq_getElem?_getD] at orig ⊢
    simp only [List.getElem?_ofFn, dite_eq_left ilt, Option.getD_some, orig, Bool.and_false]
  cases a <;> cases b
  · exact bound_from_box gs o x w wA0B0 6 hg wlen
      (cov_of_finite _ w wlen (covA0B0_input x)) (by decide) (by decide) wzero hremain wh excludeA0B0
  · exact bound_from_box gs o x w wA0B1 6 hg wlen
      (cov_of_finite _ w wlen (covA0B1_input x)) (by decide) (by decide) wzero hremain wh excludeA0B1
  · exact bound_from_box gs o x w wA1B0 6 hg wlen
      (cov_of_finite _ w wlen (covA1B0_input x)) (by decide) (by decide) wzero hremain wh excludeA1B0
  · exact bound_from_box gs o x w wA1B1 6 hg wlen
      (cov_of_finite _ w wlen (covA1B1_input x)) (by decide) (by decide) wzero hremain wh excludeA1B1

end Transfer
end PEqualNP.Outside.L_meta_61048_aux

theorem PEqualNP.Outside.L_meta_61048 :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ 8 ∧ PEqualNP.Represents.Represents
        (fun u v : Fin 5 => (16240236 : ℕ).testBit (5 * u.val + v.val)) C) :=
  PEqualNP.Outside.L_meta_61048_aux.Transfer.lower
