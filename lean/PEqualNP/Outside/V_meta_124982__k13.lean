import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124982__k13_aux
def q180 (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def qir (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := q180 packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)
def qmz (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem qdr {start count i : Nat} {check : Nat → Bool}
    (h : qmz start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && qmz (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem q4c {start left right : Nat} {check : Nat → Bool}
    (a : qmz start left check = true)
    (b : qmz (start + left) right check = true) :
    qmz start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && qmz (start + 1) (left + right) check) = true
    change (check start && qmz (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
def qkq (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def qjt (base : List Nat) (fuel remNot token : Nat) :
    (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, remNot, qkq base token, [])
def qi0 (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
def qje (mask token : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, remNot, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      let nextRem := if op == 2 then remNot - 1 else remNot
      some (fuel - 1, nextRem, qi0 w rest, (w, x, y) :: history)
def qk3 (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep
def qk2 (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed
def qgl (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (qk2 mask stock seen word)) words) []
def qbw (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then qk2 mask stock (qk2 mask stock seen a) b else seen))
    history start
def qej (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  qbw mask stock history (qgl mask stock words)
def qt6 (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def qkt (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if qt6 mask word then count + 1 else count) words
def qiq (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w
def q8n (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  qiq mask bank a && qiq mask bank b && (w == a &&& b || w == a ||| b)
def qcm (mask : Nat) (bank : List Nat) (w a : Nat) : Bool :=
  qiq mask bank a && (w == mask ^^^ a)
def q7v (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : (List Nat × Nat) :=
  List.rec (motive := fun _ => List Nat → (List Nat × Nat)) (fun _ => ([], 0))
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !qiq mask bank v then
        if q8n mask bank v (a &&& mask) (b &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2)
        else if qcm mask bank v (a &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2 + 1)
        else next bank
      else next bank) recipes bank
def qeo (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - qkt mask ws
     if remaining < lower then
       let start := qgl mask stock ws
       if start.length + remaining < lower then
         let needed := qbw mask stock history start
         if needed.length + remaining < lower then
           let r := q7v mask needed history.reverse stock
           (r.2 + remNot ≤ boundNb) && (r.1.length + remaining < lower) &&
             ws.all (fun w => qiq mask (r.1 ++ stock) (w &&& mask))
         else false
       else false
     else false)
def qe0 (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => qeo target state bound || later) bounds
def q8x (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def qee (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a b, q8x mask bank a ∧ q8x mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)
def qgb (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a, q8x mask bank a ∧ out = mask ^^^ a
def qsd (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  qgb mask bank out ∨ qee mask bank out
def qfn (mask : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | _, [] => True
  | 0, w :: ws => qee mask roots w ∧ qfn mask (w :: roots) 0 ws
  | nb + 1, w :: ws =>
      (qee mask roots w ∧ qfn mask (w :: roots) (nb + 1) ws) ∨
      (qgb mask roots w ∧ qfn mask (w :: roots) nb ws)
def q179 (nb mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, qfn mask roots nb values →
    q8x mask (values ++ roots) target → minimum ≤ values.length
def q17d (bounds : List (Nat × Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, q179 bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1
theorem qd5 (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp
theorem q58 {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, q8x mask big x)
    (av : q8x mask small w) : q8x mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
theorem q4v {mask : Nat} {roots values : List Nat} {nb1 nb2 : Nat}
    (hle : nb1 ≤ nb2) (h : qfn mask roots nb1 values) :
    qfn mask roots nb2 values := by
  induction values generalizing roots nb1 nb2 with
  | nil => trivial
  | cons w ws ih =>
    cases nb1 with
    | zero =>
      cases nb2 with
      | zero => exact h
      | succ nb2 => exact Or.inl ⟨h.1, ih (Nat.zero_le _) h.2⟩
    | succ nb1 =>
      cases nb2 with
      | zero => omega
      | succ nb2 =>
        rcases h with ⟨gm, tl⟩ | ⟨gn, tl⟩
        · exact Or.inl ⟨gm, ih hle tl⟩
        · exact Or.inr ⟨gn, ih (by omega) tl⟩
theorem q6h {nb mask : Nat} {roots : List Nat} {target m1 m2 : Nat}
    (hle : m1 ≤ m2) (h : q179 nb mask roots target m2) :
    q179 nb mask roots target m1 :=
  fun values build hit => Nat.le_trans hle (h values build hit)
theorem qf3 {bound : (Nat × Nat × List Nat × Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    (old : q17d bounds)
    (new : q179 bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1) :
    q17d (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
def qsn (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j
theorem qjf {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, q8x n bank (f v))
    {values : List Nat} (h : qfn m roots nb values) :
    qfn n bank nb (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, q8x n bank (f v))
      (h : q8x m roots v) : q8x n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  have stepSup {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, q8x n bank (f u)) :
      ∀ w ∈ v :: roots, q8x n (f v :: bank) (f w) := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact q58 (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (src _ hw)
  have mapMono {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, q8x n bank (f u))
      (gm : qee m roots v) : qee n bank (f v) := by
    rcases gm with ⟨a, b, ha, hb, eq | eq⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inl (eq ▸ meet a b)⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inr (eq ▸ join a b)⟩
  have mapNot {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, q8x n bank (f u))
      (gn : qgb m roots v) : qgb n bank (f v) := by
    rcases gn with ⟨a, ha, eq⟩
    exact ⟨f a, av src ha, eq ▸ invert a⟩
  induction values generalizing roots bank nb with
  | nil => trivial
  | cons v vs ih =>
    cases nb with
    | zero =>
      exact ⟨mapMono supply h.1, ih (stepSup supply) h.2⟩
    | succ nb =>
      rcases h with ⟨gm, tl⟩ | ⟨gn, tl⟩
      · exact Or.inl ⟨mapMono supply gm, ih (stepSup supply) tl⟩
      · exact Or.inr ⟨mapNot supply gn, ih (stepSup supply) tl⟩
theorem qm5 {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, q8x n bank (f v))
    (bound : q179 nb n bank (f goal) minimum) :
    q179 nb m roots goal minimum := by
  intro values build hit
  suffices q8x n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (qjf f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact q58 (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)
theorem q9t {mask nb : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, q8x mask big w) (build : qfn mask small nb values) :
    qfn mask big nb values := by
  simpa using qjf id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply build
theorem qdg {nb mask goal minimum : Nat} {old new : List Nat}
    (lower : q179 nb mask old goal minimum) (supply : ∀ w ∈ new, q8x mask old w) :
    q179 nb mask new goal minimum := by
  apply qm5 id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower
def qip (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask
def qy9 (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b
theorem qfb (d : Bool) (a b : Nat) : qy9 d a b = qy9 d b a := by
  cases d <;> simp [qy9, Nat.land_comm, Nat.lor_comm]
variable {mask : Nat} {target : Nat}
def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ qip mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ qip mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ qip mask a ∧ qip mask b ∧ a ≠ b ∧
      qy9 d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (qy9 d a b) U))
theorem LiveWord.stop {target : Nat} (hp : qip mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qip mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : qip mask a) (hb : qip mask b) (hab : a ≠ b)
    (hfresh : qy9 d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (qy9 d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : qip mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qip mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : qip mask a) (hb : qip mask b) (hab : a ≠ b)
      (hfresh : qy9 d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (qy9 d a b) U)),
      motive k t (insert (qy9 d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)
theorem q8m {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, qip mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem qf1 {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : qy9 d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def q14t (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬qip mask w
def qdu (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  ∃ a ∈ ws, qip mask a ∧ w = mask ^^^ a
def q9k (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ qip mask a ∧ qip mask b ∧
    a ≠ b ∧ out = qy9 d a b
theorem qe9 {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q14t mask w z ∨ q9k mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + 1 ∧ LiveWord mask target k' t S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := q8m h z hm
      rcases hz with hr | ⟨d, a, b, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (qy9 d a b)
        have ht : LiveWord mask target k t (insert (qy9 d a b) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : qy9 d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, LiveWord.binary pa pb hab hf ht,
          by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
theorem qfk {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q14t mask w z ∨ qdu mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ t' ≤ t + 1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := q8m h z hm
      rcases hz with hr | ⟨a, ha, hp', eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (mask ^^^ a)
        have ht : LiveWord mask target k t (insert (mask ^^^ a) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, Nat.le_refl _, LiveWord.unary hp' hf ht,
          by simpa using And.intro ha hu⟩
  · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
def q17v (mask word : Nat) : Prop := word &&& mask = word
theorem q66 {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, q17v mask w) (aw : q8x mask bank word) :
    q17v mask word := by
  rcases aw with rfl | rfl | hw
  · simp [q17v]
  · simp [q17v]
  · exact all _ hw
theorem qj8 {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q17v mask w) (g : qsd mask bank out) :
    q17v mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have ma := q66 all ha
    unfold q17v at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := q66 all ha
    have mb := q66 all hb
    simp only [q17v] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := q66 all ha
    have mb := q66 all hb
    unfold q17v at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all
theorem q7p {bank : List Nat}
    (all : ∀ w ∈ bank, q17v mask w) (d : Bool) {a b : Nat}
    (ha : q8x mask bank a) (hb : q8x mask bank b) :
    q14t mask bank (qy9 d a b) ∨ q9k mask bank (qy9 d a b) := by
  have c0 : q14t mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q14t mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : q8x mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ qip mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := q66 all ha
  have mb : b &&& mask = b := q66 all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [qfb]
    cases d
    · exact Or.inl (by simpa [qy9] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [qy9, hz] using c0)
      · exact Or.inl (by simpa [qy9, hm] using cm)
      · exact Or.inl (by simpa [qy9, q14t] using (Or.inl hv : q14t mask bank b))
  · rw [hma, qfb]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [qy9, hz] using c0)
      · exact Or.inl (by simpa [qy9, hm] using cm)
      · exact Or.inl (by simpa [qy9, mb, q14t] using (Or.inl hv : q14t mask bank b))
    · exact Or.inl (by simpa [qy9, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [qy9] using c0)
    · exact Or.inl (by simpa [qy9, q14t] using (Or.inl ha' : q14t mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [qy9, ma, q14t] using (Or.inl ha' : q14t mask bank a))
    · exact Or.inl (by simpa [qy9, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [qy9, q14t] using (Or.inl ha' : q14t mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩
theorem q2u {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q17v mask w) (gate : qee mask bank out) :
    q14t mask bank out ∨ q9k mask bank out := by
  rcases gate with ⟨a, b, ha, hb, h | h⟩
  · subst out; exact q7p all false ha hb
  · subst out; exact q7p all true ha hb
theorem q6t {bank : List Nat} {out : Nat}
    (gate : qgb mask bank out) :
    q14t mask bank out ∨ qdu mask bank out := by
  have c0 : q14t mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q14t mask bank mask := Or.inr fun h => h.2 rfl
  rcases gate with ⟨a, ha, rfl⟩
  by_cases zh : a = 0
  · subst zh; exact Or.inl (by simpa using cm)
  by_cases mh : a = mask
  · subst mh; exact Or.inl (by simpa using c0)
  exact Or.inr ⟨a, (ha.resolve_left zh).resolve_left mh, ⟨zh, mh⟩, rfl⟩
theorem q35 {roots values : List Nat} {nb : Nat}
    (all : ∀ w ∈ roots, q17v mask w) (builds : qfn mask roots nb values)
    (hit : q8x mask (values ++ roots) target) (p : qip mask target) :
    ∃ k t S, k ≤ values.length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots nb with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have ht : q8x mask (ws ++ w :: roots) target :=
      Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    have stepMono {nb' : Nat} (gm : qee mask roots w)
        (tl : qfn mask (w :: roots) nb' ws) (hle : nb' ≤ nb) :
        ∃ k t S, k ≤ (w :: ws).length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ u ∈ S, u ∈ roots := by
      have next : ∀ v ∈ w :: roots, q17v mask v := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact qj8 all (Or.inr gm)
        · exact all _ hv
      obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
      have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
      obtain ⟨k', S', hk', hl, hsub⟩ := qe9 live (q2u all gm) available
      exact ⟨k', t, S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
    cases nb with
    | zero =>
      exact stepMono builds.1 builds.2 (Nat.le_refl 0)
    | succ nb =>
      rcases builds with ⟨gm, tl⟩ | ⟨gn, tl⟩
      · exact stepMono gm tl (Nat.le_refl _)
      · have next : ∀ v ∈ w :: roots, q17v mask v := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact qj8 all (Or.inl gn)
          · exact all _ hv
        obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
        have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
        obtain ⟨k', t', S', hk', htn, hl, hsub⟩ := qfk live (q6t gn) available
        exact ⟨k', t', S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
theorem qc4 {x w : Nat} {ws : List Nat} :
    x ∈ qi0 w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [qi0]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: qi0 w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem q6l {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (qi0 w ws).Nodup := by
  induction ws with
  | nil => simp [qi0]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: qi0 w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [qc4, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem q9x (w : Nat) (ws : List Nat) :
    (qi0 w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [qc4]
theorem qeh {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
theorem q7l {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    qk3 a b op keep % 4 = keep ∧
    qk3 a b op keep / 4 % 3 = op ∧
    qk3 a b op keep / (4 * 3 * 64) = a ∧
    qk3 a b op keep / (4 * 3) % 64 = b := by
  unfold qk3
  omega
def qo2 (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w
theorem qjn {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (qo2 save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem qj4 (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ qo2 save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem qyl {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (qo2 (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [qo2, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [qo2, hw, qeh nd, eq]
theorem qgk {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (qo2 (decide (b ∈ U)) b (qo2 (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := qyl nd eq
  rw [x] at h
  exact qyl (qjn nd _ _) h
theorem qza {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem qho {mask fuel remNot a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hr : remNot ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : qip mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    qje mask (qk3 a a 2 keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot - 1, qi0 (mask ^^^ x) (qo2 (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := q7l (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [qje, ke, op, aa, bb, hx]
  simp [hf, hr, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, qo2]
theorem qgc {mask fuel remNot a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : qip mask (qy9 d x y)) (fresh : qy9 d x y ∉ ws) :
    qje mask (qk3 a b (if d then 1 else 0) keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot, qi0 (qy9 d x y)
        (qo2 (keep.testBit 1) y (qo2 (keep.testBit 0) x ws)),
        (qy9 d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := q7l (a := a) hb64 oh hk
  simp only [qje, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, qo2, qy9, qip]
def qhq (mask : Nat) (target : Nat)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.2.1.Nodup ∧ ∃ k, k ≤ state.1 ∧ LiveWord mask target k state.2.1 state.2.2.1.toFinset
def quj (mask : Nat) (state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.2.1.length ∧
    ((a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    qje mask (qk3 a b op keep) state = some child
theorem qbu {mask fuel u k : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k u (insert (mask ^^^ x) U)) :
    ∃ child, quj mask (fuel, u + 1, ws, history) child ∧ qhq mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := qza xm
  have p := q8m tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by unfold keep; cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := qo2 save x ws
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, u, qi0 (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, Nat.succ_ne_zero u, keepLt⟩, ?_⟩, ?_⟩
  · have eq := qho (fuel := fuel) (remNot := u + 1) (history := history) ha (by omega)
      (by omega) (Nat.succ_ne_zero u) keepLt hx p fn
    rw [keepBit] at eq
    simpa [child] using eq
  · refine ⟨q6l (qjn nd save x) (fun h => fn (qj4 save x ws _ h)),
      k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k u (qi0 (mask ^^^ x) rest).toFinset
    rw [q9x, qyl nd he]
    exact tail
theorem q7o {mask fuel remNot k : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : qy9 d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k remNot (insert (qy9 d x y) U)) :
    ∃ child, quj mask (fuel, remNot, ws, history) child ∧ qhq mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := qza xm
  have hy : ws.getD b 0 = y := qza ym
  let v := qy9 d x y
  have p := q8m tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep; cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := qo2 saveY y (qo2 saveX x ws)
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, remNot, qi0 v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := qgc (fuel := fuel) (remNot := remNot) (history := history) d hab hb (by omega)
      (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨q6l (qjn (qjn nd saveX x) saveY y)
      (fun h => fn (qj4 saveX x ws _ (qj4 saveY y _ _ h))), k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k remNot (qi0 v rest).toFinset
    rw [q9x, qgk nd xy he]
    exact tail
theorem qf2 {mask : Nat} {target : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.2.1.length ≤ 64) (h : qhq mask target state) :
    (state.2.1 = 0 ∧ target ∈ state.2.2.1) ∨
      ∃ child, quj mask state child ∧ qhq mask target child := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨nd, k, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨rt, eq, _⟩ := live
    left
    refine ⟨rt, ?_⟩
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u, U, x, rfl, eq, px, fresh, tail⟩ | ⟨U, x, y, d, eq, px, py, xy, fresh, tail⟩
    · exact qbu nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← qza xm, same, qza ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact q7o nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : qy9 d y x ∉ insert y (insert x U) := by
        rw [qfb d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k remNot (insert (qy9 d y x) U) := by
        rw [qfb d y x]; exact tail
      exact q7o nd width cap eq' xy.symm (by omega) fresh' tail'
theorem q6x (base : List Nat) (token : Nat) : (qkq base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then qkq ws (token >>> 1)
      else w :: qkq ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem qm0 (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (qkq base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [qkq]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then qkq ws (code >>> 1)
        else w :: qkq ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
theorem qhp {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : qsn i j mask)
    (all : ∀ w ∈ S, qsn i j w) : qsn i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [qsn, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [qsn, qy9, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem q85 {i : Nat} (mt : q17v mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def qrq (rows : Nat) : Nat := 2 ^ rows - 1
theorem q17h (v : BitVec rows) : (~~~v).toNat = qrq rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem q84 (bank : List (BitVec rows)) (i : Nat) :
    q8x (qrq rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
def qi8 (m g : Nat) : Nat → Nat → Finset Nat → Prop
  | 0, _, s => g ∈ s
  | n + 1, 0, s => qi8 m g n 0 s ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qi8 m g n 0 (insert (qy9 d a b) s))
  | n + 1, t + 1, s => qi8 m g n (t + 1) s ∨
      (∃ a ∈ s, qi8 m g n t (insert (m ^^^ a) s)) ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qi8 m g n (t + 1) (insert (qy9 d a b) s))
theorem qg6 {m g : Nat} {n t : Nat} {s q : Finset Nat} (sub : s ⊆ q)
    (h : qi8 m g n t s) : qi8 m g n t q := by
  induction n generalizing t s q with
  | zero => exact sub h
  | succ n ih =>
    cases t with
    | zero =>
      rcases h with h | ⟨a, ha, b, hb, d, h⟩
      · exact Or.inl (ih sub h)
      · exact Or.inr ⟨a, sub ha, b, sub hb, d, ih (Finset.insert_subset_insert _ sub) h⟩
    | succ t =>
      rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
      · exact Or.inl (ih sub h)
      · exact Or.inr (Or.inl ⟨a, sub ha, ih (Finset.insert_subset_insert _ sub) h⟩)
      · exact Or.inr (Or.inr ⟨a, sub ha, b, sub hb, d, ih (Finset.insert_subset_insert _ sub) h⟩)
theorem qco {m g : Nat} {n t1 t2 : Nat} {s : Finset Nat} (hle : t1 ≤ t2)
    (h : qi8 m g n t1 s) : qi8 m g n t2 s := by
  induction n generalizing t1 t2 s with
  | zero => exact h
  | succ n ih =>
    cases t1 with
    | zero =>
      cases t2 with
      | zero => exact h
      | succ t2 =>
        rcases h with h | ⟨a, ha, b, hb, d, h⟩
        · exact Or.inl (ih (Nat.zero_le _) h)
        · exact Or.inr (Or.inr ⟨a, ha, b, hb, d, ih (Nat.zero_le _) h⟩)
    | succ t1 =>
      cases t2 with
      | zero => omega
      | succ t2 =>
        rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
        · exact Or.inl (ih hle h)
        · exact Or.inr (Or.inl ⟨a, ha, ih (by omega) h⟩)
        · exact Or.inr (Or.inr ⟨a, ha, b, hb, d, ih hle h⟩)
abbrev qil (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m
def qxk (m : Nat) (s : Finset Nat) := s.filter (qil m)
def qet (m : Nat) (s : Finset Nat) := s.image fun w => w &&& m
theorem q18e {m a : Nat} {s : Finset Nat} (ha : a ∉ s) :
    (qxk m (insert a s)).card = (qxk m s).card + (if qil m a then 1 else 0) := by
  by_cases f : qil m a <;> simp [qxk, Finset.filter_insert, f, ha]
theorem q18k (m a : Nat) (s : Finset Nat) :
    (qxk m (insert a s)).card ≤ (qxk m s).card + (if qil m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [q18e old]
theorem q18j (m a : Nat) (s : Finset Nat) :
    qet m (insert a s) = insert (a &&& m) (qet m s) := Finset.image_insert ..
theorem q17b {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem qmm (m a b : Nat) (d : Bool) :
    qy9 d a b &&& m = qy9 d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [qy9, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem q18f {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    qil m (mask ^^^ a) ↔ qil m a := by
  unfold qil
  rw [q17b sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
theorem q188 {m a b : Nat} {d : Bool} (ha : qil m a) (hb : qil m b) :
    qil m (qy9 d a b) := by
  unfold qil at *
  rw [qmm]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [qy9, ha, hb]
theorem qms {m a b : Nat} {d : Bool} (h : qil m a ∨ qil m b) :
    qy9 d a b &&& m = 0 ∨ qy9 d a b &&& m = m ∨
      qy9 d a b &&& m = a &&& m ∨ qy9 d a b &&& m = b &&& m := by
  rw [qmm]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := qd5 m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha | ha) | (hb | hb) <;> cases d <;>
    simp [qy9, *, top1, top2, right1, right2]
def q8r (m : Nat) (s : Finset Nat) := insert 0 (insert m (qet m s))
theorem qfa {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat)
    (submask : mask &&& m = m) (properGoal : ¬ qil m goal) :
    ∃ n, n + (qxk m s).card ≤ k ∧ qi8 m (goal &&& m) n t (q8r m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0, ?_, ?_⟩
    · simp only [qxk, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ q8r m {goal}
      simp [q8r, qet]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n, cap, built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [q18e nn] at cap
    have card := q18k m a u
    have old : a &&& m ∈ q8r m (insert a u) := by simp [q8r, q18j]
    by_cases f : qil m a
    · have ff := (q18f submask a).mpr f
      simp only [f, ff, ite_true] at cap card
      refine ⟨n, by omega, qco (Nat.le_succ t) (qg6 ?_ built)⟩
      intro w hw
      simp only [q8r, q18j, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (q18f submask a).mp f
      simp only [f, nf, ite_false] at cap card
      refine ⟨n + 1, by omega, Or.inr (Or.inl ⟨_, old, qg6 ?_ built⟩)⟩
      intro w hw
      simp only [q8r, q18j, Finset.mem_insert] at hw ⊢
      rw [q17b submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := qy9 d a b
    obtain ⟨n, cap, built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + (qxk m (insert v u)).card ≤ k at cap
    rw [q18e nn] at cap
    have ca := q18k m a (insert b u)
    have cb := q18k m b u
    by_cases simple : qil m a ∨ qil m b
    · have budget : n + (qxk m (insert a (insert b u))).card ≤ k + 1 := by
        by_cases fa : qil m a <;> by_cases fb : qil m b <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | have vf : qil m v := q188 fa fb; simp only [vf, ite_true] at cap; omega | omega | tauto
      refine ⟨n, budget, qg6 ?_ built⟩
      intro w hw
      simp only [q8r, q18j, Finset.mem_insert] at hw ⊢
      rcases hw with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := qms (d := d) simple
        tauto
      · tauto
    · have fa : ¬qil m a := fun h => simple (Or.inl h)
      have fb : ¬qil m b := fun h => simple (Or.inr h)
      simp only [fa, fb, ite_false] at ca cb
      have ha : a &&& m ∈ q8r m (insert a (insert b u)) := by simp [q8r, q18j]
      have hb : b &&& m ∈ q8r m (insert a (insert b u)) := by simp [q8r, q18j]
      have sub : q8r m (insert v u) ⊆ insert (qy9 d (a &&& m) (b &&& m))
          (q8r m (insert a (insert b u))) := by
        intro w hw
        simp only [q8r, q18j, Finset.mem_insert] at hw ⊢
        rw [qmm] at hw
        tauto
      refine ⟨n + 1, by omega, ?_⟩
      cases t with
      | zero => exact Or.inr ⟨a &&& m, ha, b &&& m, hb, d, qg6 sub built⟩
      | succ t => exact Or.inr (Or.inr ⟨a &&& m, ha, b &&& m, hb, d, qg6 sub built⟩)
theorem q7e {mask : Nat} {bank : List Nat} {v : Nat} :
    qiq mask bank v = true ↔ q8x mask bank v := by
  simp [qiq, q8x, or_assoc]
theorem q7 {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : q8n mask bank v a b = true) : qee mask bank v := by
  simp only [q8n, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, q7e] at h
  exact ⟨a, b, h.1.1, h.1.2, h.2⟩
theorem q9 {mask : Nat} {bank : List Nat} {v a : Nat}
    (h : qcm mask bank v a = true) : qgb mask bank v := by
  simp only [qcm, Bool.and_eq_true, beq_iff_eq, q7e] at h
  exact ⟨a, h.1, h.2⟩
theorem q3 (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) :
    let r := q7v mask needed recipes bank
    qfn mask bank r.2 r.1 := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change
      (let v := w &&& mask
       let res :=
         if needed.contains v && !qiq mask bank v then
           if q8n mask bank v (a &&& mask) (b &&& mask) then
             let r := q7v mask needed recipes (v :: bank)
             (v :: r.1, r.2)
           else if qcm mask bank v (a &&& mask) then
             let r := q7v mask needed recipes (v :: bank)
             (v :: r.1, r.2 + 1)
           else q7v mask needed recipes bank
         else q7v mask needed recipes bank
       qfn mask bank res.2 res.1)
    dsimp only
    split
    · split
      · rename_i _ hm
        have htl := ih ((w &&& mask) :: bank)
        have hgm := q7 hm
        dsimp only at htl ⊢
        cases hr : (q7v mask needed recipes ((w &&& mask) :: bank)).2 with
        | zero => rw [hr] at htl; exact ⟨hgm, htl⟩
        | succ n => rw [hr] at htl; exact Or.inl ⟨hgm, htl⟩
      · split
        · rename_i _ _ hn
          exact Or.inr ⟨q9 hn, ih ((w &&& mask) :: bank)⟩
        · exact ih bank
    · exact ih bank
theorem q9n (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    qkt mask words = (qxk mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : qt6 mask w = true ↔ qil mask w := by
      simp [qt6, qil]
    change (if qt6 mask w then qkt mask ws + 1 else qkt mask ws) = _
    rw [List.toFinset_cons, q18e fresh, ih nd.2]
    by_cases h : qil mask w
    · simp [h, bool.mpr h]
    · have no : qt6 mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
theorem qbz {mask nb1 nb2 : Nat} {roots first second : List Nat}
    (left : qfn mask roots nb1 first)
    (right : qfn mask (first ++ roots) nb2 second) :
    qfn mask roots (nb1 + nb2) (first ++ second) := by
  have permWeak {nb : Nat} {bank other vals : List Nat} (perm : bank.Perm other)
      (h : qfn mask bank nb vals) : qfn mask other nb vals :=
    q9t (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h
  induction first generalizing roots nb1 with
  | nil => exact q4v (Nat.le_add_left nb2 nb1) right
  | cons w ws ih =>
    have right' : qfn mask (ws ++ w :: roots) nb2 second :=
      permWeak (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right
    cases nb1 with
    | zero =>
      have tl := ih left.2 right'
      cases nb2 with
      | zero => exact ⟨left.1, tl⟩
      | succ nb2 => exact Or.inl ⟨left.1, tl⟩
    | succ nb1 =>
      rw [Nat.succ_add]
      rcases left with ⟨gm, ltl⟩ | ⟨gn, ltl⟩
      · exact Or.inl ⟨gm, by simpa [Nat.succ_add] using ih ltl right'⟩
      · exact Or.inr ⟨gn, ih ltl right'⟩
theorem q4y {mask goal n t : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : qi8 mask goal n t pool) (supply : ∀ w ∈ pool, q8x mask bank w) :
    ∃ values, values.length ≤ n ∧ qfn mask bank t values ∧
      q8x mask (values ++ bank) goal := by
  induction n generalizing t pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have addMono {w : Nat} (g : qee mask bank w)
        (tail : qi8 mask goal n t (insert w pool)) :
        ∃ values, values.length ≤ n + 1 ∧ qfn mask bank t values ∧
          q8x mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, q8x mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact q58 (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · cases t with
        | zero => exact ⟨g, build⟩
        | succ t => exact Or.inl ⟨g, build⟩
      · rcases hit with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    cases t with
    | zero =>
      rcases h with h | ⟨a, ha, b, hb, d, h⟩
      · obtain ⟨values, cap, build, hit⟩ := ih h supply
        exact ⟨values, by omega, build, hit⟩
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [qy9]⟩ h
    | succ t =>
      rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
      · obtain ⟨values, cap, build, hit⟩ := ih h supply
        exact ⟨values, by omega, build, hit⟩
      · have growing : ∀ v ∈ insert (mask ^^^ a) pool, q8x mask ((mask ^^^ a) :: bank) v := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inr (Or.inr List.mem_cons_self)
          · exact q58 (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
        obtain ⟨values, budget, build, hit⟩ := ih h growing
        refine ⟨(mask ^^^ a) :: values, by simp only [List.length_cons]; omega,
          Or.inr ⟨⟨a, supply a ha, rfl⟩, build⟩, ?_⟩
        rcases hit with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [qy9]⟩ h
theorem qf {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {bound : (Nat × Nat × List Nat × Nat × Nat)}
    (known : q179 bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1)
    (submask : mask &&& bound.2.1 = bound.2.1)
    (viable : qhq mask target state) :
    qeo target state bound = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k remNot ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let r := q7v cut (qej cut stock ws history) history.reverse stock
  change (decide (remNot ≤ boundNb) && (target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - qkt cut ws < minimum then
      if (qgl cut stock ws).length + (fuel - qkt cut ws) < minimum then
        if (qej cut stock ws history).length + (fuel - qkt cut ws) < minimum then
          decide (r.2 + remNot ≤ boundNb) &&
            decide (r.1.length + (fuel - qkt cut ws) < minimum) &&
            ws.all (fun w => qiq cut (r.1 ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨_, goalEq⟩, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at scan
  obtain ⟨⟨notFit, length⟩, sources⟩ := scan
  have pn : ¬qil cut target := by simpa [qil, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := qfa live cut submask pn
  rw [← q9n cut nd] at hn
  change n + qkt cut ws ≤ k at hn
  have supply : ∀ w ∈ q8r cut ws.toFinset, q8x cut (r.1 ++ stock) w := by
    intro w hw
    simp only [q8r, qet, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact q7e.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := q4y build supply
  have rBuilt : qfn cut stock r.2 r.1 := q3 cut _ history.reverse stock
  have both := q4v notFit (qbz rBuilt built)
  have hit : q8x cut ((r.1 ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact q58 (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (r.1 ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem qk {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (known : q17d bounds) (submask : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (viable : qhq mask target state) :
    qe0 target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (qeo target state bound || qe0 target bounds state) = false
    rw [qf (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
def qg9 (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem qmo (f : (Fin rows → Bool)) (i : Fin rows) :
    (qg9 f).getLsbD i.val = f i := by
  simp only [qg9, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem qmu (a b : (Fin rows → Bool)) :
    qg9 (fun i => a i && b i) = qg9 a &&& qg9 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, qmo a ⟨i, hi⟩, qmo b ⟨i, hi⟩, qmo _ ⟨i, hi⟩]
theorem qtu (a b : (Fin rows → Bool)) :
    qg9 (fun i => a i || b i) = qg9 a ||| qg9 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, qmo a ⟨i, hi⟩, qmo b ⟨i, hi⟩, qmo _ ⟨i, hi⟩]
def qls (f : (Fin rows → Bool)) : Nat := (qg9 f).toNat
def q10c (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  qls fun i => word.testBit (sourceIndex i).val
theorem qm2 : qls (fun _ : Fin rows => false) = 0 := by
  have eq : qg9 (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [qmo _ ⟨i, hi⟩]
    simp
  simp [qls, eq]
theorem qfx (sourceIndex : Fin rows → Fin rows) : q10c sourceIndex 0 = 0 := by
  simpa [q10c] using (qm2 (rows := rows))
theorem qi1 (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q10c sourceIndex (a &&& b) = q10c sourceIndex a &&& q10c sourceIndex b := by
  simp only [q10c, Nat.testBit_and, qls, qmu, BitVec.toNat_and]
theorem qjm (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q10c sourceIndex (a ||| b) = q10c sourceIndex a ||| q10c sourceIndex b := by
  simp only [q10c, Nat.testBit_or, qls, qtu, BitVec.toNat_or]
theorem qi6 (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q10c sourceIndex (a ^^^ b) = q10c sourceIndex a ^^^ q10c sourceIndex b := by
  have eq : qg9 (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      qg9 (fun i => a.testBit (sourceIndex i).val) ^^^
      qg9 (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, qmo _ ⟨i, hi⟩, qmo _ ⟨i, hi⟩, qmo _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [q10c, qls, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem q5 (sourceIndex : Fin rows → Fin rows)
    {nb oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : q179 nb oldMask bank src minimum)
    (masks : q10c sourceIndex newMask = oldMask)
    (goal : q10c sourceIndex dst = src)
    (supply : ∀ w ∈ roots, q8x oldMask bank (q10c sourceIndex w)) :
    q179 nb newMask roots dst minimum := by
  apply qm5 (q10c sourceIndex) (qfx sourceIndex) masks
    (fun w => by rw [qi6, masks]) (qi1 sourceIndex) (qjm sourceIndex) supply
  rwa [goal]
theorem qim (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (q10c sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  qmo _ i
theorem q82 (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (q10c sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (qg9 _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem qhk (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : q17v (qrq rows) a) (bb : q17v (qrq rows) b)
    (eq : q10c sourceIndex a = q10c sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [qim, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, qrq, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
theorem q13m (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3
theorem q17c (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q17p (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q18d (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q18i (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
def qg3 (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
theorem qic {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : qg3 goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := qy9 op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (qf1 tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact q13m goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q17c a b e i h1 h2 h3) (fun e i h1 h2 h3 => q17p a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact q13m goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q18d a b e i h1 h2 h3) (fun e i h1 h2 h3 => q18i a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)
theorem qf5 {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., q17c a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q17p a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., q18d a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q18i a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩
namespace PackedRect
theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]
def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)
theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl
def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)
def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12
theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp
theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]
def full : ℕ := 22300745198530623141535718272648361505980415
theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]
theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q
theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q
theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q
theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]
theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl
theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim
def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)
def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)
theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]
theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp
theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp
def rowM : ℕ := 5445847423328601499764522166702896582657
theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩
def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM
def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095
def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)
def hull (p : ℕ) : ℕ := hullC (Nat.land p full)
theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩
theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩
theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩
theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩
def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))
def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))
def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))
def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0
def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)
def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)
def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')
def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)
theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1
theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1
theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1
theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2
theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab
theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2
theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3
theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl
theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)
def avOK1Cov (as : List ℕ) : Bool :=
  Nat.beq (Nat.land (orL as) full) full && avOK1 as
theorem orL_tb (q : ℕ) : ∀ as : List ℕ, (orL as).testBit q = true ↔ ∃ a ∈ as, a.testBit q = true
  | [] => by simp [orL]
  | a :: l => by
    simp only [orL, tb_lor, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, orL_tb q l]
theorem avOK1Cov_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1Cov (zs.map Prod.snd) = true := by
  unfold avOK1Cov
  rw [Bool.and_eq_true]
  refine ⟨?_, avOK1_sound hP⟩
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, full_tb]
  by_cases hq : q < 144
  · obtain ⟨z, hz, hzq⟩ := hP.cov q hq
    have h1 : (orL (zs.map Prod.snd)).testBit q = true :=
      (orL_tb q _).mpr ⟨z.2, List.mem_map_of_mem hz, hP.sub z hz q hzq⟩
    simp [hq, h1]
  · simp [hq]
end PackedRect
def qfv (w : (Nat × Nat × Nat)) : Nat := w.1
def qj6 (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
def q80 (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p && !w.testBit n) &&
    stock.all (fun x => x == w || !x.testBit p || x.testBit n)
theorem q19 {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : qj6 mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    qfv entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [qj6, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp, mn⟩, tp⟩, tn⟩, unequal⟩, rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, qsn p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [qfv, e] using hx)
    simpa [hw, qsn] using h
  have agree := qhp live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [qsn, tp, falseBit] at agree
theorem q2 {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : q80 mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    qfv entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [q80, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, _⟩, tp⟩, tn⟩, _⟩, rest⟩ := ok
  have falseBit : target.testBit n = false := by simpa using tn
  obtain ⟨u, hu, up, un⟩ := qf5 live tp falseBit
  have h := List.all_eq_true.mp rest u (sub u hu)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', up, un] at h
  rcases h with (rfl | h) | h
  · exact hu
  · simp at h
  · simp at h
theorem q4 {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : witnesses.all (q80 mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    (witnesses.map qfv).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact q2 (List.all_eq_true.mp ok entry mem) sub live
theorem qb {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : qip mask target)
    (masked : ∀ w ∈ stock, q17v mask w)
    (ok : witnesses.all (q80 mask target stock) = true)
    (bound : minimum ≤ (witnesses.map qfv).toFinset.card - 1) :
    q179 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q35 masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have card := Finset.card_le_card (q4 ok sub live)
  have size := (qf1 live).2
  omega
theorem q1y {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : qip mask target)
    (masked : ∀ w ∈ stock, q17v mask w)
    (ok : witnesses.all (q80 mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : qip cut (target &&& cut))
    (supplies : ∀ w ∈ stock, q8x cut cutStock (w &&& cut))
    (known : q179 0 cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (qxk cut (witnesses.map qfv).toFinset).card) :
    q179 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q35 masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have subW := q4 ok sub live
  have subFlat : qxk cut (witnesses.map qfv).toFinset ⊆ qxk cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬qil cut target := by simpa [qil, qip] using cutProper
  obtain ⟨n, budget, built⟩ := qfa live cut submask pf
  have starts : ∀ w ∈ q8r cut S, q8x cut cutStock w := by
    intro w hw
    simp only [q8r, qet, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys, len, built', out⟩ := q4y built starts
  have lower := known ys built' out
  omega
def q5r (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes
def q171 (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ q10c select mask = mask ∧ q10c select goal = goal
def qwd (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def qm7 (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem qaa : qm7 (fun _ => 0) := by
  simp [qm7]
theorem qfh {f g : Nat → Nat} (hf : qm7 f) (hg : qm7 g) :
    qm7 (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩
theorem q9q (mask n : Nat) : qm7 (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem q7r (mask n : Nat) : qm7 (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem qab (move : (List (Nat × Nat) × List (Nat × Nat))) : qm7 (qwd move) := by
  obtain ⟨left, right⟩ := move
  unfold qwd
  apply qfh
  · induction left with
    | nil => exact qaa
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qfh (q9q part count) ih
  · induction right with
    | nil => exact qaa
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qfh (q7r part count) ih
def q123 (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (qwd step w)) move) w
theorem qgx : qm7 id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem qa4 {f g : Nat → Nat} (hf : qm7 f) (hg : qm7 g) :
    qm7 (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩
theorem qcs (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : qm7 (q123 move) := by
  induction move with
  | nil => exact qgx
  | cons op ops ih =>
    change qm7 (fun w => q123 ops (qwd op w))
    exact qa4 ih (qab op)
theorem qay (select : Fin rows → Fin rows) : qm7 (q10c select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (q10c select w).testBit ii.val = true ↔ _
    rw [qim]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (q10c select (2 ^ (select ii).val)).testBit ii.val = true
      rw [qim, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (q10c select (2^j)).testBit ii.val = true at bit
      rw [qim, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [q82 _ _ _ (Nat.le_of_not_gt inside)]
    simp [q82 _ _ _ (Nat.le_of_not_gt inside)]
theorem qr {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : q17v (qrq rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q123 move (2 ^ i.val) = q10c select (2 ^ i.val))
    {w : Nat} (masked : q17v mask w) : q123 move w = q10c select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [qcs, qay]
  have source {j : Nat} (bit : w.testBit j = true) :
      q123 move (2^j) = q10c select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, qrq, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
theorem qcz {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      q10c select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (q10c select (2 ^ j.val)).testBit pos.val = _
    rw [qim, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [q82 _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem q7j {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : q17v (qrq rows) mask)
    (gm : q17v mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q123 move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : q123 move mask = mask) (sameGoal : q123 move goal = goal) :
    q171 mask goal select ∧ ∀ w, q17v mask w → q123 move w = q10c select w := by
  have agree {w : Nat} (hw : q17v mask w) : q123 move w = q10c select w :=
    qr bm (fun i h => (basis i h).trans (qcz left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [q17v])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem qfo {mask w : Nat} (bm : q17v (qrq rows) mask)
    (bw : q17v mask w) : q17v (qrq rows) w := by
  unfold q17v at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem q70 {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : q171 mask goal select) (maskBounds : q17v (qrq rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, q17v mask w) :
    LiveWord mask goal k t (S.image (q10c select)) := by
  let f := q10c select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : q17v mask a) (mb : q17v mask b) :
      f a = f b → a = b :=
    qhk select auto.1 (qfo maskBounds ma) (qfo maskBounds mb)
  have proper {a : Nat} (ma : q17v mask a) (ha : qip mask a) :
      qip mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [q17v]) (eq.trans (qfx select).symm)),
      fun eq => ha.2 (inj ma (by simp [q17v]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : q17v mask v)
      (ms : ∀ w ∈ S, q17v mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : q17v mask v := by
      apply qj8 (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, q17v mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change q10c select (mask ^^^ a) = _
      rw [qi6, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := qy9 op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : q17v mask v := by
      apply qj8 (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, qy9]⟩
    have hnew : ∀ w ∈ insert v U, q17v mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = qy9 op (f a) (f b) := by
      cases op
      · exact qi1 ..
      · exact qjm ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht
def qdb (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => qi0 (q123 m w) next) ws
theorem qhy {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, q123 m w = q10c select w) :
    (qdb m ws).toFinset = ws.toFinset.image (q10c select) := by
  induction ws with
  | nil => simp [qdb]
  | cons w ws ih =>
    change (qi0 (q123 m w) (qdb m ws)).toFinset = _
    rw [q9x, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def qs6 (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0
def qjj (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows
theorem qf4 (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (qjj w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (qjj w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]
def qli (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := qjj w chart.val
def qxz (mask goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, mask.testBit (qs6 chart i.val) = true ∧ goal.testBit (qs6 chart i.val) = true) ∧
  (∀ i : Fin 12, mask.testBit (qs6 chart (12 + i.val)) = true ∧ goal.testBit (qs6 chart (12 + i.val)) = false)
def qjb (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (qxz mask goal c) (by unfold qxz; infer_instance)
theorem qek {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : qjb mask goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    qxz mask goal c := by
  subst chart
  unfold qxz
  exact of_decide_eq_true ok
theorem qd6 (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (qli chart w).testBit i = w.testBit (qs6 chart i) := by
  exact qf4 w chart.val i (by rw [chart.property]; exact hi)
theorem qel {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : qxz mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (qs6 chart i) = true := (ok.1 ⟨i, hi⟩).1
theorem qsa {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : qxz mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (qs6 chart i) = true := (ok.1 ⟨i, hi⟩).2
theorem qe6 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : qxz mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (qs6 chart (12 + i)) = true := (ok.2 ⟨i, hi⟩).1
theorem qrc {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : qxz mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (qs6 chart (12 + i)) = false := (ok.2 ⟨i, hi⟩).2
theorem q6d {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : qxz mask goal chart) (nd : ws.Nodup) (kw : qg3 goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (qli chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (qs6 chart p) (qs6 chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (qli chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) : (12 * a + b) / 12 = a ∧ (12 * a + b) % 12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega, ?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (qsa ok hp) (qsa ok hp') (qrc ok hn)
        (qrc ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (qsa ok (show q / 12 < 12 by omega))
        (qrc ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (qsa ok hp) (qrc ok hn)).2
      change (label (q / 12) (q % 12)).testBit (qs6 chart (q / 12)) = true ∧
        (label (q / 12) (q % 12)).testBit (qs6 chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (qli chart w) (q / 12) (q % 12) hp hn
        ((qd6 chart w (by omega)).trans h.1)
        ((qd6 chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw
theorem qia {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : qxz mask goal chart) (tight : ws.length = fuel + 1)
    (viable : qhq mask goal (fuel, 0, ws, [])) : PackedRect.rectOK1 (ws.map (qli chart)) = true := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qf1 live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 0 ≤ k + 1 at card
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  exact q6d ok nd (qic live hk)
def qhx (mask : Nat) (sign : Nat → Bool) (w : Nat) : Nat :=
  if sign w then mask ^^^ w else w
def q10 (mask goal : Nat) (ws : Finset Nat) (sign : Nat → Bool) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ ws ∧ (qhx mask sign (f e i)).testBit e = true ∧
        (qhx mask sign (f e i)).testBit i = false) ∧
    (∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
theorem q86 (mask goal : Nat) (D D' : Finset Nat) (sign sign' : Nat → Bool)
    (u v w : Nat) (c : Nat → Nat → Bool) (f : Nat → Nat → Nat)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D ∧ sign x = sign' x)
    (hf : ∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ D' ∧ (qhx mask sign' (f e i)).testBit e = true ∧
        (qhx mask sign' (f e i)).testBit i = false)
    (hr : ∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qhx mask sign' w).testBit e = true → (qhx mask sign' w).testBit i = false →
      c e i = true → (qhx mask sign u).testBit e = true ∧ (qhx mask sign u).testBit i = false)
    (hcv : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qhx mask sign' w).testBit e = true → (qhx mask sign' w).testBit i = false →
      c e i = false → (qhx mask sign v).testBit e = true ∧ (qhx mask sign v).testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    q10 mask goal D sign := by
  have hg : ∀ e i, f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i h
    rw [ite_eq_left h]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i hme he hmi hi
    dsimp only
    obtain ⟨h1, h2, h3⟩ := hf e i hme he hmi hi
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i hme hmi h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i hme hmi h2 h3 hcc⟩
    · rw [ite_eq_right hw]
      obtain ⟨hmem, hsg⟩ := hsub _ h1 hw
      exact ⟨hmem, by simpa [qhx, hsg] using h2, by simpa [qhx, hsg] using h3⟩
  · intro e i e' i' hme he hme' he' hmi hi hmi' hi' heq
    dsimp only at heq ⊢
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
        (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' hme he hme' he' hmi hi hmi' hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left h3, ite_eq_left h1, hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right h2] at heq'
        have hm := (hf e' i' hme' he' hmi' hi').1
        rcases hg e i h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right h1] at heq'
        have hm := (hf e i hme he hmi hi).1
        rcases hg e' i' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' hme he hme' he' hmi hi hmi' hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right h3n]
        exact h3
theorem q16f (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hai : a.testBit i <;> cases hbi : b.testBit i <;> simp_all
theorem qvq (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q176 (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> simp_all
theorem q177 (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q2p {mask goal : Nat} {k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (tight : S.card + t = k + 1) :
    ∃ sign : Nat → Bool, q10 mask goal S sign := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, _⟩ := live
    refine ⟨fun _ => false, fun _ _ => goal, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    intro e i _ he _ hi
    exact ⟨by simp, by simpa [qhx] using he, by simpa [qhx] using hi⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, rfl, rfl, pa, fresh, tail⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · let v := mask ^^^ a
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have tailSize := (qf1 tail).2
      change (insert v U).card + u ≤ k + 1 at tailSize
      rw [Finset.card_insert_of_notMem vU] at tailSize
      have paCard := Finset.card_insert_le a U
      have aU : a ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        omega
      rw [Finset.card_insert_of_notMem aU] at tight
      obtain ⟨sign', f', hf', hr'⟩ := ih tail (by
        change (insert v U).card + u = k + 1
        rw [Finset.card_insert_of_notMem vU]
        omega)
      let sign : Nat → Bool := fun x => if x = a then !sign' v else sign' x
      have aNotIn : a ∉ insert v U := by simp [vA.symm, aU]
      have flipBit (r : Nat) (mr : mask.testBit r = true) :
          (qhx mask sign a).testBit r = (qhx mask sign' v).testBit r := by
        simp only [qhx, sign, ite_true, v]
        cases sign' v <;> simp [Nat.testBit_xor, mr]
      refine ⟨sign, fun e i => if f' e i = v then a else f' e i, ?_, ?_⟩
      · intro e i hme he hmi hi
        dsimp only
        obtain ⟨h1, h2, h3⟩ := hf' e i hme he hmi hi
        by_cases hv : f' e i = v
        · rw [hv] at h2 h3
          rw [ite_eq_left hv]
          exact ⟨Finset.mem_insert_self .., by rwa [flipBit e hme], by rwa [flipBit i hmi]⟩
        · rw [ite_eq_right hv]
          have hmem : f' e i ∈ U := (Finset.mem_insert.mp h1).resolve_left hv
          have hne : f' e i ≠ a := fun eq => aU (eq ▸ hmem)
          exact ⟨Finset.mem_insert_of_mem hmem,
            by simpa [qhx, sign, hne] using h2,
            by simpa [qhx, sign, hne] using h3⟩
      · intro e i e' i' hme he hme' he' hmi hi hmi' hi' heq
        dsimp only at heq ⊢
        have hInj : ∀ x ∈ insert v U, ∀ y ∈ insert v U,
            (if x = v then a else x) = (if y = v then a else y) → x = y := by
          intro x hx y hy hxy
          by_cases hxv : x = v <;> by_cases hyv : y = v
          · exact hxv.trans hyv.symm
          · rw [ite_eq_left hxv, ite_eq_right hyv] at hxy
            exact absurd (hxy ▸ hy) aNotIn
          · rw [ite_eq_right hxv, ite_eq_left hyv] at hxy
            exact absurd (hxy.symm ▸ hx) aNotIn
          · simpa [hxv, hyv] using hxy
        have eqf := hInj _ (hf' e i hme he hmi hi).1 _ (hf' e' i' hme' he' hmi' hi').1 heq
        have hstep := hr' e i e' i' hme he hme' he' hmi hi hmi' hi' eqf
        rw [hstep]
    · let v := qy9 op a b
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have vB : v ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
      have tailSize := (qf1 tail).2
      change (insert v U).card + t ≤ k + 1 at tailSize
      rw [Finset.card_insert_of_notMem vU] at tailSize
      have paCard := Finset.card_insert_le a (insert b U)
      have pbCard := Finset.card_insert_le b U
      have aU : a ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
        omega
      have bU : b ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        have := Finset.card_insert_le a U
        omega
      have aNotIn : a ∉ insert v U := by simp [vA.symm, aU]
      have bNotIn : b ∉ insert v U := by simp [vB.symm, bU]
      obtain ⟨sign', f', hf', hr'⟩ := ih tail (by
        change (insert v U).card + t = k + 1
        rw [Finset.card_insert_of_notMem vU]
        omega)
      let s := sign' v
      let sign : Nat → Bool := fun x => if x = a ∨ x = b then s else sign' x
      have hsub : ∀ x ∈ insert v U, x ≠ v → x ∈ insert a (insert b U) ∧ sign x = sign' x := by
        intro x hx hnv
        have hxU : x ∈ U := (Finset.mem_insert.mp hx).resolve_left hnv
        have hxa : x ≠ a := fun eq => aU (eq ▸ hxU)
        have hxb : x ≠ b := fun eq => bU (eq ▸ hxU)
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxU), by simp [sign, hxa, hxb]⟩
      have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
      have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
      have hsa : sign a = s := by simp [sign]
      have hsb : sign b = s := by simp [sign]
      refine ⟨sign, ?_⟩
      cases hs : s with
      | false =>
        have hwa : qhx mask sign a = a := by simp [qhx, hsa, hs]
        have hwb : qhx mask sign b = b := by simp [qhx, hsb, hs]
        have hwv : qhx mask sign' v = qy9 op a b := by simp [qhx, s, hs, v]
        cases op
        · exact q86 mask goal _ _ sign sign' a b v (fun _ i => !(a.testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q17c a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q17p a b e i h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
        · exact q86 mask goal _ _ sign sign' a b v (fun e _ => a.testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q18d a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q18i a b e i h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
      | true =>
        have hwa : qhx mask sign a = mask ^^^ a := by simp [qhx, hsa, hs]
        have hwb : qhx mask sign b = mask ^^^ b := by simp [qhx, hsb, hs]
        have hwv : qhx mask sign' v = mask ^^^ qy9 op a b := by simp [qhx, s, hs, v]
        cases op
        · exact q86 mask goal _ _ sign sign' a b v (fun e _ => (mask ^^^ a).testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q16f mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact qvq mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
        · exact q86 mask goal _ _ sign sign' a b v (fun _ i => !((mask ^^^ a).testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q176 mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q177 mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
theorem q1 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    {ws : List Nat} {sign : Nat → Bool}
    (ok : qxz mask goal chart) (nd : ws.Nodup) (kw : q10 mask goal ws.toFinset sign) :
    PackedRect.avOK1Cov (ws.map (fun w => PackedRect.rectW (qli chart (qhx mask sign w)))) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (qs6 chart p) (qs6 chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (qli chart (qhx mask sign w)))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) : (12 * a + b) / 12 = a ∧ (12 * a + b) % 12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega, ?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (qel ok hp) (qsa ok hp) (qel ok hp') (qsa ok hp')
        (qe6 ok hn) (qrc ok hn) (qe6 ok hn') (qrc ok hn')
        (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt q (by decide)
      have member := (good _ _ (qel ok hp) (qsa ok hp) (qe6 ok hn) (qrc ok hn)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (qel ok hp) (qsa ok hp) (qe6 ok hn) (qrc ok hn)).2
      change (qhx mask sign (label (q / 12) (q % 12))).testBit (qs6 chart (q / 12)) = true ∧
        (qhx mask sign (label (q / 12) (q % 12))).testBit (qs6 chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (qli chart (qhx mask sign w)) (q / 12) (q % 12) hp hn
        ((qd6 chart _ (by omega)).trans h.1)
        ((qd6 chart _ (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1Cov_sound partition
  simpa only [List.map_map, Function.comp_def, part] using hw
def qcw {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem q83 {α : Type} (word : Nat) (cont : Nat → α) :
    qcw word cont = cont word := by cases word <;> rfl
def qcn (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => qcw w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem q5o (words : List Nat) (cont : List Nat → Bool) :
    qcn words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change qcw w (fun v => qcn ws (fun rest => cont (v :: rest))) = _
    rw [q83, ih]
def q6y (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    qcw (fuel - qkt mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        qcn (qgl mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            qcn (qbw mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                let r := q7v mask needed history.reverse stock
                qcn r.1 (fun replay =>
                  decide (r.2 + remNot ≤ boundNb) && decide (replay.length + remaining < lower) &&
                    ws.all (fun w => qiq mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)
theorem qi (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) :
    q6y target state bound = qeo target state bound := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, mask, stock, lower, goal⟩ := bound
  simp [q6y, qeo, q5o, q83, Nat.blt_eq]
def q7f (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => q6y target state bound || later) bounds
theorem q1d (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    q7f target bounds state = qe0 target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (q6y target state bound || q7f target bounds state) =
      (qeo target state bound || qe0 target bounds state)
    rw [qi, ih]
def q8o (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (qfv entry))
def quk (mask : Nat) (stock : List Nat) (fuel remNot : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (qjt stock fuel remNot token) else none
      else (previous (parent - 1)).bind (qje mask token)) (fuel + 1)) i
def q17e (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat))))
    (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 && saved.2.1 == state.2.1 &&
          if auto == 0 then saved.2.2.1 == state.2.2.1
          else match moves[auto - 1]? with
               | none => false
               | some m => saved.2.2.1 == qdb m state.2.2.1
def qe1 (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      qcw (p &&& w) (fun up =>
        qcw (n &&& w) (fun down =>
          rest up down &&
            qcw (p ^^^ up) (fun offP =>
              qcw (if directed then n else n ^^^ down) (rest offP))))) ws
theorem qiy {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem qs {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : qe1 directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n, hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      qcw (positive &&& w) (fun up =>
        qcw (negative &&& w) (fun down =>
          qe1 directed ws up down &&
            qcw (positive ^^^ up) (fun offP =>
              qcw (if directed then negative else negative ^^^ down)
                (qe1 directed ws offP))))) = false at fail
    simp only [q83, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p, n, hp, hn, agree⟩ := ih off
      have hp' := qiy hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply qiy
          simpa [mode] using hn
        refine ⟨p, n, hp'.1, hn'.1, ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p, n, hp'.1, hn', ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail
theorem q2m {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : q17v mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    qe1 directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : qe1 directed ws goal (mask ^^^ goal) = false := by
    cases h : qe1 directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, agree⟩ := qs openPair
  have pm := q85 goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => q85 goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := qhp live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode, qsn] using agree w (List.mem_toFinset.mp hw))
    simp [qsn, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w, hw, a, b⟩ := qf5 live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same
def qig (ws : List Nat) : Nat → Nat → (Nat × Nat) :=
  List.rec
    (fun p n => if Nat.beq p 0 || Nat.beq n 0 then (0, 0) else (p, n))
    (fun w _ rest p n =>
      if Nat.beq p 0 || Nat.beq n 0 then (0, 0)
      else
        qcw (p &&& w) (fun up =>
          qcw (n &&& w) (fun down =>
            let r1 := rest up down
            qcw (p ^^^ up) (fun offP =>
              let r2 := rest offP n
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))) ws
theorem q4e {ws : List Nat} {positive negative : Nat} :
    (∀ p, (qig ws positive negative).1.testBit p = true →
      ∃ n, positive.testBit p = true ∧ negative.testBit n = true ∧
        ∀ w ∈ ws, w.testBit p = true → w.testBit n = true) ∧
    (∀ n, (qig ws positive negative).2.testBit n = true →
      ∃ p, positive.testBit p = true ∧ negative.testBit n = true ∧
        ∀ w ∈ ws, w.testBit p = true → w.testBit n = true) := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    constructor
    · intro p hp
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0) else (positive, negative)).1.testBit p = true at hp
      by_cases h0 : (Nat.beq positive 0 || Nat.beq negative 0) = true
      · simp [h0] at hp
      · simp only [h0, ite_false] at hp
        simp only [Bool.or_eq_true, Nat.beq_eq, not_or] at h0
        obtain ⟨n, hn⟩ := nonempty h0.2
        exact ⟨n, hp, hn, by simp⟩
    · intro n hn
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0) else (positive, negative)).2.testBit n = true at hn
      by_cases h0 : (Nat.beq positive 0 || Nat.beq negative 0) = true
      · simp [h0] at hn
      · simp only [h0, ite_false] at hn
        simp only [Bool.or_eq_true, Nat.beq_eq, not_or] at h0
        obtain ⟨p, hp⟩ := nonempty h0.1
        exact ⟨p, hp, hn, by simp⟩
  | cons w ws ih =>
    constructor
    · intro p hp
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0)
        else qcw (positive &&& w) (fun up =>
          qcw (negative &&& w) (fun down =>
            let r1 := qig ws up down
            qcw (positive ^^^ up) (fun offP =>
              let r2 := qig ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).1.testBit p = true at hp
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, q83, Nat.testBit_or, Bool.or_eq_true] at hp
        rcases hp with h1 | h2
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).1 p h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨n, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).1 p h2
          have hpo := qiy hp'
          refine ⟨n, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hp
    · intro n hn
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0)
        else qcw (positive &&& w) (fun up =>
          qcw (negative &&& w) (fun down =>
            let r1 := qig ws up down
            qcw (positive ^^^ up) (fun offP =>
              let r2 := qig ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).2.testBit n = true at hn
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, q83, Nat.testBit_or, Bool.or_eq_true] at hn
        rcases hn with h1 | h2
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).2 n h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨p, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).2 n h2
          have hpo := qiy hp'
          refine ⟨p, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hn
theorem q3a {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 1 S) :
    ∃ h : Nat,
      (∀ i j, (∀ w ∈ S, w.testBit i = true → w.testBit j = true) →
        h.testBit i = true → h.testBit j = true) ∧
      (∀ p n, mask.testBit p = true → goal.testBit p = true →
        mask.testBit n = true → goal.testBit n = false →
        (∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false) ∨
        (h.testBit p = false ∧ h.testBit n = true)) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨h0, _, _⟩ := live
    omega
  | succ k ih =>
    rcases live with ⟨u, U, a, hu, rfl, pa, fresh, tail⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · have hu0 : u = 0 := by omega
      subst hu0
      refine ⟨a, ?_, ?_⟩
      · intro i j hall ha
        exact hall a (Finset.mem_insert_self ..) ha
      · intro p n hmp hp hmn hn
        obtain ⟨w, hw, wp, wn⟩ := qf5 tail hp hn
        rcases Finset.mem_insert.mp hw with rfl | hU
        · right
          rw [Nat.testBit_xor, hmp] at wp
          rw [Nat.testBit_xor, hmn] at wn
          constructor
          · cases hap : a.testBit p
            · rfl
            · simp [hap] at wp
          · cases han : a.testBit n
            · simp [han] at wn
            · rfl
        · exact Or.inl ⟨w, Finset.mem_insert_of_mem hU, wp, wn⟩
    · obtain ⟨h, hmono, hsep⟩ := ih tail
      refine ⟨h, ?_, ?_⟩
      · intro i j hall hi
        apply hmono i j _ hi
        intro w hw wi
        rcases Finset.mem_insert.mp hw with rfl | hU
        · have ha := hall a (Finset.mem_insert_self ..)
          have hb := hall b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
          cases op <;> simp only [qy9, Bool.false_eq_true, ite_true, ite_false,
            Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at wi ⊢
          · exact ⟨ha wi.1, hb wi.2⟩
          · exact wi.imp ha hb
        · exact hall w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU)) wi
      · intro p n hmp hp hmn hn
        rcases hsep p n hmp hp hmn hn with ⟨w, hw, wp, wn⟩ | hneg
        · rcases Finset.mem_insert.mp hw with rfl | hU
          · left
            cases op
            · by_cases ha : a.testBit n = false
              · exact ⟨a, Finset.mem_insert_self .., q17c a b p n wp wn (by simp [ha])⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q17p a b p n wp wn (by cases h' : a.testBit n <;> simp_all)⟩
            · by_cases ha : a.testBit p = true
              · exact ⟨a, Finset.mem_insert_self .., q18d a b p n wp wn ha⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q18i a b p n wp wn (by cases h' : a.testBit p <;> simp_all)⟩
          · exact Or.inl ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU), wp, wn⟩
        · exact Or.inr hneg
theorem qce {mask goal : Nat} {ws : List Nat} {k : Nat}
    (goalMask : q17v mask goal) (live : LiveWord mask goal k 1 ws.toFinset) :
    let miss := qig ws goal (mask ^^^ goal)
    qe1 true ws miss.2 miss.1 = true := by
  dsimp only
  by_contra fail
  have openPair : qe1 true ws (qig ws goal (mask ^^^ goal)).2
      (qig ws goal (mask ^^^ goal)).1 = false := by
    cases h : qe1 true ws (qig ws goal (mask ^^^ goal)).2
        (qig ws goal (mask ^^^ goal)).1 <;> simp_all
  obtain ⟨n1, p2, hn1, hp2, hfall⟩ := qs openPair
  obtain ⟨p1, hp1, hmn1, hall1⟩ := (q4e (ws := ws) (positive := goal) (negative := mask ^^^ goal)).2 n1 hn1
  obtain ⟨n2, hp2g, hmn2, hall2⟩ := (q4e (ws := ws) (positive := goal) (negative := mask ^^^ goal)).1 p2 hp2
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => q85 goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have xn1 := negInfo hmn1
  have xn2 := negInfo hmn2
  obtain ⟨h, hmono, hsep⟩ := q3a live
  have hn1_h : h.testBit n1 = true := by
    rcases hsep p1 n1 (q85 goalMask hp1) hp1 xn1.1 xn1.2 with ⟨w, hw, wp, wn⟩ | ⟨_, h1⟩
    · have := hall1 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h1
  have hp2_h : h.testBit p2 = false := by
    rcases hsep p2 n2 (q85 goalMask hp2g) hp2g xn2.1 xn2.2 with ⟨w, hw, wp, wn⟩ | ⟨h0, _⟩
    · have := hall2 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h0
  have hcont := hmono n1 p2 (fun w hw => by simpa using hfall w (List.mem_toFinset.mp hw)) hn1_h
  simp [hp2_h] at hcont
def qni (ws : List Nat) (idx p n seenP seenN : Nat) (acc : Nat × Nat) : Nat × Nat :=
  if Nat.beq p 0 || Nat.beq n 0 then acc
  else match ws with
  | [] => (acc.1 ||| seenP, acc.2 ||| seenN)
  | w :: rest =>
    qcw (p &&& w) fun p1 =>
      qcw (n &&& w) fun n1 =>
        qcw (p ^^^ p1) fun p0 =>
          qcw (n ^^^ n1) fun n0 =>
            let a1 := qni rest (idx + 1) p1 n1 seenP seenN acc
            let a2 := qni rest (idx + 1) p0 n0 seenP seenN a1
            if Nat.beq seenP 0 && Nat.beq seenN 0 then
              let bit := 1 <<< idx
              let a3 := qni rest (idx + 1) p1 n0 bit 0 a2
              qni rest (idx + 1) p0 n1 0 bit a3
            else a2
def qc (mask : Nat) (c : { rows : List Nat // rows.length = 24 })
    (fpMask fnMask : Nat) : List Nat → Nat → Nat → (List Nat → Bool) → Bool
  | [], _, _, k => k []
  | w :: rest, idx, ambig, k =>
    if fpMask.testBit idx then
      qcw (PackedRect.rectW (qli c w)) fun rw =>
        qc mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if fnMask.testBit idx then
      qcw (PackedRect.rectW (qli c (mask ^^^ w))) fun rw =>
        qc mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if ambig == 0 then false
    else
      qcw (PackedRect.rectW (qli c w)) fun rwP =>
        qcw (PackedRect.rectW (qli c (mask ^^^ w))) fun rwN =>
          qc mask c fpMask fnMask rest (idx + 1) (ambig - 1) (fun tl => k (rwP :: tl) && k (rwN :: tl))
def q7s (mask goal : Nat) (c : { rows : List Nat // rows.length = 24 }) (ws : List Nat) : Bool :=
  let u := qni ws 0 goal (mask ^^^ goal) 0 0 (0, 0)
  if !Nat.beq (u.1 &&& u.2) 0 then true
  else qc mask c u.1 u.2 ws 0 4 (fun rws => !PackedRect.avOK1Cov rws)
theorem q87 {mask : Nat} {all : List Nat} {sign : Nat → Bool} {f : Nat → Nat → Nat}
    {ws : List Nat} {idx p n seenP seenN : Nat} {acc : Nat × Nat}
    (hDrop : all.drop idx = ws)
    (hAcc : (∀ j, acc.1.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, acc.2.testBit j = true → sign (all.getD j 0) = true))
    (hAct : ∀ p' n', p.testBit p' = true → n.testBit n' = true →
      (seenP = 0 ∧ seenN = 0 →
        f p' n' ∈ ws ∧ mask.testBit p' = true ∧ mask.testBit n' = true ∧
        (qhx mask sign (f p' n')).testBit p' = true ∧
        (qhx mask sign (f p' n')).testBit n' = false) ∧
      ((seenP ≠ 0 ∨ seenN ≠ 0) →
        (∀ u ∈ ws, u.testBit p' = u.testBit n') →
        (∀ j, seenP.testBit j = true → sign (all.getD j 0) = false) ∧
        (∀ j, seenN.testBit j = true → sign (all.getD j 0) = true))) :
    (∀ j, (qni ws idx p n seenP seenN acc).1.testBit j = true → sign (all.getD j 0) = false) ∧
    (∀ j, (qni ws idx p n seenP seenN acc).2.testBit j = true → sign (all.getD j 0) = true) := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! hall
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i; simp [hall i]
  have sepNe {u : Nat} {p' n' : Nat} (hmp : mask.testBit p' = true) (hmn : mask.testBit n' = true)
      (h1 : (qhx mask sign u).testBit p' = true)
      (h2 : (qhx mask sign u).testBit n' = false)
      (heq : u.testBit p' = u.testBit n') : False := by
    cases hs : sign u <;> simp only [qhx, hs, Bool.false_eq_true, ite_false, ite_true,
      Nat.testBit_xor, hmp, hmn, heq] at h1 h2
    · exact Bool.noConfusion (h1.symm.trans h2)
    · exact Bool.noConfusion (h1.symm.trans h2)
  induction ws generalizing idx p n seenP seenN acc with
  | nil =>
    unfold qni
    by_cases h0 : (Nat.beq p 0 || Nat.beq n 0) = true
    · simp only [h0, ite_true]; exact hAcc
    · simp only [h0, Bool.false_eq_true, ite_false]
      simp only [Bool.or_eq_true, Nat.beq_eq, not_or] at h0
      obtain ⟨p', hp'⟩ := nonempty h0.1
      obtain ⟨n', hn'⟩ := nonempty h0.2
      by_cases hseen : seenP = 0 ∧ seenN = 0
      · rcases hseen with ⟨rfl, rfl⟩
        simpa using hAcc
      · have hne : seenP ≠ 0 ∨ seenN ≠ 0 := by
          by_cases hp0 : seenP = 0
          · exact Or.inr (fun hn0 => hseen ⟨hp0, hn0⟩)
          · exact Or.inl hp0
        have hok := (hAct p' n' hp' hn').2 hne (fun _ h => False.elim (List.not_mem_nil h))
        constructor
        · intro j hj
          rw [Nat.testBit_or, Bool.or_eq_true] at hj
          exact hj.elim (hAcc.1 j) (hok.1 j)
        · intro j hj
          rw [Nat.testBit_or, Bool.or_eq_true] at hj
          exact hj.elim (hAcc.2 j) (hok.2 j)
  | cons w rest ih =>
    unfold qni
    by_cases h0 : (Nat.beq p 0 || Nat.beq n 0) = true
    · simp only [h0, ite_true]; exact hAcc
    · simp only [h0, Bool.false_eq_true, ite_false, q83]
      have hidxLt : idx < all.length := by
        by_contra hge
        have : all.drop idx = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
        rw [this] at hDrop; cases hDrop
      have hwEq : all.getD idx 0 = w := by
        have hcons := List.drop_eq_getElem_cons hidxLt
        rw [hDrop] at hcons
        have := (List.cons.inj hcons).1
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt] using this.symm
      have hDrop' : all.drop (idx + 1) = rest := by
        have hcons := List.drop_eq_getElem_cons hidxLt
        rw [hDrop] at hcons
        exact (List.cons.inj hcons).2.symm
      have hA1 : (∀ j, (qni rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (qni rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).2.testBit j = true →
            sign (all.getD j 0) = true) := by
        apply ih hDrop' hAcc
        intro p' n' hp' hn'
        rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
        have ha := hAct p' n' hp'.1 hn'.1
        constructor
        · intro hsz
          obtain ⟨hmem, hmp, hmn, h1, h2⟩ := ha.1 hsz
          rcases List.mem_cons.mp hmem with heq | hrest
          · rw [heq] at h1 h2
            exact False.elim (sepNe hmp hmn h1 h2 (hp'.2.trans hn'.2.symm))
          · exact ⟨hrest, hmp, hmn, h1, h2⟩
        · intro hne hall
          apply ha.2 hne
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hrest
          · exact hp'.2.trans hn'.2.symm
          · exact hall u hrest
      have hA2 : (∀ j, (qni rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (qni rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (qni rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (qni rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).2.testBit j = true →
            sign (all.getD j 0) = true) := by
        apply ih hDrop' hA1
        intro p' n' hp' hn'
        have hp0 := qiy hp'
        have hn0 := qiy hn'
        have ha := hAct p' n' hp0.1 hn0.1
        constructor
        · intro hsz
          obtain ⟨hmem, hmp, hmn, h1, h2⟩ := ha.1 hsz
          rcases List.mem_cons.mp hmem with heq | hrest
          · rw [heq] at h1 h2
            exact False.elim (sepNe hmp hmn h1 h2 (hp0.2.trans hn0.2.symm))
          · exact ⟨hrest, hmp, hmn, h1, h2⟩
        · intro hne hall
          apply ha.2 hne
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hrest
          · exact hp0.2.trans hn0.2.symm
          · exact hall u hrest
      by_cases hsz : (Nat.beq seenP 0 && Nat.beq seenN 0) = true
      · simp only [hsz, ite_true]
        simp only [Bool.and_eq_true, Nat.beq_eq] at hsz
        have bitTest (j : Nat) : (1 <<< idx).testBit j = true → j = idx := by
          intro h
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h
          exact (decide_eq_true_eq.mp h).symm
        have hA3 := ih hDrop' hA2 (p := p &&& w) (n := n ^^^ (n &&& w)) (seenP := 1 <<< idx) (seenN := 0) (by
          intro p' n' hp' hn'
          rw [Nat.testBit_and, Bool.and_eq_true] at hp'
          have hn0 := qiy hn'
          obtain ⟨hmem, hmp, hmn, h1, h2⟩ := (hAct p' n' hp'.1 hn0.1).1 hsz
          constructor
          · intro hc
            have : (1 <<< idx) ≠ 0 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos idx |>.ne'
            exact False.elim (this hc.1)
          · intro _ hall
            have hfw : f p' n' = w := by
              rcases List.mem_cons.mp hmem with heq | hrest
              · exact heq
              · exact False.elim (sepNe hmp hmn h1 h2 (hall _ hrest))
            rw [hfw] at h1
            have hsw : sign w = false := by
              cases hs : sign w with
              | false => rfl
              | true =>
                simp only [qhx, hs, ite_true, Nat.testBit_xor, hmp, hp'.2] at h1
                simp at h1
            exact ⟨fun j hj => by rw [bitTest j hj, hwEq]; exact hsw, fun j hj => by simp at hj⟩)
        apply ih hDrop' hA3
        intro p' n' hp' hn'
        have hp0 := qiy hp'
        rw [Nat.testBit_and, Bool.and_eq_true] at hn'
        obtain ⟨hmem, hmp, hmn, h1, h2⟩ := (hAct p' n' hp0.1 hn'.1).1 hsz
        constructor
        · intro hc
          have : (1 <<< idx) ≠ 0 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos idx |>.ne'
          exact False.elim (this hc.2)
        · intro _ hall
          have hfw : f p' n' = w := by
            rcases List.mem_cons.mp hmem with heq | hrest
            · exact heq
            · exact False.elim (sepNe hmp hmn h1 h2 (hall _ hrest))
          rw [hfw] at h1
          have hsw : sign w = true := by
            cases hs : sign w with
            | true => rfl
            | false =>
              simp only [qhx, hs, Bool.false_eq_true, ite_false] at h1
              rw [hp0.2] at h1; simp at h1
          exact ⟨fun j hj => by simp at hj, fun j hj => by rw [bitTest j hj, hwEq]; exact hsw⟩
      · simp only [hsz, ite_false]
        exact hA2
theorem q0 {mask : Nat} {c : { rows : List Nat // rows.length = 24 }}
    {all xs : List Nat} {idx fpMask fnMask ambig : Nat} {sign : Nat → Bool} {k : List Nat → Bool}
    (hDrop : all.drop idx = xs)
    (hMask : (∀ j, fpMask.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, fnMask.testBit j = true → sign (all.getD j 0) = true))
    (hok : qc mask c fpMask fnMask xs idx ambig k = true) :
    k (xs.map (fun w => PackedRect.rectW (qli c (qhx mask sign w)))) = true := by
  induction xs generalizing idx ambig k with
  | nil => exact hok
  | cons w rest ih =>
    have hidxLt : idx < all.length := by
      by_contra hge
      have : all.drop idx = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
      rw [this] at hDrop; cases hDrop
    have hwEq : all.getD idx 0 = w := by
      have hcons := List.drop_eq_getElem_cons hidxLt
      rw [hDrop] at hcons
      have := (List.cons.inj hcons).1
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt] using this.symm
    have hDrop' : all.drop (idx + 1) = rest := by
      have hcons := List.drop_eq_getElem_cons hidxLt
      rw [hDrop] at hcons
      exact (List.cons.inj hcons).2.symm
    unfold qc at hok
    cases hfp : fpMask.testBit idx
    · cases hfn : fnMask.testBit idx
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false] at hok
        cases ambig with
        | zero => simp at hok
        | succ ambig =>
          simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false, q83] at hok
          have r := ih hDrop' hok
          rcases Bool.and_eq_true_iff.mp r with ⟨rP, rN⟩
          cases hs : sign w
          · simpa [qhx, hs] using rP
          · simpa [qhx, hs] using rN
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false, ite_true, q83] at hok
        have hs : sign w = true := by rw [← hwEq]; exact hMask.2 idx hfn
        simpa [qhx, hs] using ih hDrop' hok
    · simp only [hfp, ite_true, q83] at hok
      have hs : sign w = false := by rw [← hwEq]; exact hMask.1 idx hfp
      simpa [qhx, hs] using ih hDrop' hok
theorem q9c {mask goal fuel : Nat} {c : { rows : List Nat // rows.length = 24 }} {ws : List Nat}
    (goalMask : q17v mask goal) (ok : qxz mask goal c) (tight : ws.length = fuel)
    (viable : qhq mask goal (fuel, 1, ws, [])) :
    q7s mask goal c ws = false := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qf1 live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 1 ≤ k + 1 at card
  have hk : ws.toFinset.card + 1 = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  obtain ⟨sign, skw⟩ := q2p live hk
  have rectTrue := q1 ok nd skw
  obtain ⟨f, hf, _⟩ := skw
  apply Bool.eq_false_iff.mpr
  intro hbad
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => q85 goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have hU := q87 (all := ws) (sign := sign) (f := f) (ws := ws) (idx := 0)
    (p := goal) (n := mask ^^^ goal) (seenP := 0) (seenN := 0) (acc := (0, 0))
    (by simp) ⟨fun j h => by simp at h, fun j h => by simp at h⟩ (fun p' n' hp' hn' => by
      have pm := q85 goalMask hp'
      have nm := negInfo hn'
      have fspec := hf p' n' pm hp' nm.1 nm.2
      exact ⟨fun _ => ⟨List.mem_toFinset.mp fspec.1, pm, nm.1, fspec.2.1, fspec.2.2⟩,
        fun hne _ => False.elim (hne.elim (fun h => h rfl) (fun h => h rfl))⟩)
  unfold q7s at hbad
  dsimp only at hbad
  by_cases hcon : (Nat.beq ((qni ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
      (qni ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0) = false
  · have hne : ((qni ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (qni ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) ≠ 0 := by
      intro hz; simp [hz] at hcon
    have hex : ∃ j, ((qni ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (qni ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2).testBit j = true := by
      by_contra! hall
      apply hne; apply Nat.eq_of_testBit_eq; intro i; simp [hall i]
    obtain ⟨j, hj⟩ := hex
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact Bool.noConfusion ((hU.1 j hj.1).symm.trans (hU.2 j hj.2))
  · have hzt : Nat.beq ((qni ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (qni ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0 = true := by
      cases h : Nat.beq _ 0 <;> simp_all
    simp only [hzt, Bool.not_true, Bool.false_eq_true, ite_false] at hbad
    have contra := q0 (all := ws) (idx := 0) (by simp) hU hbad
    simp [rectTrue] at contra
def qb8 (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      qcw tag.1 (fun up => qcw tag.2 (fun down =>
        next (fun tail => k ((up, down) :: tail))))) tags) use
theorem q71 (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    qb8 tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a, b⟩ := tag
    change qcw a (fun up => qcw b (fun down =>
      qb8 rest (fun tail => use ((up, down) :: tail)))) = _
    simp only [q83, ih]
def q1s (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2
def qdl (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))
def qam (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0, 0, 0))
    (fun tag _ more k =>
      qcw (q1s directed full tag) (fun column =>
        more (fun acc =>
          qcw (acc.1 ||| column) (fun once =>
            qcw (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              qcw (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once, twice, thrice)))))))
    tags) use
theorem q73 (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : qam directed full tags use =
    use (tags.foldr (fun tag acc => qdl acc (q1s directed full tag)) (0, 0, 0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change qcw (q1s directed full tag) (fun column =>
      qam directed full tags (fun acc =>
        qcw (acc.1 ||| column) (fun once =>
          qcw (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            qcw (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once, twice, thrice)))))) = _
    simp only [q83, ih]
    rfl
def qiw (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      qcw (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset + shift))) 8) value 0
def qbi (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else q1s directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else q1s directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  qcw ((rest ||| q1s directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [q180 sample.1 18 (qiw missing)])
def q9z (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)
theorem qf6 {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : q17v mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : q9z mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code, _, check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := qhp live ((q85 masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, qsn] using pair)
    simp [qsn, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word, mem, on, off⟩ := qf5 live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode, on, off] at pair
def qu3 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           !qe1 true ws goal (mask ^^^ goal) ||
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (qli c)))
            else false)
         else
           !qe1 false ws goal (mask ^^^ goal) ||
           cut state ||
           (if remNot == 1 then
              (let miss := qig ws goal (mask ^^^ goal)
               !qe1 true ws miss.2 miss.1) ||
              (if ws.length == fuel then
                 chart.any (fun c => q7s mask goal c ws)
               else false)
            else false))))
def qcf (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (qli c)))
            else false) ||
           !qe1 true ws goal (mask ^^^ goal)
         else
           cut state ||
           (if remNot == 1 then
              (if ws.length == fuel then
                 chart.any (fun c => q7s mask goal c ws)
               else false) ||
              (let miss := qig ws goal (mask ^^^ goal)
               !qe1 true ws miss.2 miss.1)
            else false) ||
           !qe1 false ws goal (mask ^^^ goal))))
theorem q40 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    qcf mask goal chart cut state = qu3 mask goal chart cut state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  unfold qcf qu3
  dsimp only
  congr 1; congr 1; congr 1
  cases remNot with
  | zero =>
    simp only [beq_self_eq_true, ite_true]
    cases qe1 true ws goal (mask ^^^ goal) <;> cases cut (fuel, 0, ws, history) <;> simp
  | succ r =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false]
    cases r with
    | zero =>
      simp only [beq_self_eq_true, ite_true]
      cases qe1 false ws goal (mask ^^^ goal) <;> cases cut (fuel, 1, ws, history) <;>
        cases (if ws.length == fuel then chart.any (fun c => q7s mask goal c ws) else false) <;>
        cases qe1 true ws (qig ws goal (mask ^^^ goal)).2 (qig ws goal (mask ^^^ goal)).1 <;> simp
    | succ r =>
      cases qe1 false ws goal (mask ^^^ goal) <;> cases cut (fuel, r + 2, ws, history) <;> simp
def qe8 (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1
def qj7 (n fuel remNot token : Nat) : Bool :=
  let op := token / 4 % 3
  let nextRem := if op == 2 then remNot - 1 else remNot
  qe8 n op (token % 4) + nextRem > (fuel - 1) + 1
def q134 (ws : List Nat) (op keep x y : Nat) : List Nat :=
  qo2 (op == 2 || keep.testBit 1) y (qo2 (keep.testBit 0) x ws)
def qgj (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x
def q7u (mask : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (a b op keep x y out : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, remNot, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    let nextRem := if op == 2 then remNot - 1 else remNot
    some (fuel - 1, nextRem, qi0 out (q134 ws op keep x y), (out, x, y) :: history)
theorem q3l {mask a b op keep : Nat} {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.2.1.getD a 0
    let y := state.2.2.1.getD b 0
    q7u mask state a b op keep x y (qgj mask op x y) =
      qje mask (qk3 a b op keep) state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨keepEq, opEq, aEq, bEq⟩ := q7l (a := a) hb hop hk
  simp only [qje, keepEq, opEq, aEq, bEq]
  rfl
def qg7 (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, q180 positive width i, q180 negative width i) :: next (i + 1)) stock) 0
def qij (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token
def qih (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank
def qei (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank
def qhr (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4 * 3 * 64)) (0, 0, 0)
  let y := bank.getD (token / (4 * 3) % 64) (0, 0, 0)
  let tag := (qgj mask op x.1 y.1, qgj full op x.2.1 y.2.1, qgj full op x.2.2 y.2.2)
  qei tag (qih (op == 2 || keep.testBit 1) y.1 (qih (keep.testBit 0) x.1 bank))
def qdn (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then qij root token
      else qhr mask (qrq width) token (previous (parent - 1))) (fuel + 1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags
def qew (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& qrq 512) ||| (tail <<< 512)) ws
def qe7 (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n
def qi9 (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512 * a)) ||| (if right then 0 else 1 <<< (512 * b))
def qbd (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    qcw code (fun code =>
      qcw (code &&& 511) (fun p =>
        qcw (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))
theorem qge {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (qew ws).testBit (512 * i + row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& qrq 512) ||| (qew ws <<< 512)).testBit (512 * i + row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [qrq, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512 * i.succ + row := by omega
      have offset : 512 * i.succ + row - 512 = 512 * i + row := by omega
      have past : ¬ 512 * i.succ + row < 512 := by omega
      simp [crossed, offset, qrq, Nat.testBit_two_pow_sub_one, past, ih hi]
theorem qg5 {length i : Nat} (inside : i < length) :
    (qe7 length).testBit (512 * i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (qe7 length <<< 512)).testBit (512 * i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512 * i.succ := by omega
      have offset : 512 * i.succ - 512 = 512 * i := by omega
      simp [crossed, offset, ih hi]
def q30 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat))
    (tags : List (Nat × Nat)) : Bool :=
  let (fuel, remNot, ws, _) := state
  let n := ws.length
  (n ≤ 64) && (remNot != 0 || !ws.contains goal) &&
  qcw (qew ws) (fun packed =>
    qcw (qe7 n) (fun marks =>
      qb8 tags (fun tags =>
    qcw (qrq sample.2) (fun full =>
      qam false full tags (fun normal =>
        qam true full tags (fun tight =>
          let visit := fun a b op retains =>
            qcw (ws.getD a 0) (fun x =>
              qcw (ws.getD b 0) (fun y =>
                qcw (qgj mask op x y) (fun out =>
                  if out == 0 || out == mask || ws.contains out then true else
                    let xs := tags.getD a (0, 0)
                    let ys := tags.getD b (0, 0)
                    qcw (qgj full op xs.1 ys.1) (fun up =>
                      qcw (qgj full op xs.2 ys.2) (fun down =>
                        let nextRem := if op == 2 then remNot - 1 else remNot
                        let directed := nextRem == 0
                        qmz 0 retains (fun keep =>
                          let token := qk3 a b op keep
                          if qj7 n fuel remNot token then true else
                            let pairs := qbi sample full normal tight xs ys (up, down) directed op keep
                            let erased := qi9 a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                            if qbd mask goal packed marks erased out directed pairs then true
                            else match q7u mask state a b op keep x y out with
                            | none => true
                            | some (cfuel, crem, cws, chist) => qcn cws (fun forced =>
                              let child := (cfuel, crem, forced, chist)
                              reference token child || qcf mask goal chart cut child)))))))
          if remNot == 0 then
            let binRet := if n > fuel then 1 else if n == fuel then 3 else 4
            qmz 0 n (fun a =>
              qmz (a + 1) (n - (a + 1)) (fun b =>
                qmz 0 2 (fun op => visit a b op binRet)))
          else
            let r := remNot - 1
            let unRet := if n + r > fuel then 0 else if n + r == fuel then 1 else 2
            let binRet := if n + r > fuel then 0 else if n + r == fuel then 1 else if n + r + 1 == fuel then 3 else 4
            qmz 0 n (fun a =>
              visit a a 2 unRet && qmz (a + 1) (n - (a + 1)) (fun b =>
                qmz 0 2 (fun op => visit a b op binRet)))))))))
def qi7 (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem q8g {mask : Nat} {ws : List Nat} (ok : qi7 mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, q17v mask w := by
  simp only [qi7, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
def qd4 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat))))
    (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, remNot, ws, history) => qcn ws (fun forced =>
      qi7 mask forced && q30 mask goal chart cut
        (q17e count states moves links (i + 1)) (fuel, remNot, forced, history) sample (tags i))
def qbr (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel remNot : Nat) : Bool :=
  qmz 0 (2 ^ stock.length) fun token =>
    let state := qjt stock fuel remNot token
    !q8o witnesses state.2.2.1 || qu3 mask goal chart cut state || reference token state
theorem qdo {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q17v mask goal) (chartOK : ∀ c, chart = some c → qxz mask goal c)
    (viable : qhq mask goal state) (noCut : cut state = false) :
    qu3 mask goal chart cut state = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  have ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qf1 live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + remNot ≤ k + 1 at card
  have fit : ¬ ws.length + remNot > fuel + 1 := by omega
  cases remNot with
  | zero =>
    have fit0 : ¬ ws.length > fuel + 1 := by omega
    by_cases hz : fuel = 0
    · have kz : k = 0 := by omega
      subst k
      obtain ⟨_, eq, _⟩ := live
      have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
      simp [qu3, fit0, hm]
    · have dir := q2m (directed := true) masked live (fun _ => rfl)
      by_cases tight : ws.length = fuel + 1
      · have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (qli c))) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qhq mask goal (fuel, 0, ws, []) := viable
            have ok := qia (chartOK c opt) tight vt
            simp [ok]
        simp [qu3, fit0, hz, tight, dir, noCut, noChart]
      · simp [qu3, fit0, hz, tight, dir, noCut]
  | succ rem =>
    have hpos : fuel ≠ 0 := by
      intro hz; subst hz
      have kz : k = 0 := by omega
      subst k
      obtain ⟨h0, _, _⟩ := live
      exact Nat.succ_ne_zero rem h0
    have hne0 : (rem + 1 == 0) = false := by simp
    have hne0' : (rem + 1 != 0) = true := by simp
    have sep := q2m (directed := false) masked live (by simp)
    cases rem with
    | zero =>
      have ch1 := qce masked live
      by_cases tight : ws.length = fuel
      · have noChart : chart.any (fun c => q7s mask goal c ws) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qhq mask goal (fuel, 1, ws, []) := viable
            have ok := q9c masked (chartOK c opt) tight vt
            simp [ok]
        simp [qu3, fit, hpos, tight, sep, ch1, noCut, noChart]
      · simp [qu3, fit, hpos, tight, sep, ch1, noCut]
    | succ rem =>
      simp [qu3, fit, hpos, sep, noCut]
theorem q4f (w : Nat) (ws : List Nat) :
    (qi0 w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: qi0 w ws).length = _
    split <;> simp [ih]
theorem qbb (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (qo2 keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [qo2]
theorem qdf {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qje mask token state = some child)
    (wide : qj7 state.2.2.1.length state.1 state.2.1 token = true) :
    child.2.2.1.length + child.2.1 > child.1 + 1 := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := qo2 b y (qo2 a x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then remNot == 0 || i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qi0 z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qi0 z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  rw [← eq]
  change (qi0 z rest).length + nextRem > fuel - 1 + 1
  rw [q4f]
  have h1 := qbb a x ws
  have h2 := qbb b y (qo2 a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 + nextRem > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
theorem qik {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ qo2 keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [qo2, nd.mem_erase_iff, and_comm] using h
  · simpa [qo2] using h
theorem qda {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (qo2 keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd
theorem qe {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : qbd mask goal (qew ws) (qe7 ws.length)
      (qi9 a b left right) out directed pairs = true) :
    q9z mask goal directed
      (out :: qo2 right (ws.getD b 0) (qo2 left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code, mem, verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code, mem, ?_⟩
  simp only [q83, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp, hn⟩, neg⟩, List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := qik (qda nd left (ws.getD a 0)) later
  have leftMem := qik nd rightMem.1
  obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (qi9 a b left right).testBit (512 * i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512 * j)).testBit (512 * i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512 * j ≠ 512 * i by omega]
    simp [qi9, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := qe7 ws.length
  let signal := qew ws
  have mark : marks.testBit (512 * i) = true := qg5 inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512 * i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, qge inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512 * i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ qi9 a b left right)).testBit (512 * i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px, nx, pt, nt, Nat.testBit_and, Nat.testBit_xor, mark, omitted, p, n] at h ⊢
theorem qdk {mask goal a b op keep out : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q17v mask goal) (viable : qhq mask goal child)
    (parent : state.2.2.1.Nodup) (eval : q7u mask state a b op keep
      (state.2.2.1.getD a 0) (state.2.2.1.getD b 0) out = some child) (pairs : List Nat) :
    qbd mask goal (qew state.2.2.1) (qe7 state.2.2.1.length)
      (qi9 a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      ((if op == 2 then state.2.1 - 1 else state.2.1) == 0) pairs = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := qe parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := q134 ws op keep x y
  let nextRem := if op == 2 then remNot - 1 else remNot
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qi0 out bank, (out, x, y) :: history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h, h'] at eval
  have eq : (fuel - 1, nextRem, qi0 out bank, (out, x, y) :: history) = child := by simpa [h, h'] using eval
  subst child
  obtain ⟨nd, k, cap, live⟩ := viable
  have same : (out :: bank).toFinset = (qi0 out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, qc4]
  have openBank := qf6 (pairs := pairs) (directed := nextRem == 0) masked
    (show LiveWord mask goal k nextRem (out :: bank).toFinset by rwa [same])
    (fun h0 => beq_iff_eq.mp h0)
  exact Bool.noConfusion (closed.symm.trans openBank)
theorem qj5 {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {ref : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : q30 mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : qje mask (qk3 a b op keep) state = some child)
    (masked : q17v mask goal) (viable : qhq mask goal child) (nd : state.2.2.1.Nodup)
    (openChild : qu3 mask goal chart cut child = false) :
    ref (qk3 a b op keep) child = true := by
  have narrow : qj7 state.2.2.1.length state.1 state.2.1 (qk3 a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := qdf eval h
    obtain ⟨f, rn, w, path⟩ := child
    simp [qu3, tooMany] at openChild
  have openChild' : qcf mask goal chart cut child = false := by
    rwa [q40]
  have fuelPos : 0 < state.1 := by
    obtain ⟨f, rn, w, h⟩ := state
    change 0 < f
    by_contra hf
    have hf0 : f = 0 := by omega
    simp [qje, hf0] at eval
  obtain ⟨fuel, remNot, ws, history⟩ := state
  dsimp only at ha legal eval nd narrow fuelPos
  have notStale : ∀ {x y out : Nat},
      q7u mask (fuel, remNot, ws, history) a b op keep x y out = some child →
      (out == 0 || out == mask || ws.contains out) = false := by
    intro x y out hd
    by_contra hst
    have hst' : (out == 0 || out == mask || ws.contains out) = true := by
      cases h : (out == 0 || out == mask || ws.contains out) <;> simp_all
    unfold q7u at hd
    simp only [q7u] at *
    simp at hd
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hst'
    rcases hst' with (h | h) | h <;> simp_all
  have tbSmall : (0 : Nat).testBit 0 = false ∧ (0 : Nat).testBit 1 = false ∧
      (1 : Nat).testBit 0 = true ∧ (1 : Nat).testBit 1 = false ∧
      (2 : Nat).testBit 0 = false ∧ (2 : Nat).testBit 1 = true ∧
      (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
  simp only [q30, q71, q83, q73,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have body := checked.2
  cases remNot with
  | zero =>
    simp only [beq_self_eq_true, ite_true] at body
    rcases legal with ⟨_, _, hne, _⟩ | ⟨ab, hb, hop, hk⟩
    · exact False.elim (hne rfl)
    · have fields := q3l (mask := mask) (state := (fuel, 0, ws, history))
        (a := a) (b := b) (op := op) (keep := keep) (by omega) (by omega) hk
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qe8 ws.length op keep ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := q7l (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qe8 ws.length op keep ≤ fuel - 1 + 1 := by
          simpa [qj7, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length > fuel then 1 else if ws.length == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qe8, hop2, Bool.false_or] at hfit
        have hlen : 2 ≤ ws.length := by omega
        split
        · have : keep = 0 := by
            rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
              simp [tbSmall] at hfit <;> omega
          omega
        · split
          · have hwf : ws.length = fuel := beq_iff_eq.mp ‹_›
            have : keep < 3 := by
              rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
                simp [tbSmall] at hfit <;> omega
            exact this
          · exact hk
      have atA := qdr body (i := a) (Nat.zero_le _) (by simpa using ha)
      have atB := qdr atA (i := b) (by omega) (by omega)
      have atOp := qdr atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qdr atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qdk (state := (fuel, 0, ws, history)) masked viable nd direct
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q5o, early, openChild', Bool.or_false] using atKeep
  | succ rem =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false] at body
    have atA := qdr body (i := a) (Nat.zero_le _) (by simpa using ha)
    rcases Bool.and_eq_true_iff.mp atA with ⟨unary, binary⟩
    rcases legal with ⟨rfl, rfl, _, hk⟩ | ⟨ab, hb, hop, hk⟩
    · have fields := q3l (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := a) (op := 2) (keep := keep) (by omega) (by decide) (by omega)
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qe8 ws.length 2 keep + rem ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := q7l (a := a) (by omega : a < 64) (by decide : 2 < 3) (by omega : keep < 4)
        have h : qe8 ws.length 2 keep + rem ≤ fuel - 1 + 1 := by
          simpa [qj7, ke, oe] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0 else if ws.length + (rem + 1 - 1) == fuel then 1 else 2) := by
        simp only [qe8, beq_self_eq_true, Bool.true_or, ite_true, Nat.sub_zero] at hfit
        have hlen : 1 ≤ ws.length := by omega
        have hsub : rem + 1 - 1 = rem := by omega
        rw [hsub]
        split
        · rcases (show keep = 0 ∨ keep = 1 by omega) with rfl | rfl <;> simp [tbSmall] at hfit <;> omega
        · split
          · have hwf : ws.length + rem = fuel := beq_iff_eq.mp ‹_›
            rcases (show keep = 0 ∨ keep = 1 by omega) with rfl | rfl <;> simp [tbSmall] at hfit <;> omega
          · exact hk
      simp only [nst, Bool.false_eq_true, ite_false] at unary
      have atKeep := qdr unary (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qdk (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q5o, early, openChild', Bool.or_false] using atKeep
    · have fields := q3l (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := b) (op := op) (keep := keep) (by omega) (by omega) hk
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qe8 ws.length op keep + (rem + 1) ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := q7l (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qe8 ws.length op keep + (rem + 1) ≤ fuel - 1 + 1 := by
          simpa [qj7, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0
          else if ws.length + (rem + 1 - 1) == fuel then 1
          else if ws.length + (rem + 1 - 1) + 1 == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qe8, hop2, Bool.false_or] at hfit
        have hlen : 2 ≤ ws.length := by omega
        have hsub : rem + 1 - 1 = rem := by omega
        rw [hsub]
        split
        · rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
            simp [tbSmall] at hfit <;> omega
        · split
          · have hwf : ws.length + rem = fuel := beq_iff_eq.mp ‹_›
            rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
              simp [tbSmall] at hfit <;> omega
          · split
            · have hwf : ws.length + rem + 1 = fuel := beq_iff_eq.mp ‹_›
              rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
                simp [tbSmall] at hfit <;> omega
            · exact hk
      have atB := qdr binary (i := b) (by omega) (by omega)
      have atOp := qdr atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qdr atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qdk (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q5o, early, openChild', Bool.or_false] using atKeep
theorem q88 {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qje mask token state = some child)
    (masked : ∀ w ∈ state.2.2.1, q17v mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.2.1, q17v mask w := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := qo2 (op == 2 || keep.testBit 1) y (qo2 (keep.testBit 0) x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qi0 z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qi0 z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega, ?_⟩
  have read (i : Nat) : q8x mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : q17v mask z := by
    apply qj8 masked
    unfold z
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inl rfl⟩
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inr rfl⟩
    · exact Or.inl ⟨x, read _, rfl⟩
  intro w hw
  rcases qc4.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply qj4 (keep.testBit 0) x ws w
    exact qj4 (op == 2 || keep.testBit 1) y _ w other
def qja (mask goal : Nat) (width : Nat)
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, q171 mask goal select ∧
      ∀ w, q17v mask w → q123 m w = q10c select w
def qp4 (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) :
    Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray
def qd {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& qrq width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q123 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q123 move mask = mask ∧ q123 move goal = goal
def q4g {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& qrq width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q123 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q123 move mask = mask ∧ q123 move goal = goal)
theorem q1g {width : Nat} {mask goal : Nat}
    {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : q4g mask goal entry = true) : qd mask goal entry := by
  rcases entry with ⟨move, select, inverse⟩
  unfold qd
  exact of_decide_eq_true ok
theorem q6u {width : Nat} {mask goal : Nat}
    {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (q4g mask goal) = true) :
    qja mask goal width (qp4 cert) := by
  intro i m get
  simp only [qp4, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move, select, inverse⟩
    obtain ⟨left, right, bm, gm, basis, mm, mg⟩ :=
      q1g (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, q7j left right bm gm basis mm mg⟩
theorem ql5 {mask goal : Nat} {width count : Nat}
    {states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : q17v (qrq width) mask)
    (valid : qja mask goal width moves)
    (masked : ∀ w ∈ state.2.2.1, q17v mask w)
    (ok : q17e count states moves links parent token state = true)
    {k : Nat} (live : LiveWord mask goal k state.2.1 state.2.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧ saved.2.1 = state.2.1 ∧
      LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  unfold q17e at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      obtain ⟨⟨hf, hr⟩, last⟩ := finish
      refine ⟨destination, saved, hd, eq, hf, hr, ?_⟩
      rw [hr]
      split at last
      · have same : saved.2.2.1 = state.2.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select, auto, agree⟩ := valid _ _ hm
          have same : saved.2.2.1 = qdb m state.2.2.1 := beq_iff_eq.mp last
          rw [same, qhy (fun w hw => agree w (masked w hw))]
          exact q70 auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
theorem qgv {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : q17v (qrq width) mask)
    (goalMask : q17v mask goal)
    (chartOK : ∀ c, chart = some c → qxz mask goal c)
    (cutSound : ∀ s, qhq mask goal s → cut s = false)
    (autos : qja mask goal width moves)
    (verified : qmz 0 count (qd4 mask goal chart cut count
      (quk mask stock fuel remInit forest) moves links sample tags) = true) :
    ∀ cap i saved, i < count → quk mask stock fuel remInit forest i = some saved →
      saved.1 = cap → ∀ k, k ≤ cap → ¬LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k kBound live
    rcases s with ⟨remaining, remNot, words, history⟩
    let s : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, remNot, words, history)
    let states := quk mask stock fuel remInit forest
    change states i = some s at stateEq
    have checked := qdr verified (Nat.zero_le i) (by simpa using iBound)
    change qd4 mask goal chart cut count states moves links sample tags i = true at checked
    simp only [qd4, stateEq, q5o, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := q8g checked.1
    have ok := checked.2
    have viable : qhq mask goal s := ⟨nd, k, sFuel ▸ kBound, live⟩
    have scanned := ok
    simp only [q30, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases qf2 wide viable with ⟨hr0, hit⟩ | ⟨child, possible, cv⟩
    · change remNot = 0 at hr0
      have hmem : words.contains goal = true := List.contains_iff_mem.mpr hit
      change (remNot != 0 || !words.contains goal) = true at absent
      rw [hr0, hmem] at absent
      simp at absent
    obtain ⟨a, b, op, keep, ha, legal, eval⟩ := possible
    have r := qj5 ok ha legal eval goalMask cv nd (qdo goalMask chartOK cv (cutSound _ cv))
    have ⟨less, cm⟩ := q88 eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, _, tail⟩ :=
      ql5 maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' fits tail
theorem qh3 {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q17v (qrq width) mask)
    (goalMask : q17v mask goal)
    (chartOK : ∀ c, chart = some c → qxz mask goal c)
    (autos : qja mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q17v mask w) (stockNd : stock.Nodup)
    (known : q17d bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qbr mask goal chart (q7f goal bounds) witnesses
      (q17e count (quk mask stock fuel remInit forest) moves links 0)
      stock fuel remInit = true)
    (nodeCheck : qmz 0 count (qd4 mask goal chart (q7f goal bounds)
      count (quk mask stock fuel remInit forest) moves links sample tags) = true)
    {k : Nat} {S : Finset Nat} (hk : k ≤ fuel) (sub : ∀ w ∈ S, w ∈ stock)
    (ess : ∀ entry ∈ witnesses, qfv entry ∈ S)
    (live : LiveWord mask goal k remInit S) : False := by
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token, tokenBound, eq⟩ := qm0 stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := qjt stock fuel remInit token
  have eq' : state.2.2.1.toFinset = S := eq
  have v : qhq mask goal state := ⟨(q6x stock token).nodup stockNd, k, hk, by rwa [eq']⟩
  have cutOpen (s : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (h : qhq mask goal s) :
      q7f goal bounds s = false := by
    rw [q1d]
    exact qk known submasks h
  have openRoot := qdo goalMask chartOK v (cutOpen _ v)
  have allowed : q8o witnesses state.2.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact ess entry mem
  have checked := qdr rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!q8o witnesses state.2.2.1 || qu3 mask goal chart (q7f goal bounds) state ||
    q17e count (quk mask stock fuel remInit forest) moves links 0 token state) = true at checked
  simp only [allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := qgv maskBounds goalMask chartOK cutOpen autos nodeCheck
  have still : LiveWord mask goal k remInit state.2.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.2.1, q17v mask w := by
    intro w hw
    exact stockMasked _ ((q6x stock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, _, plan⟩ := ql5 maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k hk plan
theorem qfe {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q17v (qrq width) mask)
    (goalMask : q17v mask goal) (proper : qip mask goal)
    (chartOK : ∀ c, chart = some c → qxz mask goal c)
    (autos : qja mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q17v mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (q80 mask goal stock) = true)
    (known : q17d bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qbr mask goal chart (q7f goal bounds) witnesses
      (q17e count (quk mask stock fuel 0 forest) moves links 0)
      stock fuel 0 = true)
    (nodeCheck : qmz 0 count (qd4 mask goal chart (q7f goal bounds)
      count (quk mask stock fuel 0 forest) moves links sample tags) = true) :
    q179 0 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q35 stockMasked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  exact qh3 maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
    (by omega) sub (fun e he => q2 (List.all_eq_true.mp essential e he) sub live) live
theorem qhl {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q17v (qrq width) mask)
    (goalMask : q17v mask goal) (proper : qip mask goal)
    (chartOK : ∀ c, chart = some c → qxz mask goal c)
    (autos : qja mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q17v mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (qj6 mask goal stock) = true)
    (mono : q179 0 mask stock goal (fuel + 1))
    (known : q17d bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qbr mask goal chart (q7f goal bounds) witnesses
      (q17e count (quk mask stock fuel 1 forest) moves links 0)
      stock fuel 1 = true)
    (nodeCheck : qmz 0 count (qd4 mask goal chart (q7f goal bounds)
      count (quk mask stock fuel 1 forest) moves links sample tags) = true) :
    q179 1 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q35 stockMasked build hit proper
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · have pf : ¬qil mask goal := by
      unfold qil; rw [goalMask]; exact fun h => h.elim proper.1 proper.2
    have sm : mask &&& mask = mask := by simp
    obtain ⟨n, hn, built⟩ := qfa live mask sm pf
    have starts : ∀ w ∈ q8r mask S, q8x mask stock w := by
      intro w hw
      simp only [q8r, qet, Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [stockMasked _ (sub _ hx)]
        exact Or.inr (Or.inr (sub _ hx))
    obtain ⟨ys, len, built', out⟩ := q4y built starts
    rw [goalMask] at out
    have lo := mono ys built' out
    omega
  · exact qh3 maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
      (by omega) sub (fun e he => q19 (List.all_eq_true.mp essential e he) sub live) live
def q8l (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := q180 index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let code := q180 data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid + 1) hi
      else none) trials) offset (offset + size)
def q4x (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices
theorem q8 {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, q17v mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
theorem q1l {ws : List Nat}
    (h : (ws.dedup.length == ws.length) = true) : ws.Nodup :=
  List.nodup_iff_length_dedup_eq.mpr (beq_iff_eq.mp h)
theorem q6v {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => qiq oldMask old (rename w)) = true) :
    ∀ w ∈ new, q8x oldMask old (rename w) := by
  intro w hw
  exact q7e.mp (List.all_eq_true.mp h w hw)
def qjd {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def qwy {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [qjd bank g]
theorem qi2 {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem qln {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem qpk {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem qht {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (qjd bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [qjd, PEqualNP.CircuitLowerBounds.GateOp.eval, qln, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qi2 bank i.val k
  · simp only [qjd, PEqualNP.CircuitLowerBounds.GateOp.eval, qpk, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qi2 bank i.val k
  · simp only [qjd, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, qi2]
theorem qfz {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl qwy bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (qwy bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [qwy, List.map_append, List.map_cons, List.map_nil,
        qht bank i g (hfan g List.mem_cons_self).1]
    rw [ih (qwy bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
theorem q6 {mask w : Nat} {bank : List Nat}
    (av : q8x mask bank w) : qee mask bank w :=
  ⟨w, w, av, av, Or.inl (by simp)⟩
theorem q6i {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op = .and ∨ g.op = .or) (hlen : g.inputs.length ≤ 2) :
    qee (qrq rows) (bank.map BitVec.toNat) (qjd bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  have zeroAv : q8x (qrq rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : q8x (qrq rows) (bank.map BitVec.toNat) (qrq rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact q6 (by simpa [qjd, qrq] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact q6 (by simpa [qjd] using q84 bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, q84 bank a, q84 bank b,
            Or.inl (by simp [qjd, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact q6 (by simpa [qjd] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact q6 (by simpa [qjd] using q84 bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, q84 bank a, q84 bank b,
            Or.inr (by simp [qjd, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
theorem q7t {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate) (hop : g.op = .not) :
    qgb (qrq rows) (bank.map BitVec.toNat) (qjd bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  subst hop
  have zeroAv : q8x (qrq rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  cases ins with
  | nil => exact ⟨0, zeroAv, by simpa [qjd] using q17h (0 : BitVec rows)⟩
  | cons a _ => exact ⟨_, q84 bank a, by simpa [qjd] using q17h (bank.getD a 0)⟩
theorem qj0 {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate) (nb : Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2)
    (hnot : (gs.filter fun g => @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.not)
      (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb) :
    ∃ vs, vs.length = gs.length ∧ qfn (qrq rows) (bank.map BitVec.toNat) nb vs ∧
      ∀ v ∈ gs.foldl qwy bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  letI : DecidableEq PEqualNP.CircuitLowerBounds.GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
  induction gs generalizing bank nb with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := qjd bank g
    have hg := hfan g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, g'.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g'.inputs.length ≤ 2 := fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')
    have hop := hg.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have eq : (qwy bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [qwy, v]
    have swapSup : ∀ u ∈ bank.map BitVec.toNat ++ [v.toNat],
        q8x (qrq rows) (v.toNat :: bank.map BitVec.toNat) u := by
      intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    rcases hop with hAnd | hOr | hNot
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hAnd] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (qwy bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qfn (qrq rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        q9t swapSup build
      have gm := q6i bank g (Or.inl hAnd) hg.2
      refine ⟨v.toNat :: xs, by simp [len], ?_, ?_⟩
      · cases nb with
        | zero => exact ⟨gm, b'⟩
        | succ nb => exact Or.inl ⟨gm, b'⟩
      · intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hOr] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (qwy bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qfn (qrq rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        q9t swapSup build
      have gm := q6i bank g (Or.inr hOr) hg.2
      refine ⟨v.toNat :: xs, by simp [len], ?_, ?_⟩
      · cases nb with
        | zero => exact ⟨gm, b'⟩
        | succ nb => exact Or.inl ⟨gm, b'⟩
      · intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
    · cases nb with
      | zero =>
        simp [List.filter_cons, hNot] at hnot
      | succ nb =>
        have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
            (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
          simp only [List.filter_cons, hNot, decide_true, ite_true, List.length_cons] at hnot
          omega
        obtain ⟨xs, len, build, sub⟩ := ih (qwy bank g) nb hrest hnot'
        rw [eq] at build
        have b' : qfn (qrq rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
          q9t swapSup build
        have gn := q7t bank g hNot
        refine ⟨v.toNat :: xs, by simp [len], Or.inr ⟨gn, b'⟩, ?_⟩
        intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
theorem qgh {nb m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : q179 nb m1 b1 g1 min) : q179 nb m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h
theorem qh0 {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl qwy raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hj
    · exact hp
  let u : Fin n := ⟨j / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let v : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
  have hjEq : m * u.val + v.val = j := Nat.div_add_mod j m
  have hbank := hRaw u v
  have hfg := hGoal u v
  have hbits := qfz raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← qi2]
theorem qb7 {n m nb : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : q179 nb (qrq (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.NotBracket.notCount C ≤ nb ∧ C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hnot, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := qj0 raw C.gates nb hfan hnot
  let eb := C.gates.foldl qwy raw
  have same : eb.getD C.output 0 = goal := qh0 raw goal A hRaw hGoal C hfan hrep
  have av : q8x (qrq (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega
theorem qa {nb mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : q179 nb mask stock goal min) : q179 nb mask raw goal min := by
  have hs : ∀ w ∈ raw, q8x mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  exact qdg bound hs
def q18g : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
def q18h : Nat := 0x25935998f
def q17w : Nat := 0xa69
abbrev q17u : Nat := q18h &&& q17w
abbrev qep : List Nat := q4x q17w q18g [0, 6, 9, 11, 1]
def qh5 := q5r qep [262149, 6, 525829, 1054213, 792070]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14w : q179 0 q17w qep q17u 4 := by
  apply qb (witnesses := qh5)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q17a : Nat := 0xaeb
abbrev q17g : Nat := q18h &&& q17a
abbrev qdj : List Nat := q4x q17a q18g [0, 6, 7, 9, 11, 1]
def qh2 := q5r qdj [262149, 6, 524805, 787973, 1316357, 1054214]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyi : q179 0 q17a qdj q17g 5 := by
  apply qb (witnesses := qh2)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q184 : Nat := 0xf3c0
abbrev q182 : Nat := q18h &&& q184
abbrev qcy : List Nat := q4x q184 q18g [1, 6, 7, 8, 9, 2]
def qfu := q5r qcy [527878, 3597, 790534, 1316870, 268301, 1056269]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxr : q179 0 q184 qcy q182 5 := by
  apply qb (witnesses := qfu)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q17q : Nat := 0x71c7
abbrev q181 : Nat := q18h &&& q17q
abbrev qf7 : List Nat := q4x q17q q18g [0, 1, 6, 7, 8, 2]
def qgz := q5r qf7 [6, 790022, 265741, 1052678, 1316870, 530445]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15e : q179 0 q17q qf7 q181 5 := by
  apply qb (witnesses := qgz)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q18c : Nat := 0x134d3
abbrev q175 : Nat := q18h &&& q18c
abbrev qey : List Nat := q4x q18c q18g [0, 1, 6, 7, 10, 2]
def q18b : List (Nat × Nat × List Nat × Nat × Nat) := []
def q10i : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 12, 16, 0, 0, 0, 0, 0, 0, 0, 6, 4, 10, 13, 6, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def qvb : (Nat × Nat) := (0x1a10020401a0c030301a070301c1a01020041400030000800, 11)
def qh6 := q5r qey [524292, 6, 786948, 265741, 1316870, 1056781]
def qyf : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0xec03100a4601 0x4328a31c20284634263459403334931c1034003f 7 3 12 3 1 3
def q183 : (Nat → Nat × Nat) := fun i => qir 3 15 0x2500b1a43342c6880d081f8 i
def q187 := qdn q18c 11 (qg7 qey 0x3c06000f061c3001f 0x2a820daa028853209 11) 6 q183
def qoz := quk q18c qey 6 0 q183
def qid (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d24473ce3412ca2484041460c2300 6 i.val)
def q8j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d24473ce3412ca2484041460c2300 6 i.val)
def qiv : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffeef2d, 0), (0x10, 2), (0x80, 9), (0x2, 11)], [(0x40, 2), (0x10000, 9), (0x1000, 11)])], qid, q8j)]
def q161 := qp4 qiv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw5 : qja q18c q175 36 q161 := q6u (by decide +kernel)
def qwm := qd4 q18c q175 q10i (q7f q175 q18b) 6 qoz q161 qyf qvb q187
def qtb (token : Nat) : Bool :=
  let s := qjt qey 6 0 token
  !q8o qh6 s.2.2.1 || qu3 q18c q175 q10i (q7f q175 q18b) s ||
  q17e 6 qoz q161 qyf 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qe5 : qmz 0 64 qtb = true := by decide +kernel
theorem q107 : qbr q18c q175 q10i (q7f q175 q18b) qh6 (q17e 6 qoz q161 qyf 0) qey 6 0 = true := qe5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs2 : qmz 0 6 qwm = true := by decide +kernel
theorem qoi : qmz 0 6 qwm = true := qs2
theorem qy7 : q17d q18b := show q17d [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16w : q179 0 q18c qey q175 7 := by
  apply qfe _ _ _ _ qw5 _ _ _ qy7 _ q107 qoi
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q17r : Nat := 0x238e3
abbrev q18a : Nat := q18h &&& q17r
abbrev qd9 : List Nat := q4x q17r q18g [0, 1, 6, 7, 11, 2]
def q17x (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d240b3ce18729124830d1050c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15s : q179 0 q17r qd9 q18a 7 := by
  apply q5 q17x q16w
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q17s : Nat := 0x31c71
abbrev q17o : Nat := q18h &&& q17s
abbrev qfd : List Nat := q4x q17s q18g [0, 1, 6, 10, 11, 2]
def q189 : List (Nat × Nat × List Nat × Nat × Nat) := []
def qxo : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 12, 16, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 10, 5, 17, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def qpx : (Nat × Nat) := (0x0, 0)
def qh4 := q5r qfd [524292, 6, 267781, 1054214, 1316870, 794641]
def qz0 : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x0 0x0 2 1 1 1 1 1
def q17m : (Nat → Nat × Nat) := fun _ => (0,0)
def q17n := qdn q17s 0 (qg7 qfd 0x0 0x0 0) 5 q17m
def qo5 := quk q17s qfd 5 0 q17m
def qhj : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q14e := qp4 qhj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyx : qja q17s q17o 36 q14e := q6u (by decide +kernel)
def q12i := qd4 q17s q17o qxo (q7f q17o q189) 0 qo5 q14e qz0 qpx q17n
def qve (token : Nat) : Bool :=
  let s := qjt qfd 5 0 token
  !q8o qh4 s.2.2.1 || qu3 q17s q17o qxo (q7f q17o q189) s ||
  q17e 0 qo5 q14e qz0 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qff : qmz 0 64 qve = true := by decide +kernel
theorem q152 : qbr q17s q17o qxo (q7f q17o q189) qh4 (q17e 0 qo5 q14e qz0 0) qfd 5 0 = true := qff
theorem qrj : qmz 0 0 q12i = true := rfl
theorem q13g : q17d q189 := show q17d [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15c : q179 0 q17s qfd q17o 6 := by
  apply qfe _ _ _ _ qyx _ _ _ q13g _ q152 qrj
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q17z : Nat := 0x1c71c0
abbrev q186 : Nat := q18h &&& q17z
abbrev qdy : List Nat := q4x q17z q18g [1, 2, 6, 7, 8, 3]
def q17f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d655140f2cc28919214d1031d308e040214 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzd : q179 0 q17z qdy q186 7 := by
  apply q5 q17f q16w
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q185 : Nat := 0x4c04d3
abbrev q17y : Nat := q18h &&& q185
abbrev qex : List Nat := q4x q185 q18g [0, 1, 6, 7, 10, 3]
def q17k : List (Nat × Nat × List Nat × Nat × Nat) := []
def q16r : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 18, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 10, 19, 22, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def quq : (Nat × Nat) := (0x0, 0)
def qg0 := q5r qex [524292, 6, 786948, 265747, 1319942]
def q149 : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x0 0x0 2 1 1 1 1 1
def q178 : (Nat → Nat × Nat) := fun _ => (0,0)
def q17l := qdn q185 0 (qg7 qex 0x0 0x0 0) 4 q178
def qta := quk q185 qex 4 0 q178
def qis : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qxb := qp4 qis
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11v : qja q185 q17y 36 qxb := q6u (by decide +kernel)
def q15q := qd4 q185 q17y q16r (q7f q17y q17k) 0 qta qxb q149 quq q17l
def qsi (token : Nat) : Bool :=
  let s := qjt qex 4 0 token
  !q8o qg0 s.2.2.1 || qu3 q185 q17y q16r (q7f q17y q17k) s ||
  q17e 0 qta qxb q149 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qes : qmz 0 64 qsi = true := by decide +kernel
theorem qzw : qbr q185 q17y q16r (q7f q17y q17k) qg0 (q17e 0 qta qxb q149 0) qex 4 0 = true := qes
theorem qvl : qmz 0 0 q15q = true := rfl
theorem q14k : q17d q17k := show q17d [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13j : q179 0 q185 qex q17y 5 := by
  apply qfe _ _ _ _ q11v _ _ _ q14k _ qzw qvl
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q17j : Nat := 0x596016
abbrev q17t : Nat := q18h &&& q17j
abbrev qe3 : List Nat := q4x q17j q18g [0, 2, 7, 8, 10, 3]
def q17i (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d54913cc3942ca242416207184353143001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11e : q179 0 q17j qe3 q17t 6 := by
  apply q5 q17i q15c
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q15i : Nat := 0x8c08e3
abbrev q12t : Nat := q18h &&& q15i
abbrev q9e : List Nat := q4x q15i q18g [0, 1, 6, 7, 11, 3]
def q14v (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da65859551140f38b34c1872972484931050c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv5 : q179 0 q15i q9e q12t 7 := by
  apply q5 q14v q16w
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qvn : Nat := 0xc71c40
abbrev q13n : Nat := q18h &&& qvn
abbrev q93 : List Nat := q4x qvn q18g [1, 2, 6, 10, 11, 3]
def qxa (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585544cf38d4502481cc2ca1440c65d6081012 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qri : q179 0 qvn q93 q13n 6 := by
  apply q5 qxa q15c
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q16z : Nat := 0x175d7
abbrev q11a : Nat := q18h &&& q16z
abbrev qb1 : List Nat := q4x q16z q18g [0, 1, 6, 7, 8, 10, 2]
def qcv := q5r qb1 [524292, 6, 786948, 1049604, 265741, 1579014, 1318925]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv2 : q179 0 q16z qb1 q11a 8 := by
  apply q1y (witnesses := qcv) (cut := q18c)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qey) (by decide +kernel)
  · exact q16w
  · decide +kernel
def qwh : Nat := 0x33cf3
abbrev qwx : Nat := q18h &&& qwh
abbrev qc1 : List Nat := q4x qwh q18g [0, 1, 6, 7, 10, 11, 2]
def qez := q5r qc1 [524292, 6, 786948, 265741, 1316358, 1579014, 1056781]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qru : q179 0 qwh qc1 qwx 8 := by
  apply q1y (witnesses := qez) (cut := q18c)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qey) (by decide +kernel)
  · exact q16w
  · decide +kernel
def q13b : Nat := 0x1c71c7
abbrev q10q : Nat := q18h &&& q13b
abbrev qbl : List Nat := q4x q13b q18g [0, 1, 2, 6, 7, 8, 3]
def qdv := q5r qbl [6, 1052166, 265741, 1314822, 530438, 792589, 1582086]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qva : q179 0 q13b qbl q10q 8 := by
  apply q1y (witnesses := qdv) (cut := q17z)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qdy) (by decide +kernel)
  · exact qzd
  · decide +kernel
def qyg : Nat := 0x5d7017
abbrev q16h : Nat := q18h &&& qyg
abbrev qbo : List Nat := q4x qyg q18g [0, 2, 6, 7, 8, 10, 3]
def qf8 := q5r qbo [524292, 786948, 525, 1049604, 270340, 1318925, 1583118]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt8 : q179 0 qyg qbo q16h 7 := by
  apply q1y (witnesses := qf8) (cut := q17j)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qe3) (by decide +kernel)
  · exact q11e
  · decide +kernel
def q16l : Nat := 0xcc0cf3
abbrev qzl : Nat := q18h &&& q16l
abbrev qae : List Nat := q4x q16l q18g [0, 1, 6, 7, 10, 11, 3]
def qeq := q5r qae [524292, 6, 786948, 265747, 1316358, 1582086]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnv : q179 0 q16l qae qzl 7 := by
  apply q1y (witnesses := qeq) (cut := q15i)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := q9e) (by decide +kernel)
  · exact qv5
  · decide +kernel
def q127 : Nat := 0xcf3cc0
abbrev q14r : Nat := q18h &&& q127
abbrev qb0 : List Nat := q4x q127 q18g [1, 2, 6, 7, 10, 11, 3]
def qe2 := q5r qb0 [790022, 3597, 1316358, 268294, 530445, 1056781, 1582086]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqo : q179 0 q127 qb0 q14r 7 := by
  apply q1y (witnesses := qe2) (cut := qvn)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := q93) (by decide +kernel)
  · exact qri
  · decide +kernel
def qy8 : Nat := 0x5d75d7
abbrev q16u : Nat := q18h &&& qy8
abbrev qbx : List Nat := q4x qy8 q18g [0, 1, 2, 6, 7, 8, 10, 3]
def qdm := q5r qbx [786436, 6, 1049092, 1311748, 265741, 530438, 1581069, 1844230]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtc : q179 0 qy8 qbx q16u 9 := by
  apply q1y (witnesses := qdm) (cut := q18c)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qey) (by decide +kernel)
  · exact q16w
  · decide +kernel
def qwi : Nat := 0xcf3cf3
abbrev qz9 : Nat := q18h &&& qwi
abbrev qcp : List Nat := q4x qwi q18g [0, 1, 2, 6, 7, 10, 11, 3]
def qev := q5r qcp [786436, 6, 1049092, 265741, 1578502, 530438, 1318925, 1844230]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs1 : q179 0 qwi qcp qz9 9 := by
  apply q1y (witnesses := qev) (cut := q18c)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qey) (by decide +kernel)
  · exact q16w
  · decide +kernel
def q13o : Nat := 0x175d7017
abbrev q117 : Nat := q18h &&& q13o
abbrev qbq : List Nat := q4x q13o q18g [0, 2, 3, 6, 7, 8, 10, 4]
def qfg := q5r qbq [786436, 1049092, 525, 1311748, 270340, 1581069, 534542, 1849348]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt3 : q179 0 q13o qbq q117 8 := by
  apply q1y (witnesses := qfg) (cut := q17j)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qe3) (by decide +kernel)
  · exact q11e
  · decide +kernel
def qyj : Nat := 0xbefbef
abbrev qys : Nat := q18h &&& qyj
abbrev qbm : List Nat := q4x qyj q18g [0, 1, 2, 6, 7, 8, 9, 11, 3]
def qf0 := q5r qbm [786437, 6, 1049093, 1311749, 1574405, 265741, 1840646, 530438, 2106374]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvm : q179 0 qyj qbm qys 10 := by
  apply q1y (witnesses := qf0) (cut := q17r)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qd9) (by decide +kernel)
  · exact q15s
  · decide +kernel
def q10m : Nat := 0x175d75d7
abbrev q12s : Nat := q18h &&& q10m
abbrev qcq : List Nat := q4x q10m q18g [0, 1, 2, 3, 6, 7, 8, 10, 4]
def qd8 := q5r qcq [1048580, 6, 1311236, 1573892, 265741, 530438, 1843213, 795654, 2109446]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp1 : q179 0 q10m qcq q12s 10 := by
  apply q1y (witnesses := qd8) (cut := q18c)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qey) (by decide +kernel)
  · exact q16w
  · decide +kernel
def qwf : Nat := 0x5c05d75d7
abbrev qzy : Nat := q18h &&& qwf
abbrev qat : List Nat := q4x qwf q18g [0, 1, 2, 3, 6, 7, 8, 10, 5]
def qdi := q5r qat [1048580, 6, 1311236, 1573892, 265741, 530438, 1843213, 795654, 2112518]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr7 : q179 0 qwf qat qzy 10 := by
  apply q1y (witnesses := qdi) (cut := q18c)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qey) (by decide +kernel)
  · exact q16w
  · decide +kernel
def q118 : Nat := 0xffffff
abbrev qvt : Nat := q18h &&& q118
abbrev qbv : List Nat := q4x q118 q18g [0, 1, 2, 6, 7, 8, 9, 10, 11, 3]
def qdh := q5r qbv [786436, 6, 1049092, 1311748, 1574404, 265741, 2102790, 530438, 1843213, 2368518]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qph : q179 0 q118 qbv qvt 11 := by
  apply q1y (witnesses := qdh) (cut := q18c)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qey) (by decide +kernel)
  · exact q16w
  · decide +kernel
def qwu : Nat := 0x37df7df7
abbrev q14q : Nat := q18h &&& qwu
abbrev qav : List Nat := q4x qwu q18g [0, 1, 2, 3, 6, 7, 8, 10, 11, 4]
def qdx := q5r qav [1048580, 6, 1311236, 1573892, 265741, 2102790, 530438, 1843213, 795654, 2371590]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqg : q179 0 qwu qav q14q 11 := by
  apply q1y (witnesses := qdx) (cut := q18c)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qey) (by decide +kernel)
  · exact q16w
  · decide +kernel
def qx4 : Nat := 0x3befbefb
abbrev qxe : Nat := q18h &&& qx4
abbrev q9u : List Nat := q4x qx4 q18g [0, 1, 2, 3, 6, 7, 9, 10, 11, 4]
def qcx := q5r q9u [1048580, 6, 1311236, 1574404, 265741, 2102790, 530438, 1843213, 795654, 2371590]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpd : q179 0 qx4 q9u qxe 11 := by
  apply q1y (witnesses := qcx) (cut := q18c)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qey) (by decide +kernel)
  · exact q16w
  · decide +kernel
def qwn : Nat := 0x3fffffff
abbrev q15z : Nat := q18h &&& qwn
abbrev q8w : List Nat := q4x qwn q18g [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 4]
def qd2 := q5r q8w [1048580, 6, 1311236, 1573892, 1836548, 265741, 2364934, 530438, 2105357, 795654, 2633734]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrf : q179 0 qwn q8w q15z 12 := by
  apply q1y (witnesses := qd2) (cut := q18c)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qey) (by decide +kernel)
  · exact q16w
  · decide +kernel
def q139 : Nat := 0xfc0ffffff
abbrev q15k : Nat := q18h &&& q139
abbrev qan : List Nat := q4x q139 q18g [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 5]
def qdd := q5r qan [1048580, 6, 1311236, 1573892, 1836548, 265741, 2364934, 530438, 2105357, 795654, 2636806]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qon : q179 0 q139 qan q15k 12 := by
  apply q1y (witnesses := qdd) (cut := q18c)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qey) (by decide +kernel)
  · exact q16w
  · decide +kernel
def q13z : Nat := 0xfffffffff
abbrev q121 : Nat := q18h &&& q13z
abbrev qa0 : List Nat := q4x q13z q18g [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]
def qdz := q5r qa0 [1310724, 6, 1573380, 1836036, 2098692, 265741, 2627078, 530438, 2367501, 795654, 1060870, 2898950]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvg : q179 0 q13z qa0 q121 13 := by
  apply q1y (witnesses := qdz) (cut := q18c)
  · unfold qip; decide +kernel
  · exact q8 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qip; decide +kernel
  · exact q6v (old := qey) (by decide +kernel)
  · exact q16w
  · decide +kernel
def q10t : Nat := 0xa69
abbrev q12k : Nat := q18h &&& q10t
abbrev q9h : List Nat := q4x q10t q18g [0, 6, 9, 11, 1]
def q10g : (Nat × Nat × List Nat × Nat × Nat) := (1, q10t, q9h, 4, q12k)
def q16k : List (Nat × Nat × List Nat × Nat × Nat) := []
def qt1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 9, 5, 5, 5, 5, 5, 5, 5, 5, 5], rfl⟩
def qmk : (Nat × Nat) := (0x482c0a0b0480c0a00, 4)
def qed := q5r q9h []
def qno : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x2 0x1c09 4 2 5 1 1 2
def qxp : (Nat → Nat × Nat) := fun i => qir 2 7 0x3024 i
def q114 := qdn q10t 4 (qg7 q9h 0xcc213 0xa5a05 4) 3 qxp
def qne := quk q10t q9h 3 1 qxp
def qfj : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qqa := qp4 qfj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrx : qja q10t q12k 36 qqa := q6u (by decide +kernel)
def qom := qd4 q10t q12k qt1 (q7f q12k q16k) 2 qne qqa qno qmk q114
def qmv (token : Nat) : Bool :=
  let s := qjt q9h 3 1 token
  !q8o qed s.2.2.1 || qu3 q10t q12k qt1 (q7f q12k q16k) s ||
  q17e 2 qne qqa qno 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qck : qmz 0 32 qmv = true := by decide +kernel
theorem qtw : qbr q10t q12k qt1 (q7f q12k q16k) qed (q17e 2 qne qqa qno 0) q9h 3 1 = true := qck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn3 : qmz 0 2 qom = true := by decide +kernel
theorem qnj : qmz 0 2 qom = true := qn3
theorem qt7 : q17d q16k := show q17d [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt9 : q179 1 q10t q9h q12k 4 := by
  apply qhl _ _ _ _ qrx _ _ _ (q6h (by decide) q14w) qt7 _ qtw qnj
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def qxd : Nat := 0x71c0
abbrev q12p : Nat := q18h &&& qxd
abbrev qa5 : List Nat := q4x qxd q18g [1, 6, 7, 8, 2]
def qzf : (Nat × Nat × List Nat × Nat × Nat) := (1, qxd, qa5, 4, q12p)
def q170 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d24503cb2893053840cd182201007 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu4 : q179 1 qxd qa5 q12p 4 := by
  apply q5 q170 qt9
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q12b : Nat := 0xd340
abbrev q110 : Nat := q18h &&& q12b
abbrev qc0 : List Nat := q4x q12b q18g [1, 6, 8, 9, 2]
def q111 : (Nat × Nat × List Nat × Nat × Nat) := (1, q12b, qc0, 4, q110)
def q125 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d245034b2872052440c63823c100c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp6 : q179 1 q12b qc0 q110 4 := by
  apply q5 q125 qt9
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q15x : Nat := 0x134c0
abbrev qwk : Nat := q18h &&& q15x
abbrev q90 : List Nat := q4x q15x q18g [1, 6, 7, 10, 2]
def q156 : (Nat × Nat × List Nat × Nat × Nat) := (1, q15x, q90, 4, qwk)
def q14b (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d244f38b2481c52840c634240100c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs5 : q179 1 q15x q90 qwk 4 := by
  apply q5 q14b qt9
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q165 : Nat := 0x16580
abbrev qw8 : Nat := q18h &&& q165
abbrev qaw : List Nat := q4x q165 q18g [1, 7, 8, 10, 2]
def qx1 : (Nat × Nat × List Nat × Nat × Nat) := (1, q165, qaw, 4, qw8)
def qx5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d244f30b2464053840cd282201007 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qug : q179 1 q165 qaw qw8 4 := by
  apply q5 qx5 qt9
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qxq : Nat := 0x238c0
abbrev q16q : Nat := q18h &&& qxq
abbrev q9i : List Nat := q4x qxq q18g [1, 6, 7, 11, 2]
def qxy : (Nat × Nat × List Nat × Nat × Nat) := (1, qxq, q9i, 4, q16q)
def qwr (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d240f38a2483054440cd1822c1007 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qos : q179 1 qxq q9i q16q 4 := by
  apply q5 qwr qt9
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q158 : Nat := 0x31c40
abbrev q124 : Nat := q18h &&& q158
abbrev qaz : List Nat := q4x q158 q18g [1, 6, 10, 11, 2]
def q135 : (Nat × Nat × List Nat × Nat × Nat) := (1, q158, qaz, 4, q124)
def qyz (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d23ce3492072c52840c644240100c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtg : q179 1 q158 qaz q124 4 := by
  apply q5 qyz qt9
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qzm : Nat := 0x32c80
abbrev q12j : Nat := q18h &&& qzm
abbrev qa8 : List Nat := q4x qzm q18g [1, 7, 10, 11, 2]
def q11x : (Nat × Nat × List Nat × Nat × Nat) := (1, qzm, qa8, 4, q12j)
def q12v (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d23ce3092064054440cd2822c1007 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtm : q179 1 qzm qa8 q12j 4 := by
  apply q5 q12v qt9
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q104 : Nat := 0x840861
abbrev qx6 : Nat := q18h &&& q104
abbrev qa1 : List Nat := q4x q104 q18g [0, 1, 6, 11, 3]
def qw2 : (Nat × Nat × List Nat × Nat × Nat) := (1, q104, qa1, 4, qx6)
def q12r (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585955134503ce34c2892c85c7105183482040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qry : q179 1 q104 qa1 qx6 4 := by
  apply q5 q12r qt9
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qwj : Nat := 0x861840
abbrev qxl : Nat := q18h &&& qwj
abbrev q9f : List Nat := q4x qwj q18g [1, 2, 6, 11, 3]
def q14z : (Nat × Nat × List Nat × Nat × Nat) := (1, qwj, q9f, 4, qxl)
def qyy (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da65859551340f38d2892072c55c40d118248100c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quv : q179 1 qwj q9f qxl 4 := by
  apply q5 qyy qt9
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qw1 : Nat := 0x8c08c0
abbrev q13c : Nat := q18h &&& qw1
abbrev qb3 : List Nat := q4x qw1 q18g [1, 6, 7, 11, 3]
def q105 : (Nat × Nat × List Nat × Nat × Nat) := (1, qw1, qb3, 4, q13c)
def qyt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da65859551140f38d30a2484855c40d31822c1007 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqq : q179 1 qw1 qb3 q13c 4 := by
  apply q5 qyt qt9
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qxw : Nat := 0xa40a40
abbrev qzb : Nat := q18h &&& qxw
abbrev qal : List Nat := q4x qxw q18g [1, 6, 9, 11, 3]
def q15b : (Nat × Nat × List Nat × Nat × Nat) := (1, qxw, qal, 4, qzb)
def q16v (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585944d140f38d30a2072c52440c65c2541012 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnt : q179 1 qxw qal qzb 4 := by
  apply q5 q16v qt9
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qwq : Nat := 0xaeb
abbrev q10r : Nat := q18h &&& qwq
abbrev qcb : List Nat := q4x qwq q18g [0, 6, 7, 9, 11, 1]
def qwv : (Nat × Nat × List Nat × Nat × Nat) := (1, qwq, qcb, 5, q10r)
def q10e : List (Nat × Nat × List Nat × Nat × Nat) := [q10g]
def qt5 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 3, 7, 11, 0, 0, 0, 0, 0, 0, 0, 5, 6, 9, 5, 5, 5, 5, 5, 5, 5, 5, 5], rfl⟩
def qn9 : (Nat × Nat) := (0x0, 0)
def qds := q5r qcb []
def qqp : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x0 0x0 2 1 1 1 1 1
def q11y : (Nat → Nat × Nat) := fun _ => (0,0)
def q11f := qdn qwq 0 (qg7 qcb 0x0 0x0 0) 4 q11y
def qnk := quk qwq qcb 4 1 q11y
def qft : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qoe := qp4 qft
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qny : qja qwq q10r 36 qoe := q6u (by decide +kernel)
def qtt := qd4 qwq q10r qt5 (q7f q10r q10e) 0 qnk qoe qqp qn9 q11f
def qmp (token : Nat) : Bool :=
  let s := qjt qcb 4 1 token
  !q8o qds s.2.2.1 || qu3 qwq q10r qt5 (q7f q10r q10e) s ||
  q17e 0 qnk qoe qqp 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbn : qmz 0 64 qmp = true := by decide +kernel
theorem qq6 : qbr qwq q10r qt5 (q7f q10r q10e) qds (q17e 0 qnk qoe qqp 0) qcb 4 1 = true := qbn
theorem qn8 : qmz 0 0 qtt = true := rfl
theorem qpa : q17d q10e := qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qt9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtp : q179 1 qwq qcb q10r 5 := by
  apply qhl _ _ _ _ qny _ _ _ (q6h (by decide) qyi) qpa _ qq6 qn8
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [q10e, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q16t : Nat := 0xf3c0
abbrev q14g : Nat := q18h &&& q16t
abbrev qak : List Nat := q4x q16t q18g [1, 6, 7, 8, 9, 2]
def qy2 : (Nat × Nat × List Nat × Nat × Nat) := (1, q16t, qak, 5, q14g)
def q150 : List (Nat × Nat × List Nat × Nat × Nat) := [qzf, q111]
def qu2 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 8, 12, 15, 7, 7, 7, 7, 7, 7, 7, 7, 6, 9, 13, 14, 6, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def ql7 : (Nat × Nat) := (0x0, 0)
def qf9 := q5r qak []
def qqs : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x0 0x0 2 1 1 1 1 1
def q12q : (Nat → Nat × Nat) := fun _ => (0,0)
def q15d := qdn q16t 0 (qg7 qak 0x0 0x0 0) 4 q12q
def qmf := quk q16t qak 4 1 q12q
def qh7 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qsj := qp4 qh7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpe : qja q16t q14g 36 qsj := q6u (by decide +kernel)
def qpt := qd4 q16t q14g qu2 (q7f q14g q150) 0 qmf qsj qqs ql7 q15d
def qjs (token : Nat) : Bool :=
  let s := qjt qak 4 1 token
  !q8o qf9 s.2.2.1 || qu3 q16t q14g qu2 (q7f q14g q150) s ||
  q17e 0 qmf qsj qqs 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa7 : qmz 0 64 qjs = true := by decide +kernel
theorem qu1 : qbr q16t q14g qu2 (q7f q14g q150) qf9 (q17e 0 qmf qsj qqs 0) qak 4 1 = true := qa7
theorem qmt : qmz 0 0 qpt = true := rfl
theorem quc : q17d q150 := qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qp6) qu4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qul : q179 1 q16t qak q14g 5 := by
  apply qhl _ _ _ _ qpe _ _ _ (q6h (by decide) qxr) quc _ qu1 qmt
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [q150, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def qy6 : Nat := 0x17017
abbrev qya : Nat := q18h &&& qy6
abbrev q8u : List Nat := q4x qy6 q18g [0, 6, 7, 8, 10, 2]
def qw6 : (Nat × Nat × List Nat × Nat × Nat) := (1, qy6, q8u, 5, qya)
def qyu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d244f2ca24840738630d105083001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsf : q179 1 qy6 q8u qya 5 := by
  apply q5 qyu qtp
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q169 : Nat := 0xc30c3
abbrev q13v : Nat := q18h &&& q169
abbrev q9d : List Nat := q4x q169 q18g [0, 1, 2, 6, 7, 3]
def q16y : (Nat × Nat × List Nat × Nat × Nat) := (1, q169, q9d, 5, q13v)
def q10p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544503ce2ca2481c54c404d18348200c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qra : q179 1 q169 q9d q13v 5 := by
  apply q5 q10p qtp
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q12x : Nat := 0x5145140
abbrev q174 : Nat := q18h &&& q12x
abbrev q91 : List Nat := q4x q12x q18g [1, 2, 3, 6, 8, 4]
def qxx : (Nat × Nat × List Nat × Nat × Nat) := (1, q12x, q91, 5, q174)
def q131 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6d95d65534503cd2ca24714420368250e18160048c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qur : q179 1 q12x q91 q174 5 := by
  apply q5 q131 qtp
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q14o : Nat := 0x12012492
abbrev q15a : Nat := q18h &&& q14o
abbrev qas : List Nat := q4x q14o q18g [0, 1, 2, 7, 10, 4]
def q140 : (Nat × Nat × List Nat × Nat × Nat) := (1, q14o, qas, 5, q15a)
def qwg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75b6985d65544d244f38c70a1102c964704d206143080 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvk : q179 1 q14o qas q15a 5 := by
  apply q5 qwg qul
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q11s : Nat := 0x14514014
abbrev qzc : Nat := q18h &&& q11s
abbrev q97 : List Nat := q4x q11s q18g [0, 2, 3, 8, 10, 4]
def q11z : (Nat × Nat × List Nat × Nat × Nat) := (1, q11s, q97, 5, qzc)
def qwb (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75b6585d54d244f34c2ca71611024869408e1c6143040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnn : q179 1 q11s q97 qzc 5 := by
  apply q5 qwb qul
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qy4 : Nat := 0x71c7
abbrev q11h : Nat := q18h &&& qy4
abbrev qb6 : List Nat := q4x qy4 q18g [0, 1, 6, 7, 8, 2]
def q16x : (Nat × Nat × List Nat × Nat × Nat) := (1, qy4, qb6, 5, q11h)
def q153 : List (Nat × Nat × List Nat × Nat × Nat) := [qzf]
def qti : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 2, 8, 12, 0, 0, 0, 0, 0, 0, 6, 13, 14, 6, 6, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def qkd : (Nat × Nat) := (0x1c0c030300c08070080c00, 5)
def qea := q5r qb6 []
def qo9 : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x19 0x4e26 3 1 6 1 1 1
def qz5 : (Nat → Nat × Nat) := fun i => qir 2 8 0x3998 i
def qzq := qdn qy4 5 (qg7 qb6 0x30606483 0x252035a0 5) 4 qz5
def qnc := quk qy4 qb6 4 1 qz5
def qga : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qux := qp4 qga
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo8 : qja qy4 q11h 36 qux := q6u (by decide +kernel)
def qtn := qd4 qy4 q11h qti (q7f q11h q153) 2 qnc qux qo9 qkd qzq
def ql2 (token : Nat) : Bool :=
  let s := qjt qb6 4 1 token
  !q8o qea s.2.2.1 || qu3 qy4 q11h qti (q7f q11h q153) s ||
  q17e 2 qnc qux qo9 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qc2 : qmz 0 64 ql2 = true := by decide +kernel
theorem qnm : qbr qy4 q11h qti (q7f q11h q153) qea (q17e 2 qnc qux qo9 0) qb6 4 1 = true := qc2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qki : qmz 0 2 qtn = true := by decide +kernel
theorem qmi : qmz 0 2 qtn = true := qki
theorem qol : q17d q153 := qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qu4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsh : q179 1 qy4 qb6 q11h 5 := by
  apply qhl _ _ _ _ qo8 _ _ _ (q6h (by decide) q15e) qol _ qnm qmi
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [q153, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q12f : Nat := 0x134d3
abbrev q160 : Nat := q18h &&& q12f
abbrev qc7 : List Nat := q4x q12f q18g [0, 1, 6, 7, 10, 2]
def qvw : (Nat × Nat × List Nat × Nat × Nat) := (1, q12f, qc7, 6, q160)
def qwe : List (Nat × Nat × List Nat × Nat × Nat) := [q156]
def qpi : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 12, 16, 0, 0, 0, 0, 0, 0, 0, 6, 4, 10, 13, 6, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def qkb : (Nat × Nat) := (0x68401410020401a0c030301a070501c0c07068040801030000800, 12)
def qem := q5r qc7 []
def qte : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0xb100a1000000910009 0x40386ca040e1c3aa87330da01a942e205a306c20b800f 8 4 10 4 1 4
def q13l : (Nat → Nat × Nat) := fun i => qir 4 14 0x1c80e832860b802d006c01c205c00f0 i
def q14c := qdn q12f 12 (qg7 qc7 0xf80e0007c18307000f 0x9486259480924b2205 12) 5 q13l
def qk4 := quk q12f qc7 5 1 q13l
def qfm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d24473ce3412ca2484041460c2300 6 i.val)
def q67 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d24473ce3412ca2484041460c2300 6 i.val)
def qfw : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffeef2d, 0), (0x10, 2), (0x80, 9), (0x2, 11)], [(0x40, 2), (0x10000, 9), (0x1000, 11)])], qfm, q67)]
def qpm := qp4 qfw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtv : qja q12f q160 36 qpm := q6u (by decide +kernel)
def qr8 := qd4 q12f q160 qpi (q7f q160 qwe) 9 qk4 qpm qte qkb q14c
def qk6 (token : Nat) : Bool :=
  let s := qjt qc7 5 1 token
  !q8o qem s.2.2.1 || qu3 q12f q160 qpi (q7f q160 qwe) s ||
  q17e 9 qk4 qpm qte 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8y : qmz 0 64 qk6 = true := by decide +kernel
theorem quy : qbr q12f q160 qpi (q7f q160 qwe) qem (q17e 9 qk4 qpm qte 0) qc7 5 1 = true := q8y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qka : qmz 0 9 qr8 = true := by decide +kernel
theorem qmb : qmz 0 9 qr8 = true := qka
theorem qu6 : q17d qwe := qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qs5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrn : q179 1 q12f qc7 q160 6 := by
  apply qhl _ _ _ _ qtv _ _ _ (q6h (by decide) q16w) qu6 _ quy qmb
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [qwe, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def qy1 : Nat := 0x15555
abbrev q16j : Nat := q18h &&& qy1
abbrev q9g : List Nat := q4x qy1 q18g [0, 1, 6, 8, 10, 2]
def q14i : (Nat × Nat × List Nat × Nat × Nat) := (1, qy1, q9g, 6, q16j)
def qyo (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d24503cd38c2ca2472061440c1080 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp9 : q179 1 qy1 q9g q16j 6 := by
  apply q5 qyo qrn
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q11n : Nat := 0x238e3
abbrev q162 : Nat := q18h &&& q11n
abbrev qc6 : List Nat := q4x q11n q18g [0, 1, 6, 7, 11, 2]
def q16e : (Nat × Nat × List Nat × Nat × Nat) := (1, q11n, qc6, 6, q162)
def qwl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d240b3ce18729124830d1050c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsq : q179 1 q11n qc6 q162 6 := by
  apply q5 qwl qrn
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q10d : Nat := 0x31c71
abbrev qxi : Nat := q18h &&& q10d
abbrev qa3 : List Nat := q4x q10d q18g [0, 1, 6, 10, 11, 2]
def q16c : (Nat × Nat × List Nat × Nat × Nat) := (1, q10d, qa3, 6, qxi)
def qzo : List (Nat × Nat × List Nat × Nat × Nat) := [q135]
def qq1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 12, 16, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 10, 5, 17, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def ql1 : (Nat × Nat) := (0x8840141002040220c03030220b0502c0c0b0282c0c00028000800, 12)
def qdw := q5r qa3 []
def qpw : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0xb10000a10000910009 0x46505070414443a807270dac1a982e205a306c20b800f 8 4 10 4 1 4
def q168 : (Nat → Nat × Nat) := fun i => qir 4 14 0x32880d802e007142d006c028205c00f0 i
def q13f := qdn q10d 12 (qg7 qa3 0xf80078e00187078007 0x94094a6210944b420b 12) 5 q168
def ql6 := quk q10d qa3 5 1 q168
def qfr (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d21803ce34c2c52481d12840c2050 6 i.val)
def q6j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d21803ce34c2c52481d12840c2050 6 i.val)
def qgt : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffcfb9e, 0), (0x20, 5), (0x40, 11), (0x1, 16)], [(0x400, 5), (0x20000, 11), (0x10000, 16)])], qfr, q6j)]
def qtj := qp4 qgt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qow : qja q10d qxi 36 qtj := q6u (by decide +kernel)
def qqj := qd4 q10d qxi qq1 (q7f qxi qzo) 9 ql6 qtj qpw ql1 q13f
def qmd (token : Nat) : Bool :=
  let s := qjt qa3 5 1 token
  !q8o qdw s.2.2.1 || qu3 q10d qxi qq1 (q7f qxi qzo) s ||
  q17e 9 ql6 qtj qpw 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa9 : qmz 0 64 qmd = true := by decide +kernel
theorem qq2 : qbr q10d qxi qq1 (q7f qxi qzo) qdw (q17e 9 ql6 qtj qpw 0) qa3 5 1 = true := qa9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qlq : qmz 0 9 qqj = true := by decide +kernel
theorem qn6 : qmz 0 9 qqj = true := qlq
theorem qnu : q17d qzo := qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qtg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qut : q179 1 q10d qa3 qxi 6 := by
  apply qhl _ _ _ _ qow _ _ _ (q6h (by decide) q15c) qnu _ qq2 qn6
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [qzo, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q12m : Nat := 0x32cb2
abbrev qw0 : Nat := q18h &&& q12m
abbrev qba : List Nat := q4x q12m q18g [0, 1, 7, 10, 11, 2]
def q128 : (Nat × Nat × List Nat × Nat × Nat) := (1, q12m, qba, 6, qw0)
def q11i (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d228b3ce30741124818d1050c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqd : q179 1 q12m qba qw0 6 := by
  apply q5 q11i qut
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q16n : Nat := 0x1c71c0
abbrev q15h : Nat := q18h &&& q16n
abbrev qa2 : List Nat := q4x q16n q18g [1, 2, 6, 7, 8, 3]
def qxt : (Nat × Nat × List Nat × Nat × Nat) := (1, q16n, qa2, 6, q15h)
def qxm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d655140f2cc28919214d1031d308e040214 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv1 : q179 1 q16n qa2 q15h 6 := by
  apply q5 qxm qrn
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q11k : Nat := 0x4c04d3
abbrev q11c : Nat := q18h &&& q11k
abbrev qbk : List Nat := q4x q11k q18g [0, 1, 6, 7, 10, 3]
def q13p : (Nat × Nat × List Nat × Nat × Nat) := (1, q11k, qbk, 5, q11c)
def q15j : List (Nat × Nat × List Nat × Nat × Nat) := []
def qr2 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 18, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 10, 19, 22, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def qlm : (Nat × Nat) := (0xb0482612030481407098040c00, 6)
def qen := q5r qbk []
def qv8 : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x1 0x2e 2 1 6 1 1 1
def q132 : (Nat → Nat × Nat) := fun i => qir 1 7 0x5c i
def qyd := qdn q11k 6 (qg7 qbk 0xe001b9103 0xca4489340 6) 4 q132
def qlv := quk q11k qbk 4 1 q132
def qgg : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qor := qp4 qgg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq7 : qja q11k q11c 36 qor := q6u (by decide +kernel)
def qo0 := qd4 q11k q11c qr2 (q7f q11c q15j) 1 qlv qor qv8 qlm qyd
def qmx (token : Nat) : Bool :=
  let s := qjt qbk 4 1 token
  !q8o qen s.2.2.1 || qu3 q11k q11c qr2 (q7f q11c q15j) s ||
  q17e 1 qlv qor qv8 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcc : qmz 0 64 qmx = true := by decide +kernel
theorem qqy : qbr q11k q11c qr2 (q7f q11c q15j) qen (q17e 1 qlv qor qv8 0) qbk 4 1 = true := qcc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qkp : qmz 0 1 qo0 = true := by decide +kernel
theorem qnb : qmz 0 1 qo0 = true := qkp
theorem qrs : q17d q15j := show q17d [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvh : q179 1 q11k qbk q11c 5 := by
  apply qhl _ _ _ _ qq7 _ _ _ (q6h (by decide) q13j) qrs _ qqy qnb
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def qw3 : Nat := 0x4d34c0
abbrev qvx : Nat := q18h &&& qw3
abbrev qag : List Nat := q4x qw3 q18g [1, 2, 6, 7, 10, 3]
def q12e : (Nat × Nat × List Nat × Nat × Nat) := (1, qw3, qag, 6, qvx)
def q116 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d55113ce3502c920c1ca1440c64d6081012 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrv : q179 1 qw3 qag qvx 6 := by
  apply q5 q116 qut
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q11w : Nat := 0x596016
abbrev qye : Nat := q18h &&& q11w
abbrev qap : List Nat := q4x q11w q18g [0, 2, 7, 8, 10, 3]
def qxu : (Nat × Nat × List Nat × Nat × Nat) := (1, q11w, qap, 6, qye)
def q147 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d54913cc3942ca242416207184353143001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu7 : q179 1 q11w qap qye 6 := by
  apply q5 q147 qut
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q13x : Nat := 0x8c08e3
abbrev q16m : Nat := q18h &&& q13x
abbrev qax : List Nat := q4x q13x q18g [0, 1, 6, 7, 11, 3]
def qxg : (Nat × Nat × List Nat × Nat × Nat) := (1, q13x, qax, 6, q16m)
def qw4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da65859551140f38b34c1872972484931050c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qoo : q179 1 q13x qax q16m 6 := by
  apply q5 qw4 qrn
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q138 : Nat := 0xc71c40
abbrev q13u : Nat := q18h &&& q138
abbrev q96 : List Nat := q4x q138 q18g [1, 2, 6, 10, 11, 3]
def q101 : (Nat × Nat × List Nat × Nat × Nat) := (1, q138, q96, 6, q13u)
def q14f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585544cf38d4502481cc2ca1440c65d6081012 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qss : q179 1 q138 q96 q13u 6 := by
  apply q5 q14f qut
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q10v : Nat := 0x13013013
abbrev q137 : Nat := q18h &&& q10v
abbrev q98 : List Nat := q4x q10v q18g [0, 2, 6, 7, 10, 4]
def qvo : (Nat × Nat × List Nat × Nat × Nat) := (1, q10v, q98, 5, q137)
def q15g (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75b6975955134913ce2ca25934120719c404143098300 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrw : q179 1 q10v q98 q137 5 := by
  apply q5 q15g qsh
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q12g : Nat := 0x15555000
abbrev q11q : Nat := q18h &&& q12g
abbrev q9l : List Nat := q4x q12g q18g [2, 3, 6, 8, 10, 4]
def q16b : (Nat × Nat × List Nat × Nat × Nat) := (1, q12g, q9l, 5, q11q)
def q13i (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75b65755344f34b28920719a3941440dc416081018312 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv0 : q179 1 q12g q9l q11q 5 := by
  apply q5 q13i qsh
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qvr : Nat := 0x175d7
abbrev q13t : Nat := q18h &&& qvr
abbrev qc8 : List Nat := q4x qvr q18g [0, 1, 6, 7, 8, 10, 2]
def q10y : (Nat × Nat × List Nat × Nat × Nat) := (1, qvr, qc8, 7, q13t)
def q15p : List (Nat × Nat × List Nat × Nat × Nat) := [qvw, q14i, qw6, q16x, qx1]
def qsx : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 2, 8, 12, 16, 0, 0, 0, 0, 0, 6, 4, 10, 13, 14, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def qlt : (Nat × Nat) := (0x1c10050400810070300c0c050200c08070080802030000800, 11)
def qdt := q5r qc8 []
def qqf : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0xa40000844 0x14e09c4ce798b2827 6 3 7 3 1 3
def q11o : (Nat → Nat × Nat) := fun i => qir 3 10 0x39738cc32838538 i
def qz6 := qdn qvr 11 (qg7 qc8 0x1f038003c00030c1800f 0x122192c8800014939105 11) 6 q11o
def qlp := quk qvr qc8 6 1 q11o
def qfp : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qst := qp4 qfp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtf : qja qvr q13t 36 qst := q6u (by decide +kernel)
def quo := qd4 qvr q13t qsx (q7f q13t q15p) 6 qlp qst qqf qlt qz6
def qmq (token : Nat) : Bool :=
  let s := qjt qc8 6 1 token
  !q8o qdt s.2.2.1 || qu3 qvr q13t qsx (q7f q13t q15p) s ||
  q17e 6 qlp qst qqf 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qac : qmz 0 64 qmq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8s : qmz 64 64 qmq = true := by decide +kernel
theorem q47 : qmz 0 128 qmq = true := (@q4c 0 64 64 qmq qac q8s)
theorem qts : qbr qvr q13t qsx (q7f q13t q15p) qdt (q17e 6 qlp qst qqf 0) qc8 6 1 = true := q47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qkw : qmz 0 6 quo = true := by decide +kernel
theorem ql4 : qmz 0 6 quo = true := qkw
theorem quh : q17d q15p := qf3 (qf3 (qf3 (qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qug) qsh) qsf) qp9) qrn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrb : q179 1 qvr qc8 q13t 7 := by
  apply qhl _ _ _ _ qtf _ _ _ (q6h (by decide) qv2) quh _ qts ql4
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [q15p, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def qyw : Nat := 0x33cf3
abbrev q12h : Nat := q18h &&& qyw
abbrev q94 : List Nat := q4x qyw q18g [0, 1, 6, 7, 10, 11, 2]
def q164 : (Nat × Nat × List Nat × Nat × Nat) := (1, qyw, q94, 8, q12h)
def qw9 : List (Nat × Nat × List Nat × Nat × Nat) := [qvw, q16e, q16c, q128, qxy]
def qo1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 11, 12, 16, 0, 0, 0, 0, 0, 0, 6, 4, 10, 5, 13, 17, 6, 6, 6, 6, 6, 6], rfl⟩
def qky : (Nat × Nat) := (0x88401a10050400c1002040220c068300c0c02830220b0682c140b0302c0a0b0681c14070301c1a01050040a01020040c00028000800, 24)
def qdp := q5r q94 []
def qvi : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x8810008617e40007c10007a17430000007026e10000006c16630000000000000005c50000005825610005415024e10000004c10000004254010000003e1383361341000321000301284014 0x319345e069c310371a0300285c038a804150142cc4056668a40713c9b2693444050898d124a023328420687d8d8f01b1d0353803a6c070c8201801c2a020540a0b1949401220038400a4919a9101d1e03838048680889034120222cc74501a8803408020080402014020340c652140d4180901011640feb41fab83ee807bca0f5301e5403ba5076a60eb801bed0374006d400be6817a382e9703f26076300dc38178001f 12 5 12 6 1 5
def qzs : (Nat → Nat × Nat) := fun i => qir 6 18 0x1fc0934c40a2e034bc072e07e031029334a40a2a01ca41dc09369a4d26076025021328858d220348417c06366c0d9b0356c075b01c6c178004060071803f00ca5402854049403b00cd4d01d340a5001c34048d011340dc031d200d48011240d0802f00ca41035040a04012040d020110407c0 i
def q145 := qdn qyw 24 (qg7 q94 0xff8000007c00f800000003f8078007007f8000007f 0xc6624084c4122811294222401108843119a408841b 24) 7 qzs
def qn0 := quk qyw q94 7 1 qzs
def qfq (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d228b3ce18741124830d1050c2001 6 i.val)
def q48 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d228b3ce18741124830d1050c2001 6 i.val)
def qgs : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffcc30c, 0), (0x11, 1), (0x880, 5), (0x440, 7)], [(0x22, 1), (0x11000, 5), (0x22000, 7)])], qfq, q48)]
def qpq := qp4 qgs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quw : qja qyw q12h 36 qpq := q6u (by decide +kernel)
def qqt := qd4 qyw q12h qo1 (q7f q12h qw9) 51 qn0 qpq qvi qky q145
def qjl (token : Nat) : Bool :=
  let s := qjt q94 7 1 token
  !q8o qdp s.2.2.1 || qu3 qyw q12h qo1 (q7f q12h qw9) s ||
  q17e 51 qn0 qpq qvi 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9o : qmz 0 64 qjl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7x : qmz 64 64 qjl = true := by decide +kernel
theorem q7h : qmz 0 128 qjl = true := (@q4c 0 64 64 qjl q9o q7x)
theorem qrr : qbr qyw q12h qo1 (q7f q12h qw9) qdp (q17e 51 qn0 qpq qvi 0) q94 7 1 = true := q7h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qkx : qmz 0 16 qqt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qjc : qmz 16 16 qqt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qj3 : qmz 32 16 qqt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhn : qmz 48 3 qqt = true := by decide +kernel
theorem qh8 : qmz 0 51 qqt = true := (@q4c 0 32 19 qqt (@q4c 0 16 16 qqt qkx qjc) (@q4c 32 16 3 qqt qj3 qhn))
theorem ql8 : qmz 0 51 qqt = true := qh8
theorem qv9 : q17d qw9 := qf3 (qf3 (qf3 (qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qos) qqd) qut) qsq) qrn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqz : q179 1 qyw q94 q12h 8 := by
  apply qhl _ _ _ _ quw _ _ _ (q6h (by decide) qru) qv9 _ qrr ql8
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [qw9, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q172 : Nat := 0x3cf3c
abbrev q15o : Nat := q18h &&& q172
abbrev q9b : List Nat := q4x q172 q18g [0, 1, 8, 9, 10, 11, 2]
def q108 : (Nat × Nat × List Nat × Nat × Nat) := (1, q172, q9b, 8, q15o)
def q129 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65544d245034c38f2ca1c6209144040083 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqw : q179 1 q172 q9b q15o 8 := by
  apply q5 q129 qqz
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qx8 : Nat := 0x1c71c7
abbrev qyb : Nat := q18h &&& qx8
abbrev q9y : List Nat := q4x qx8 q18g [0, 1, 2, 6, 7, 8, 3]
def q12a : (Nat × Nat × List Nat × Nat × Nat) := (1, qx8, q9y, 7, qyb)
def q154 : List (Nat × Nat × List Nat × Nat × Nat) := [qxt, q16x]
def quu : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 7, 2, 8, 18, 20, 0, 0, 0, 0, 6, 13, 14, 19, 6, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def qn7 : (Nat × Nat) := (0x2614070502612030481c0c068300c0c030200c07070082601068040c00, 13)
def qdc := q5r q9y []
def qpl : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x8100007269610059005142002404 0xd934581428068a050301c331210c68a6523328431a9d8d04050101a703f301d920dc005e 8 3 12 4 1 3
def q12o : (Nat → Nat × Nat) := fun i => qir 4 16 0x7e0934d0760028a01aa06e0635163416246329331a43283028101a105e0 i
def q166 := qdn qx8 13 (qg7 q9y 0x78030500163e0870006000f 0x5011211486138a6284e2000 13) 6 q12o
def qjy := quk qx8 q9y 6 1 q12o
def qgd : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qnw := qp4 qgd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr5 : qja qx8 qyb 36 qnw := q6u (by decide +kernel)
def qrg := qd4 qx8 qyb quu (q7f qyb q154) 15 qjy qnw qpl qn7 q166
def qmj (token : Nat) : Bool :=
  let s := qjt q9y 6 1 token
  !q8o qdc s.2.2.1 || qu3 qx8 qyb quu (q7f qyb q154) s ||
  q17e 15 qjy qnw qpl 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9s : qmz 0 64 qmj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8k : qmz 64 64 qmj = true := by decide +kernel
theorem q5b : qmz 0 128 qmj = true := (@q4c 0 64 64 qmj q9s q8k)
theorem qs9 : qbr qx8 qyb quu (q7f qyb q154) qdc (q17e 15 qjy qnw qpl 0) q9y 6 1 = true := q5b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qld : qmz 0 15 qrg = true := by decide +kernel
theorem qm3 : qmz 0 15 qrg = true := qld
theorem qns : q17d q154 := qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qsh) qv1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qso : q179 1 qx8 q9y qyb 7 := by
  apply qhl _ _ _ _ qr5 _ _ _ (q6h (by decide) qva) qns _ qs9 qm3
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [q154, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q144 : Nat := 0x5d7017
abbrev q103 : Nat := q18h &&& q144
abbrev qbj : List Nat := q4x q144 q18g [0, 2, 6, 7, 8, 10, 3]
def qyr : (Nat × Nat × List Nat × Nat × Nat) := (1, q144, qbj, 7, q103)
def q13k : List (Nat × Nat × List Nat × Nat × Nat) := [qxu]
def qpy : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 2, 16, 18, 20, 0, 0, 0, 0, 0, 13, 14, 4, 19, 22, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def qjo : (Nat × Nat) := (0x2c14098501c140b04826120b0401c10068400810070301a0c070082601068040800, 15)
def qeb := q5r qbj []
def qr3 : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0xe40006201104 0x6c686ca0992882870f6a1e903c803b 7 3 11 3 1 3
def qwt : (Nat → Nat × Nat) := fun i => qir 4 15 0xf618d183d007906506c94414083b0 i
def q143 := qdn q144 15 (qg7 qbj 0x1f0001e07008000c30c41f8000f 0x1b8125209128492c00008dd0041 15) 6 qwt
def qjz := quk q144 qbj 6 1 qwt
def qgp : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qpb := qp4 qgp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpp : qja q144 q103 36 qpb := q6u (by decide +kernel)
def qs8 := qd4 q144 q103 qpy (q7f q103 q13k) 8 qjz qpb qr3 qjo q143
def qjw (token : Nat) : Bool :=
  let s := qjt qbj 6 1 token
  !q8o qeb s.2.2.1 || qu3 q144 q103 qpy (q7f q103 q13k) s ||
  q17e 8 qjz qpb qr3 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9r : qmz 0 64 qjw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8c : qmz 64 64 qjw = true := by decide +kernel
theorem q6o : qmz 0 128 qjw = true := (@q4c 0 64 64 qjw q9r q8c)
theorem qr9 : qbr q144 q103 qpy (q7f q103 q13k) qeb (q17e 8 qjz qpb qr3 0) qbj 6 1 = true := q6o
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qkv : qmz 0 8 qs8 = true := by decide +kernel
theorem qlf : qmz 0 8 qs8 = true := qkv
theorem qu8 : q17d q13k := qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qu7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt4 : q179 1 q144 qbj q103 7 := by
  apply qhl _ _ _ _ qpp _ _ _ (q6h (by decide) qt8) qu8 _ qr9 qlf
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [q13k, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def qvu : Nat := 0x5d75c0
abbrev q13h : Nat := q18h &&& qvu
abbrev qbc : List Nat := q4x qvu q18g [1, 2, 6, 7, 8, 10, 3]
def q13a : (Nat × Nat × List Nat × Nat × Nat) := (1, qvu, qbc, 8, q13h)
def q10u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d544f2c935014438c1ca0c22064d6040512 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qok : q179 1 qvu qbc q13h 8 := by
  apply q5 q10u qqz
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q148 : Nat := 0xac0aeb
abbrev q133 : Nat := q18h &&& q148
abbrev qcr : List Nat := q4x q148 q18g [0, 1, 6, 7, 9, 11, 3]
def q141 : (Nat × Nat × List Nat × Nat × Nat) := (1, q148, qcr, 7, q133)
def qyh (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585944503ce34b309187297215493105083001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qto : q179 1 q148 qcr q133 7 := by
  apply q5 qyh qrb
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qws : Nat := 0xb6db40
abbrev q11j : Nat := q18h &&& qws
abbrev qau : List Nat := q4x qws q18g [1, 2, 6, 8, 9, 11, 3]
def q15r : (Nat × Nat × List Nat × Nat × Nat) := (1, qws, qau, 7, q11j)
def qzv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da65859340d28714b1091880d108f30e057015494 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsm : q179 1 qws qau q11j 7 := by
  apply q5 qzv qrb
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q14h : Nat := 0xcc0cf3
abbrev qz7 : Nat := q18h &&& q14h
abbrev qaq : List Nat := q4x q14h q18g [0, 1, 6, 7, 10, 11, 3]
def qzu : (Nat × Nat × List Nat × Nat × Nat) := (1, q14h, qaq, 7, qz7)
def qwa : List (Nat × Nat × List Nat × Nat × Nat) := [qxg, q13p]
def qs4 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 11, 18, 0, 0, 0, 0, 0, 0, 0, 6, 4, 10, 5, 19, 22, 23, 6, 6, 6, 6, 6], rfl⟩
def qjr : (Nat × Nat) := (0xb8482c12098480c120b82c140b0282c26070501c2601028040801030000800, 14)
def qeg := q5r qaq []
def qvj : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x2a000844 0x593440111034606f306e206d002f 6 3 12 3 1 3
def qyn : (Nat → Nat × Nat) := fun i => qir 3 15 0xde24d2008c06e00da00d08178 i
def qym := qdn q14h 14 (qg7 qaq 0x3c000e0000001f3c030f8001f 0x3a508a211252140402148808d 14) 6 qyn
def qly := quk q14h qaq 6 1 qyn
def qgm : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qvd := qp4 qgm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qps : qja q14h qz7 36 qvd := q6u (by decide +kernel)
def qqn := qd4 q14h qz7 qs4 (q7f qz7 qwa) 7 qly qvd qvj qjr qym
def qm6 (token : Nat) : Bool :=
  let s := qjt qaq 6 1 token
  !q8o qeg s.2.2.1 || qu3 q14h qz7 qs4 (q7f qz7 qwa) s ||
  q17e 7 qly qvd qvj 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa6 : qmz 0 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7y : qmz 64 64 qm6 = true := by decide +kernel
theorem q4o : qmz 0 128 qm6 = true := (@q4c 0 64 64 qm6 qa6 q7y)
theorem qs3 : qbr q14h qz7 qs4 (q7f qz7 qwa) qeg (q17e 7 qly qvd qvj 0) qaq 6 1 = true := q4o
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qk0 : qmz 0 7 qqn = true := by decide +kernel
theorem qlc : qmz 0 7 qqn = true := qk0
theorem qud : q17d qwa := qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qvh) qoo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qog : q179 1 q14h qaq qz7 7 := by
  apply qhl _ _ _ _ qps _ _ _ (q6h (by decide) qnv) qud _ qs3 qlc
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [qwa, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q13r : Nat := 0xcf3cc0
abbrev qzz : Nat := q18h &&& q13r
abbrev qbe : List Nat := q4x q13r q18g [1, 2, 6, 7, 10, 11, 3]
def q14u : (Nat × Nat × List Nat × Nat × Nat) := (1, q13r, qbe, 7, qzz)
def q12w : List (Nat × Nat × List Nat × Nat × Nat) := [q12e, q101, qxy, q11x, q105]
def qr1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[12, 7, 16, 11, 18, 12, 12, 12, 12, 12, 12, 12, 6, 13, 10, 17, 19, 22, 23, 6, 6, 6, 6, 6], rfl⟩
def qlk : (Nat × Nat) := (0x2e120b0480c120b0402210050401a0c030302e0b0502c0c0b, 11)
def qd7 := q5r qbe []
def qsl : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x49010403900c5104 0x112686628118e08ca06c52131e382b9415880aa0017 7 3 12 4 1 3
def q15n : (Nat → Nat × Nat) := fun i => qir 4 16 0x934805706286056005506291328231e10170 i
def q122 := qdn q13r 11 (qg7 qbe 0x1c00038e0001c607c007 0x1a12222a20204242812b 11) 6 q15n
def qm1 := quk q13r qbe 6 1 q15n
def qgn : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qqc := qp4 qgn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsw : qja q13r qzz 36 qqc := q6u (by decide +kernel)
def qq9 := qd4 q13r qzz qr1 (q7f qzz q12w) 9 qm1 qqc qsl qlk q122
def qn4 (token : Nat) : Bool :=
  let s := qjt qbe 6 1 token
  !q8o qd7 s.2.2.1 || qu3 q13r qzz qr1 (q7f qzz q12w) s ||
  q17e 9 qm1 qqc qsl 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qao : qmz 0 64 qn4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8a : qmz 64 64 qn4 = true := by decide +kernel
theorem q72 : qmz 0 128 qn4 = true := (@q4c 0 64 64 qn4 qao q8a)
theorem quz : qbr q13r qzz qr1 (q7f qzz q12w) qd7 (q17e 9 qm1 qqc qsl 0) qbe 6 1 = true := q72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qm4 : qmz 0 9 qq9 = true := by decide +kernel
theorem qlr : qmz 0 9 qq9 = true := qm4
theorem qoc : q17d q12w := qf3 (qf3 (qf3 (qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qqq) qtm) qos) qss) qrv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsp : q179 1 q13r qbe qzz 7 := by
  apply qhl _ _ _ _ qsw _ _ _ (q6h (by decide) qqo) qoc _ quz qlr
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [q12w, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q10h : Nat := 0xd75d40
abbrev q16i : Nat := q18h &&& q10h
abbrev qb4 : List Nat := q4x q10h q18g [1, 2, 6, 8, 10, 11, 3]
def q10f : (Nat × Nat × List Nat × Nat × Nat) := (1, q10h, qb4, 8, q16i)
def q14x (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585533cd24745014438c2ca0c22065d6040512 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq3 : q179 1 q10h qb4 q16i 8 := by
  apply q5 q14x qqz
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q173 : Nat := 0x130134d3
abbrev qy5 : Nat := q18h &&& q173
abbrev qc5 : List Nat := q4x q173 q18g [0, 1, 2, 6, 7, 10, 4]
def q167 : (Nat × Nat × List Nat × Nat × Nat) := (1, q173, qc5, 7, qy5)
def q14s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75b6975955134913ce2c725934120a15c4040c6098300 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtr : q179 1 q173 qc5 qy5 7 := by
  apply q5 q14s qrb
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qzx : Nat := 0x15015555
abbrev q130 : Nat := q18h &&& qzx
abbrev q8z : List Nat := q4x qzx q18g [0, 1, 2, 6, 8, 10, 4]
def q16s : (Nat × Nat × List Nat × Nat × Nat) := (1, qzx, q8z, 7, q130)
def q102 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75b6575955134913cd2c825a3821ca15c4040c6058300 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpv : q179 1 qzx q8z q130 7 := by
  apply q5 q102 qrb
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qzg : Nat := 0x16596016
abbrev q11r : Nat := q18h &&& qzg
abbrev qbt : List Nat := q4x qzg q18g [0, 2, 3, 7, 8, 10, 4]
def q13s : (Nat × Nat × List Nat × Nat × Nat) := (1, qzg, qbt, 7, q11r)
def qzt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75b61755265344f34169430b3827162894042071850c0 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp8 : q179 1 qzg qbt q11r 7 := by
  apply q5 qzt qsp
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q16a : Nat := 0x16596580
abbrev q10s : Nat := q18h &&& q16a
abbrev qcd : List Nat := q4x q16a q18g [1, 2, 3, 7, 8, 10, 4]
def qzn : (Nat × Nat × List Nat × Nat × Nat) := (1, q16a, qcd, 7, q10s)
def q14y (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75b61755265344f34769430b38871624640a1440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qov : q179 1 q16a qcd q10s 7 := by
  apply q5 q14y qsp
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q15m : Nat := 0x175c0017
abbrev q163 : Nat := q18h &&& q15m
abbrev q8t : List Nat := q4x q15m q18g [0, 3, 6, 7, 8, 10, 4]
def qvv : (Nat × Nat × List Nat × Nat × Nat) := (1, q15m, q8t, 7, q163)
def qx2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75b5d54503d63944d235c31a6582ca2481c61440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq8 : q179 1 q15m q8t q163 7 := by
  apply q5 qx2 qt4
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q12u : Nat := 0x2b000aeb
abbrev q12z : Nat := q18h &&& q12u
abbrev qbf : List Nat := q4x q12u q18g [0, 1, 6, 7, 9, 11, 4]
def q10w : (Nat × Nat × List Nat × Nat × Nat) := (1, q12u, qbf, 7, q12z)
def q112 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de71a5d65544d24503ce34b30918729d21b619105083001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs0 : q179 1 q12u qbf q12z 7 := by
  apply q5 q112 qrb
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q142 : Nat := 0x32032cb2
abbrev q14j : Nat := q18h &&& q142
abbrev qc3 : List Nat := q4x q142 q18g [0, 1, 2, 7, 10, 11, 4]
def q15u : (Nat × Nat × List Nat × Nat × Nat) := (1, q142, qc3, 7, q14j)
def q14p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de6da61759574551344b64148f34770438c40a248183080 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qod : q179 1 q142 qc3 q14j 7 := by
  apply q5 q14p qsp
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qx9 : Nat := 0x35000d75
abbrev q106 : Nat := q18h &&& qx9
abbrev qc9 : List Nat := q4x qx9 q18g [0, 1, 6, 8, 10, 11, 4]
def q10o : (Nat × Nat × List Nat × Nat × Nat) := (1, qx9, qc9, 8, q106)
def q155 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de6d95d65544d24503ce75c34c6982ca2472061440c1080 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrh : q179 1 qx9 qc9 q106 8 := by
  apply q5 q155 qqz
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q13w : Nat := 0x5d75d7
abbrev qxh : Nat := q18h &&& q13w
abbrev qbg : List Nat := q4x q13w q18g [0, 1, 2, 6, 7, 8, 10, 3]
def q16o : (Nat × Nat × List Nat × Nat × Nat) := (1, q13w, qbg, 9, qxh)
def q15y : List (Nat × Nat × List Nat × Nat × Nat) := [q13a, q10y, q12a, qyr, qvw, q14i, qxu, qw6, qzf]
def qrd : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 7, 2, 8, 16, 18, 20, 0, 0, 0, 6, 13, 14, 4, 10, 19, 22, 6, 6, 6, 6, 6], rfl⟩
def qkh : (Nat × Nat) := (0xb0502614070501414030502c12098481c12030482c10070401a10050400c1002040260c070301a0c030302c08098201c08050200c080981c1a070501c0c07070082601068040801030000800, 34)
def qdq := q5r qbg []
def qtz : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x88400211000001045f18007a2001e0bb1000001d0b735d200168800000ac9418004a6001208000008c4fa1c332600000172000000a90000004c8728c20002c4000a10002442a005 0x1698e270285606898071280e2dc40520509007159a0290104a020964d13e202634048020cbd318e263064c5e66ab8ca5618e2a040500688c0a0f01a1f9353c06a8650101a09d034326526c0d8b00919c402d8806b100c194970282a02444c74700e0b01220650340a05008116402068038cd0681a8b640140804d90091a08f3291805024048318e020100c68010cd41020073410a63a0cc700809220fe381ec503b8406f000be 11 4 12 6 1 4
def qzk : (Nat → Nat × Nat) := fun i => qir 6 18 0x3d323c4c8d93233358cca63c40b4c723340ac1023010a40d23c4090d0249349404240288c3f8094074d05d935780d5e034743d800366f1015c4064ca55028571016012543b8064024d04964040d01032924cd0d035340a0964028100a01224378034104d00631d04cd4431c041002012042f80 i
def q14d := qdn q13w 34 (qg7 qbg 0xff800000001f80000f8001f080000003dc0781e000c01ff800000001ff000000003f 0xc64118842512848852120840810845231808842110884c31128188c2330800080005 34) 8 qzk
def ql0 := quk q13w qbg 8 1 qzk
def qgr : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qq4 := qp4 qgr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp7 : qja q13w qxh 36 qq4 := q6u (by decide +kernel)
def qth := qd4 q13w qxh qrd (q7f qxh q15y) 51 ql0 qq4 qtz qkh q14d
def qlx (token : Nat) : Bool :=
  let s := qjt qbg 8 1 token
  !q8o qdq s.2.2.1 || qu3 q13w qxh qrd (q7f qxh q15y) s ||
  q17e 51 ql0 qq4 qtz 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbh : qmz 0 64 qlx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7q : qmz 64 64 qlx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4a : qmz 128 64 qlx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4h : qmz 192 64 qlx = true := by decide +kernel
theorem q6k : qmz 0 256 qlx = true := (@q4c 0 128 128 qlx (@q4c 0 64 64 qlx qbh q7q) (@q4c 128 64 64 qlx q4a q4h))
theorem qsg : qbr q13w qxh qrd (q7f qxh q15y) qdq (q17e 51 ql0 qq4 qtz 0) qbg 8 1 = true := q6k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnh : qmz 0 16 qth = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qiu : qmz 16 16 qth = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhu : qmz 32 16 qth = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhw : qmz 48 3 qth = true := by decide +kernel
theorem qfi : qmz 0 51 qth = true := (@q4c 0 32 19 qth (@q4c 0 16 16 qth qnh qiu) (@q4c 32 16 3 qth qhu qhw))
theorem qju : qmz 0 51 qth = true := qfi
theorem qu9 : q17d q15y := qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qu4) qsf) qu7) qp9) qrn) qt4) qso) qrb) qok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnq : q179 1 q13w qbg qxh 9 := by
  apply qhl _ _ _ _ qp7 _ _ _ (q6h (by decide) qtc) qu9 _ qsg qju
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [q15y, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q14l : Nat := 0xcf3cf3
abbrev q15l : Nat := q18h &&& q14l
abbrev qaj : List Nat := q4x q14l q18g [0, 1, 2, 6, 7, 10, 11, 3]
def q10z : (Nat × Nat × List Nat × Nat × Nat) := (1, q14l, qaj, 9, q15l)
def q12y : List (Nat × Nat × List Nat × Nat × Nat) := [q164, qzu, q14u, q12e, qxg, q101, q16y, q156, qxy, qw2, q14z]
def qqm : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 7, 16, 11, 18, 0, 0, 0, 0, 0, 6, 13, 4, 10, 5, 17, 19, 22, 23, 6, 6, 6], rfl⟩
def qle : (Nat × Nat) := (0x2c12098480c12020482c10088401a10050400c10028400810088301a0c030300a0c0b82c220b0502c0c0b0282c080b0981c1a070501c0c07098042201068041401028040801088000c00028000800, 35)
def qeu := q5r qaj []
def qou : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x9419139010000008f18c30000008b10000000008928810008718527ba7a10007910007817537410007130000006d40006b26a16820000006620000000006330000006125895710005435220005024f14d20000000000004940000004720000004523c93843713433312f42e12b32922722612422310002210000001b71830001710001610001511140000000000e3059005 0x5b3345a334540345101c53034500105b3405a3284f01c57340543285331c500285001c513284f0345f64c5e6345d6285c34d5934058335563255504c520404e028490104b02a490344c3354a334480124593445940436404062843629420363c01e35012406343b01c3802837028340103c3403b31c3931e3803537011356403401c4694144935416403f62a3e3413d31d3a02a360283301230934309402904024028280402301c2d01e21012270402604020010296292831e2701d26011246342331c216282001c319412f9352e62a2c6282b3292a31d250402202a1f0121c9341a634186280c0400b0341c940140400a028090341a635130340801e040120703418640120400601c0f040030100e040020100b634093291102a073341101c0c63514629133281231e100360f0290e0110b628093280731c0b63409634073340c9400a634083340631c04634030340201c1d9411b935196341762a163351531d0d0400502a010124d07f470773206f1e05f0003f 12 4 12 7 1 4
def qwc : (Nat → Nat × Nat) := fun i => qir 7 19 0x64c9cc69398a271a6ce340b465168d02719ace340ae64b3813271945331ca608138ca2780e500349e051381fc019ac802a96669200d248094807701282ce5022c9ab36298406d099019b1a4062a66682ccc7599a03b31c76054ccc79b81ab70116e050cd901a00e34012660de02504fca0309353ec547c0796b141f3293e63a7d8a5318f2601d4c02298100fb1a2331c460547d8a1000e200123e0be025040ca01c93502c6a698d00b201862a0266a04c740b148e3281c63c38070881b0e0291c022381000ca00663416c68198d0499a063340e638180a80b1a020340403808048081f80 i
def q14m := qdn q14l 35 (qg7 qaj 0xf000000000003f00003f800000000003ff0f01e0001e1ffc000000007fe000000003ff 0xc8010440008a7204aa64812428a104032802084208080c31046208611862208310c033 35) 8 qwc
def qkn := quk q14l qaj 8 1 qwc
def qh1 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qum := qp4 qh1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnp : qja q14l q15l 36 qum := q6u (by decide +kernel)
def qqv := qd4 q14l q15l qqm (q7f q15l q12y) 96 qkn qum qou qle q14m
def qmr (token : Nat) : Bool :=
  let s := qjt qaj 8 1 token
  !q8o qeu s.2.2.1 || qu3 q14l q15l qqm (q7f q15l q12y) s ||
  q17e 96 qkn qum qou 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9j : qmz 0 64 qmr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8p : qmz 64 64 qmr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5f : qmz 128 64 qmr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q54 : qmz 192 64 qmr = true := by decide +kernel
theorem q77 : qmz 0 256 qmr = true := (@q4c 0 128 128 qmr (@q4c 0 64 64 qmr q9j q8p) (@q4c 128 64 64 qmr q5f q54))
theorem qnr : qbr q14l q15l qqm (q7f q15l q12y) qeu (q17e 96 qkn qum qou 0) qaj 8 1 = true := q77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qlj : qmz 0 16 qqv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qi5 : qmz 16 16 qqv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qj1 : qmz 32 16 qqv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhe : qmz 48 16 qqv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qio : qmz 64 16 qqv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qjg : qmz 80 16 qqv = true := by decide +kernel
theorem qgy : qmz 0 96 qqv = true := (@q4c 0 48 48 qqv (@q4c 0 16 32 qqv qlj (@q4c 16 16 16 qqv qi5 qj1)) (@q4c 48 16 32 qqv qhe (@q4c 64 16 16 qqv qio qjg)))
theorem qjq : qmz 0 96 qqv = true := qgy
theorem qoq : q17d q12y := qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) quv) qry) qos) qs5) qra) qss) qoo) qrv) qsp) qog) qqz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv6 : q179 1 q14l qaj q15l 9 := by
  apply qhl _ _ _ _ qnp _ _ _ (q6h (by decide) qs1) qoq _ qnr qjq
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [q12y, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q12l : Nat := 0xebaeba
abbrev qxc : Nat := q18h &&& q12l
abbrev qb9 : List Nat := q4x q12l q18g [0, 1, 2, 7, 9, 10, 11, 3]
def qzj : (Nat × Nat × List Nat × Nat × Nat) := (1, q12l, qb9, 9, qxc)
def q11l (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c6da6585d65124d545038c34f2ca2061c9144080043 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqu : q179 1 q12l qb9 qxc 9 := by
  apply q5 q11l qv6
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q151 : Nat := 0x175c05d7
abbrev qy3 : Nat := q18h &&& q151
abbrev qbs : List Nat := q4x q151 q18g [0, 1, 3, 6, 7, 8, 10, 4]
def q15w : (Nat × Nat × List Nat × Nat × Nat) := (1, q151, qbs, 9, qy3)
def qxf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75b5d54503d63944d235c31a6582ca2481c61440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo7 : q179 1 q151 qbs qy3 9 := by
  apply q5 qxf qnq
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q10a : Nat := 0x175d7017
abbrev qvz : Nat := q18h &&& q10a
abbrev q99 : List Nat := q4x q10a q18g [0, 2, 3, 6, 7, 8, 10, 4]
def q12d : (Nat × Nat × List Nat × Nat × Nat) := (1, q10a, q99, 8, qvz)
def qx0 : List (Nat × Nat × List Nat × Nat × Nat) := [qyr, q13s, qvv, q11z, qvo, q16b]
def qqh : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 18, 1, 2, 20, 16, 24, 28, 0, 0, 0, 13, 19, 14, 4, 22, 25, 26, 13, 13, 13, 13, 13], rfl⟩
def qkk : (Nat × Nat) := (0xd070321c0b070081c0d06032180d05026140b04826120d0083201098040800, 14)
def qde := q5r q99 []
def qsb : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x1 0x75 2 1 7 1 1 1
def q11b : (Nat → Nat × Nat) := fun i => qir 1 8 0xea i
def qx7 := qdn q10a 14 (qg7 q99 0xfc03c0003200060cc40f0000000f 0xce30c218a2115600008720000401 14) 7 q11b
def qkl := quk q10a q99 7 1 q11b
def qg1 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qt0 := qp4 qg1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqb : qja q10a qvz 36 qt0 := q6u (by decide +kernel)
def qo4 := qd4 q10a qvz qqh (q7f qvz qx0) 1 qkl qt0 qsb qkk qx7
def qko (token : Nat) : Bool :=
  let s := qjt q99 7 1 token
  !q8o qde s.2.2.1 || qu3 q10a qvz qqh (q7f qvz qx0) s ||
  q17e 1 qkl qt0 qsb 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcg : qmz 0 64 qko = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8f : qmz 64 64 qko = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5y : qmz 128 64 qko = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52 : qmz 192 64 qko = true := by decide +kernel
theorem q5h : qmz 0 256 qko = true := (@q4c 0 128 128 qko (@q4c 0 64 64 qko qcg q8f) (@q4c 128 64 64 qko q5y q52))
theorem qrk : qbr q10a qvz qqh (q7f qvz qx0) qde (q17e 1 qkl qt0 qsb 0) q99 7 1 = true := q5h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qla : qmz 0 1 qo4 = true := by decide +kernel
theorem qn1 : qmz 0 1 qo4 = true := qla
theorem qpz : q17d qx0 := qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qv0) qrw) qnn) qq8) qp8) qt4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qun : q179 1 q10a q99 qvz 8 := by
  apply qhl _ _ _ _ qqb _ _ _ (q6h (by decide) qt3) qpz _ qrk qn1
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [qx0, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def qyc : Nat := 0x5c05d75c0
abbrev qyq : Nat := q18h &&& qyc
abbrev q9m : List Nat := q4x qyc q18g [1, 2, 3, 6, 7, 8, 10, 5]
def qvy : (Nat × Nat × List Nat × Nat × Nat) := (1, qyc, q9m, 9, qyq)
def q16g (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e175c6da6585d544f7e22c981e35014438c1ca0c22064d6040512 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu5 : q179 1 qyc q9m qyq 9 := by
  apply q5 q16g qv6
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qxn : Nat := 0xd40d75d40
abbrev q10l : Nat := q18h &&& qxn
abbrev q8v : List Nat := q4x qxn q18g [1, 2, 3, 6, 8, 10, 11, 5]
def q11g : (Nat × Nat × List Nat × Nat × Nat) := (1, qxn, q8v, 9, q10l)
def q13y (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x85f75c6da6585533cd8e224781e45014438c2ca0c22065d6040512 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrz : q179 1 qxn q8v q10l 9 := by
  apply q5 q13y qv6
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qvp : Nat := 0xe8003aeba
abbrev qz8 : Nat := q18h &&& qvp
abbrev q9w : List Nat := q4x qvp q18g [0, 1, 2, 7, 9, 10, 11, 5]
def q16p : (Nat × Nat × List Nat × Nat × Nat) := (1, qvp, q9w, 9, qz8)
def q10n (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x81e75c6da6585d65548e24d27e145038c34f2ca2061c9144080043 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qre : q179 1 qvp q9w qz8 9 := by
  apply q5 q10n qv6
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def qxj : Nat := 0xbefbef
abbrev qzi : Nat := q18h &&& qxj
abbrev q9a : List Nat := q4x qxj q18g [0, 1, 2, 6, 7, 8, 9, 11, 3]
def qz2 : (Nat × Nat × List Nat × Nat × Nat) := (1, qxj, q9a, 9, qzi)
def qwz : List (Nat × Nat × List Nat × Nat × Nat) := [q12a, q141, q15r]
def qrp : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 7, 2, 8, 3, 15, 11, 18, 20, 21, 6, 13, 14, 9, 5, 17, 19, 23, 6, 6, 6, 6], rfl⟩
def qlb : (Nat × Nat) := (0x0, 0)
def qef := q5r q9a []
def quf : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x0 0x0 2 1 1 1 1 1
def qyk : (Nat → Nat × Nat) := fun _ => (0,0)
def qzp := qdn qxj 0 (qg7 q9a 0x0 0x0 0) 8 qyk
def qji := quk qxj q9a 8 1 qyk
def qg8 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qrm := qp4 qg8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt2 : qja qxj qzi 36 qrm := q6u (by decide +kernel)
def qub := qd4 qxj qzi qrp (q7f qzi qwz) 0 qji qrm quf qlb qzp
def qml (token : Nat) : Bool :=
  let s := qjt q9a 8 1 token
  !q8o qef s.2.2.1 || qu3 qxj qzi qrp (q7f qzi qwz) s ||
  q17e 0 qji qrm quf 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qch : qmz 0 64 qml = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8d : qmz 64 64 qml = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4z : qmz 128 64 qml = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4p : qmz 192 64 qml = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q42 : qmz 256 64 qml = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q51 : qmz 320 64 qml = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64 : qmz 384 64 qml = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5l : qmz 448 64 qml = true := by decide +kernel
theorem q5m : qmz 0 512 qml = true := (@q4c 0 256 256 qml (@q4c 0 128 128 qml (@q4c 0 64 64 qml qch q8d) (@q4c 128 64 64 qml q4z q4p)) (@q4c 256 128 128 qml (@q4c 256 64 64 qml q42 q51) (@q4c 384 64 64 qml q64 q5l)))
theorem qrl : qbr qxj qzi qrp (q7f qzi qwz) qef (q17e 0 qji qrm quf 0) q9a 8 1 = true := q5m
theorem qk8 : qmz 0 0 qub = true := rfl
theorem qpf : q17d qwz := qf3 (qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qsm) qto) qso
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtx : q179 1 qxj q9a qzi 9 := by
  apply qhl _ _ _ _ qt2 _ _ _ (q6h (by decide) qvm) qpf _ qrl qk8
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [qwz, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def qzr : Nat := 0x175d75d7
abbrev q10x : Nat := q18h &&& qzr
abbrev qby : List Nat := q4x qzr q18g [0, 1, 2, 3, 6, 7, 8, 10, 4]
def q15t : (Nat × Nat × List Nat × Nat × Nat) := (1, qzr, qby, 10, q10x)
def q13q : List (Nat × Nat × List Nat × Nat × Nat) := [q16o, q15w, q13a, q12d, q12a, q167, q16s, qzn, qxx, q140, q11z]
def qsy : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 18, 1, 7, 2, 8, 20, 16, 24, 28, 0, 6, 13, 19, 14, 4, 10, 22, 25, 26, 6, 6, 6], rfl⟩
def qk9 : (Nat × Nat) := (0x341c0c8702c1c05070081c0d06032180d0502c14098502c12098480c12030303408050200c080c81c14070301c3402020083201098040801030000800, 27)
def qd0 := q5r qby []
def qoa : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x119004280101003e5b8006500182005ca8d160040800f2003896c00511a0005205 0x698a1a64258071801e58ca1b94e658d17628540a119343c0a119343e4d92c4242508e0282e4d09628100a0b9341c0707336264d8863718078493633108a942158a03028058d140fb4c3acd0db082ec007b 9 3 12 5 1 3
def qw7 : (Nat → Nat × Nat) := fun i => qir 5 17 0x94eab21698d2a03d8628a994580a2a1f600eb06213a4d23284e93678143836c188439345ca10e4d8cc6e6336380f198a0726c4028185d818d020f60 i
def qzh := qdn qzr 27 (qg7 qby 0x7f00000f80000003871800001ce031e00301f80000008000000fc0000007f 0x638125038a124b0a0410109410c000648220f001000000004036c10400025 27) 9 qw7
def qkf := quk qzr qby 9 1 qw7
def qgf : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qtq := qp4 qgf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu0 : qja qzr q10x 36 qtq := q6u (by decide +kernel)
def qp3 := qd4 qzr q10x qsy (q7f q10x q13q) 28 qkf qtq qoa qk9 qzh
def qlw (token : Nat) : Bool :=
  let s := qjt qby 9 1 token
  !q8o qd0 s.2.2.1 || qu3 qzr q10x qsy (q7f q10x q13q) s ||
  q17e 28 qkf qtq qoa 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbp : qmz 0 64 qlw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7w : qmz 64 64 qlw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q43 : qmz 128 64 qlw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q78 : qmz 192 64 qlw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4d : qmz 256 64 qlw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q49 : qmz 320 64 qlw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q57 : qmz 384 64 qlw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5g : qmz 448 64 qlw = true := by decide +kernel
theorem q4s : qmz 0 512 qlw = true := (@q4c 0 256 256 qlw (@q4c 0 128 128 qlw (@q4c 0 64 64 qlw qbp q7w) (@q4c 128 64 64 qlw q43 q78)) (@q4c 256 128 128 qlw (@q4c 256 64 64 qlw q4d q49) (@q4c 384 64 64 qlw q57 q5g)))
theorem qtl : qbr qzr q10x qsy (q7f q10x q13q) qd0 (q17e 28 qkf qtq qoa 0) qby 9 1 = true := q4s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qku : qmz 0 16 qp3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qi3 : qmz 16 12 qp3 = true := by decide +kernel
theorem qg2 : qmz 0 28 qp3 = true := (@q4c 0 16 12 qp3 qku qi3)
theorem qll : qmz 0 28 qp3 = true := qg2
theorem qoh : q17d q13q := qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qnn) qvk) qur) qov) qpv) qtr) qso) qun) qok) qo7) qnq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvf : q179 1 qzr qby q10x 10 := by
  apply qhl _ _ _ _ qu0 _ _ _ (q6h (by decide) qp1) qoh _ qtl qll
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [q13q, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q12n : Nat := 0x5c05d75d7
abbrev q10j : Nat := q18h &&& q12n
abbrev q9p : List Nat := q4x q12n q18g [0, 1, 2, 3, 6, 7, 8, 10, 5]
def q10k : (Nat × Nat × List Nat × Nat × Nat) := (1, q12n, q9p, 10, q10j)
def qwp : List (Nat × Nat × List Nat × Nat × Nat) := [q16o, qvy]
def qpo : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 18, 1, 7, 2, 8, 20, 16, 30, 0, 0, 6, 13, 19, 14, 4, 10, 22, 31, 32, 34, 6, 6], rfl⟩
def qng : (Nat × Nat) := (0x0, 0)
def qd1 := q5r q9p []
def qrt : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x0 0x0 2 1 1 1 1 1
def qx3 : (Nat → Nat × Nat) := fun _ => (0,0)
def q15v := qdn q12n 0 (qg7 q9p 0x0 0x0 0) 9 qx3
def qks := quk q12n q9p 9 1 qx3
def qfy : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qq0 := qp4 qfy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtd : qja q12n q10j 36 qq0 := q6u (by decide +kernel)
def qop := qd4 q12n q10j qpo (q7f q10j qwp) 0 qks qq0 qrt qng q15v
def qmc (token : Nat) : Bool :=
  let s := qjt q9p 9 1 token
  !q8o qd1 s.2.2.1 || qu3 q12n q10j qpo (q7f q10j qwp) s ||
  q17e 0 qks qq0 qrt 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qb2 : qmz 0 64 qmc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q89 : qmz 64 64 qmc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q75 : qmz 128 64 qmc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4w : qmz 192 64 qmc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6g : qmz 256 64 qmc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4n : qmz 320 64 qmc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5i : qmz 384 64 qmc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q79 : qmz 448 64 qmc = true := by decide +kernel
theorem q4r : qmz 0 512 qmc = true := (@q4c 0 256 256 qmc (@q4c 0 128 128 qmc (@q4c 0 64 64 qmc qb2 q89) (@q4c 128 64 64 qmc q75 q4w)) (@q4c 256 128 128 qmc (@q4c 256 64 64 qmc q6g q4n) (@q4c 384 64 64 qmc q5i q79)))
theorem qp0 : qbr q12n q10j qpo (q7f q10j qwp) qd1 (q17e 0 qks qq0 qrt 0) q9p 9 1 = true := q4r
theorem qnl : qmz 0 0 qop = true := rfl
theorem qr0 : q17d qwp := qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qu5) qnq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvc : q179 1 q12n q9p q10j 10 := by
  apply qhl _ _ _ _ qtd _ _ _ (q6h (by decide) qr7) qr0 _ qp0 qnl
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [qwp, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q120 : Nat := 0xbc0bc0bef
abbrev q10b : Nat := q18h &&& q120
abbrev q9v : List Nat := q4x q120 q18g [0, 1, 3, 6, 7, 8, 9, 11, 5]
def q146 : (Nat × Nat × List Nat × Nat × Nat) := (1, q120, q9v, 9, q10b)
def q159 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x89d71b6996164503ce5cd5544d28cc8607de2ca2481c61440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo3 : q179 1 q120 q9v q10b 9 := by
  apply q5 q159 qtx
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q113 : Nat := 0xffffff
abbrev qy0 : Nat := q18h &&& q113
abbrev qcj : List Nat := q4x q113 q18g [0, 1, 2, 6, 7, 8, 9, 10, 11, 3]
def q15f : (Nat × Nat × List Nat × Nat × Nat) := (1, q113, qcj, 11, qy0)
def q14n : List (Nat × Nat × List Nat × Nat × Nat) := [q16o, qzj, qz2, q164, q108, q13a, q10f, qyr, q141, qwv, qy2, q15b]
def qv3 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 7, 2, 8, 3, 15, 16, 11, 18, 20, 6, 13, 14, 9, 4, 10, 5, 17, 19, 22, 23, 6], rfl⟩
def qjp : (Nat × Nat) := (0x2e150b05426150b8502c14098501c140b0402210068401410020401c0f088301a0c0b82c220b0482c0a0b0b0201c080302008080981c1a070481c08070480c2602070082601068040a01028000800, 35)
def qd3 := q5r qcj []
def qsr : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x7c80076c0070c006e5b100000688006100000172519394c4000000046c00444f400000000e2000cb2e8002a8000009a20c001ac001840000052000490b005 0x5ec68b4cd57ca62602846038b7161281a22028506689ccd14320a731e5529aa58a9319a2503546668880d5862c2e64058682acd01201a21028380526c0d0ee269c94c3609866504fca61e04d3406a600d0ab209431e2d2984c0a0900e0f3341a0203cd3060080d04c1806840d34719a8b01212084140d01008070360a06a100ac1020083410c6800c0d00809203b72e76c44ed451d9801b7 10 3 12 6 1 3
def qz1 : (Nat → Nat × Nat) := fun i => qir 6 18 0x3162194cbd9021c58b4d06134086536562a95906731e9ccd25035940d21334880d6202884edc094c601358c4d6e531b04c6c0d58941640d183b602531264150c7940284807123b500d34b34c3ccd4b04c300d0c0122cecc004224d0410361cd001035100ac4034041002012046dc0 i
def q13e := qdn q113 35 (qg7 qcj 0x3f80000000000f000001f000001c0100020078007830000000f1c00060000603fc000000007ff800000000ff 0x3f40444284842d0006493012202000080a0008202010122100c58000004000059d110a000811140000811107 35) 10 qz1
def qmn := quk q113 qcj 10 1 qz1
def qfl : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qoy := qp4 qfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnx : qja q113 qy0 36 qoy := q6u (by decide +kernel)
def qpn := qd4 q113 qy0 qv3 (q7f qy0 q14n) 49 qmn qoy qsr qjp q13e
def qkj (token : Nat) : Bool :=
  let s := qjt qcj 10 1 token
  !q8o qd3 s.2.2.1 || qu3 q113 qy0 qv3 (q7f qy0 q14n) s ||
  q17e 49 qmn qoy qsr 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qad : qmz 0 64 qkj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q81 : qmz 64 64 qkj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q76 : qmz 128 64 qkj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7b : qmz 192 64 qkj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5p : qmz 256 64 qkj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6s : qmz 320 64 qkj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5e : qmz 384 64 qkj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q44 : qmz 448 64 qkj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4m : qmz 512 64 qkj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5v : qmz 576 64 qkj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4i : qmz 640 64 qkj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5z : qmz 704 64 qkj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4t : qmz 768 64 qkj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q59 : qmz 832 64 qkj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5n : qmz 896 64 qkj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4q : qmz 960 64 qkj = true := by decide +kernel
theorem q7c : qmz 0 1024 qkj = true := (@q4c 0 512 512 qkj (@q4c 0 256 256 qkj (@q4c 0 128 128 qkj (@q4c 0 64 64 qkj qad q81) (@q4c 128 64 64 qkj q76 q7b)) (@q4c 256 128 128 qkj (@q4c 256 64 64 qkj q5p q6s) (@q4c 384 64 64 qkj q5e q44))) (@q4c 512 256 256 qkj (@q4c 512 128 128 qkj (@q4c 512 64 64 qkj q4m q5v) (@q4c 640 64 64 qkj q4i q5z)) (@q4c 768 128 128 qkj (@q4c 768 64 64 qkj q4t q59) (@q4c 896 64 64 qkj q5n q4q))))
theorem qp2 : qbr q113 qy0 qv3 (q7f qy0 q14n) qd3 (q17e 49 qmn qoy qsr 0) qcj 10 1 = true := q7c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnd : qmz 0 16 qpn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qix : qmz 16 16 qpn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhs : qmz 32 16 qpn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qif : qmz 48 1 qpn = true := by decide +kernel
theorem qg4 : qmz 0 49 qpn = true := (@q4c 0 32 17 qpn (@q4c 0 16 16 qpn qnd qix) (@q4c 32 16 1 qpn qhs qif))
theorem qlg : qmz 0 49 qpn = true := qg4
theorem qnz : q17d q14n := qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qnt) qul) qtp) qto) qt4) qq3) qok) qqw) qqz) qtx) qqu) qnq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqx : q179 1 q113 qcj qy0 11 := by
  apply qhl _ _ _ _ qnx _ _ _ (q6h (by decide) qph) qnz _ qp2 qlg
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [q14n, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q136 : Nat := 0x3ffc0fff
abbrev q100 : Nat := q18h &&& q136
abbrev qcl : List Nat := q4x q136 q18g [0, 1, 3, 6, 7, 8, 9, 10, 11, 4]
def q16d : (Nat × Nat × List Nat × Nat × Nat) := (1, q136, qcl, 11, q100)
def q11d (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de4503ce34c5d65544d275c6da6582ca2481c61440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpc : q179 1 q136 qcl q100 11 := by
  apply q5 q11d qqx
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q115 : Nat := 0x37df7df7
abbrev q109 : Nat := q18h &&& q115
abbrev qaf : List Nat := q4x q115 q18g [0, 1, 2, 3, 6, 7, 8, 10, 11, 4]
def q126 : (Nat × Nat × List Nat × Nat × Nat) := (1, q115, qaf, 11, q109)
def q11m : List (Nat × Nat × List Nat × Nat × Nat) := [q15t, q10z, q13a, q10f, q10o, q12d, q167, q16s, q13s, q15u, q16e, q140, q11z, q105]
def qup : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 18, 1, 7, 2, 8, 20, 16, 11, 24, 28, 6, 13, 19, 14, 4, 10, 22, 5, 17, 23, 25, 26], rfl⟩
def qm8 : (Nat × Nat) := (0xe870341c0c8702c1c05070081c0e86034180c8600c180d0502e140b05026140b8482c1203048140b0302c0a0b0702014080b01c26070681c14070d0080a02020083201098040a01020040c00028000800, 36)
def qec := q5r qaf []
def qus : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0xb33000ae5ad1aa3a28a110009d49769259028d38768438228027a67827447310007217026886716436220006110000005e35775435224e44c20004b14a10000004910004450004313c73933723162f22b42922810002712522410000002220002110001c50000000000001751610001510001230a8019001 0x4dc404b940486344dc404a940403352c31d1d012476283e3292b31d1c0124bc404a94046628443413d335343292a31d1b0124763447934433353c3291a01248c4246642423433b3352932919012436283a334323282831c1701039328160104364038334150104494c4263437340313342731c140103e9402631c130102531c120102431c110103e9403c6283a340303282331c10010393340f0103c64238342223280e0103931c393343a6403832840c4e3fc423d94e3b6343734e2e3342131c0c0100b01032340303340a0102f3400901032640306422f32a2232835c413494e33636296343134e2e340070102b940263340601024328050102b94028340233340401022334030102864024634246342694225936236422232820012200402cc4e2a94e296342734e213401f01e020101c940130340601c110280501c1c9401a62817040100340a0280401c160340f0281a642150420e034030280d040080341631c16334176401532811634116340f31c0f3361394212936106420e3280d0110b9350a6420932a033280801105634056340694204642033281dc4e1b94e196341831d1404e0c040070340201c4ef4e4cc4e4994e456344134f363412d3351e31d01012000fb 12 4 12 7 1 4
def qxv : (Nat → Nat × Nat) := fun i => qir 7 19 0x1e9c071026e2701c40952812a5380e21469348ec85198d00ca64264086c6908d3c0e2737c426f280fa539bb213c6346ec80e0cd1c9943834e6e6820710574a72e6365cc80c8d3973212f32a5e680b8cd40e271f9405729c7d8d0fb202834e3f2848a4d9131a246424465088d00f8202001e3e63a0713814a01c94e04c84698d0118e826402a66858ca0a827029421b26c358d08b210d3361e6503404468200293510c8420ca8400888034052840d8d02b21033280603808048087d80 i
def q13d := qdn q115 36 (qg7 qaf 0xffc000000000070000fc0000000003c0c380000003c7803c380007003f8000000000000000007fc000000003ff 0xe3a0002408212101121c09464894120082002084018600040a0004101f030200000088000840e440404001019b 36) 10 qxv
def qmy := quk q115 qaf 10 1 qxv
def qgu : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qql := qp4 qgu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qua : qja q115 q109 36 qql := q6u (by decide +kernel)
def qqi := qd4 q115 q109 qup (q7f q109 q11m) 79 qmy qql qus qm8 q13d
def qn5 (token : Nat) : Bool :=
  let s := qjt qaf 10 1 token
  !q8o qec s.2.2.1 || qu3 q115 q109 qup (q7f q109 q11m) s ||
  q17e 79 qmy qql qus 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q95 : qmz 0 64 qn5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8h : qmz 64 64 qn5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6e : qmz 128 64 qn5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4l : qmz 192 64 qn5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5w : qmz 256 64 qn5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q56 : qmz 320 64 qn5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6z : qmz 384 64 qn5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6w : qmz 448 64 qn5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6p : qmz 512 64 qn5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q74 : qmz 576 64 qn5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5j : qmz 640 64 qn5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q45 : qmz 704 64 qn5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5q : qmz 768 64 qn5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7d : qmz 832 64 qn5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5x : qmz 896 64 qn5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7k : qmz 960 64 qn5 = true := by decide +kernel
theorem q60 : qmz 0 1024 qn5 = true := (@q4c 0 512 512 qn5 (@q4c 0 256 256 qn5 (@q4c 0 128 128 qn5 (@q4c 0 64 64 qn5 q95 q8h) (@q4c 128 64 64 qn5 q6e q4l)) (@q4c 256 128 128 qn5 (@q4c 256 64 64 qn5 q5w q56) (@q4c 384 64 64 qn5 q6z q6w))) (@q4c 512 256 256 qn5 (@q4c 512 128 128 qn5 (@q4c 512 64 64 qn5 q6p q74) (@q4c 640 64 64 qn5 q5j q45)) (@q4c 768 128 128 qn5 (@q4c 768 64 64 qn5 q5q q7d) (@q4c 896 64 64 qn5 q5x q7k))))
theorem qse : qbr q115 q109 qup (q7f q109 q11m) qec (q17e 79 qmy qql qus 0) qaf 10 1 = true := q60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qlu : qmz 0 16 qqi = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhf : qmz 16 16 qqi = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qii : qmz 32 16 qqi = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhh : qmz 48 16 qqi = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qit : qmz 64 15 qqi = true := by decide +kernel
theorem qfs : qmz 0 79 qqi = true := (@q4c 0 32 47 qqi (@q4c 0 16 16 qqi qlu qhf) (@q4c 32 16 31 qqi qii (@q4c 48 16 15 qqi qhh qit)))
theorem ql3 : qmz 0 79 qqi = true := qfs
theorem qv4 : q17d q11m := qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qqq) qnn) qvk) qsq) qod) qp8) qpv) qtr) qun) qrh) qq3) qok) qv6) qvf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qui : q179 1 q115 qaf q109 11 := by
  apply qhl _ _ _ _ qua _ _ _ (q6h (by decide) qqg) qv4 _ qse ql3
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [q11m, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q12c : Nat := 0x3befbefb
abbrev qyv : Nat := q18h &&& q12c
abbrev qah : List Nat := q4x q12c q18g [0, 1, 2, 3, 6, 7, 9, 10, 11, 4]
def q119 : (Nat × Nat × List Nat × Nat × Nat) := (1, q12c, qah, 10, qyv)
def qww : List (Nat × Nat × List Nat × Nat × Nat) := [q10z, qzj, q164, q141, q14u, q167, q10w, q15u, q101, q140, qvo, q10g, q15b]
def qsz : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 18, 1, 7, 3, 15, 21, 16, 11, 24, 27, 6, 13, 19, 9, 4, 10, 22, 5, 17, 23, 25, 29], rfl⟩
def ql9 : (Nat × Nat) := (0xe870321c0b070141c02070321b0e85432150b8542c150985412150e82c2e0b0302c0a0b0981c1a070501c0c070201c12030c8042601028040801028000800, 28)
def qer := q5r qah []
def qsv : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x341bd400b86c2ac4009d2520023271db1684000018254c004c921408f1000e130800000a206401 0x1b6286a4d1d642618a1533544ca5b6366a501762850ca586405d8d1333540c7546283cca1464038c7159414d8a8d32a2cc70901d1c04430103ccd0e3343d900e31c46531062834d00b33408040601024cd450121807060341cd0050280c0d0201c725059935598a9233530caca31d2007440130404801ab 10 4 12 5 1 4
def qyp : (Nat → Nat × Nat) := fun i => qir 5 17 0x190bb2821636dca06a4d42c817634bb15065066c81462a999a86531ac50d640718e38d01a6561334598e84cd5203a1340281a180a0a0261034100e0804823560 i
def q11p := qdn q12c 28 (qg7 qah 0xfc00000000f000f80000007f00400000fbc000000303f00000000000000ff80000007f 0xc708020828d00a384028500100404520c30000210020e481000004001012340080108f 28) 9 qyp
def qkc := quk q12c qah 9 1 qyp
def qh9 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qr6 := qp4 qh9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qoj : qja q12c qyv 36 qr6 := q6u (by decide +kernel)
def qs7 := qd4 q12c qyv qsz (q7f qyv qww) 30 qkc qr6 qsv ql9 q11p
def qk7 (token : Nat) : Bool :=
  let s := qjt qah 9 1 token
  !q8o qer s.2.2.1 || qu3 q12c qyv qsz (q7f qyv qww) s ||
  q17e 30 qkc qr6 qsv 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qar : qmz 0 64 qk7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7z : qmz 64 64 qk7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q62 : qmz 128 64 qk7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6f : qmz 192 64 qk7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6r : qmz 256 64 qk7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5a : qmz 320 64 qk7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4j : qmz 384 64 qk7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5s : qmz 448 64 qk7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6m : qmz 512 64 qk7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q55 : qmz 576 64 qk7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6c : qmz 640 64 qk7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50 : qmz 704 64 qk7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q61 : qmz 768 64 qk7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7g : qmz 832 64 qk7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4k : qmz 896 64 qk7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6b : qmz 960 64 qk7 = true := by decide +kernel
theorem q4u : qmz 0 1024 qk7 = true := (@q4c 0 512 512 qk7 (@q4c 0 256 256 qk7 (@q4c 0 128 128 qk7 (@q4c 0 64 64 qk7 qar q7z) (@q4c 128 64 64 qk7 q62 q6f)) (@q4c 256 128 128 qk7 (@q4c 256 64 64 qk7 q6r q5a) (@q4c 384 64 64 qk7 q4j q5s))) (@q4c 512 256 256 qk7 (@q4c 512 128 128 qk7 (@q4c 512 64 64 qk7 q6m q55) (@q4c 640 64 64 qk7 q6c q50)) (@q4c 768 128 128 qk7 (@q4c 768 64 64 qk7 q61 q7g) (@q4c 896 64 64 qk7 q4k q6b))))
theorem qqe : qbr q12c qyv qsz (q7f qyv qww) qer (q17e 30 qkc qr6 qsv 0) qah 9 1 = true := q4u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qk1 : qmz 0 16 qs7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhv : qmz 16 14 qs7 = true := by decide +kernel
theorem qgw : qmz 0 30 qs7 = true := (@q4c 0 16 14 qs7 qk1 qhv)
theorem qn2 : qmz 0 30 qs7 = true := qgw
theorem qq5 : q17d qww := qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qnt) qt9) qrw) qvk) qss) qod) qs0) qtr) qsp) qto) qqz) qqu) qv6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp5 : q179 1 q12c qah qyv 10 := by
  apply qhl _ _ _ _ qoj _ _ _ (q6h (by decide) qpd) qq5 _ qqe qn2
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [qww, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def qz4 : Nat := 0x3efbefbe
abbrev q157 : Nat := q18h &&& qz4
abbrev qca : List Nat := q4x qz4 q18g [0, 1, 2, 3, 7, 8, 9, 10, 11, 4]
def qvs : (Nat × Nat × List Nat × Nat × Nat) := (1, qz4, qca, 11, q157)
def q11t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q180 0x8e28607de75c61a65b5d64944d545030e34f2ca1881c9144002043 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr4 : q179 1 qz4 qca q157 11 := by
  apply q5 q11t qui
  · decide +kernel
  · decide +kernel
  · exact q6v (by decide +kernel)
def q11u : Nat := 0x3fffffff
abbrev qze : Nat := q18h &&& q11u
abbrev qb5 : List Nat := q4x q11u q18g [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 4]
def qz3 : (Nat × Nat × List Nat × Nat × Nat) := (1, q11u, qb5, 12, qze)
def q14a : List (Nat × Nat × List Nat × Nat × Nat) := [q15f, q16d, q126, qvs, q15t, q119, qz2, q108, q10f, q12d, q141, q15r, q16s, q10w, qwv, qvo, q16b, q15b]
def qtk : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 18, 1, 7, 2, 8, 20, 3, 15, 21, 16, 6, 13, 19, 14, 9, 4, 10, 22, 5, 17, 23, 25], rfl⟩
def qjk : (Nat × Nat) := (0xe870341c0c8702c1c05070121c020703a1b0d06c321b0e85432150b8542c150985412150d0502e14098503a0b0b82c140b0302c0a0b0d0202c08050200c08020202c070981c1a070501c0c070201c32030480c34020c8042601028040801028000800, 44)
def qct := q5r qb5 []
def qsc : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0xd16ce3c95c63c42be6bc2b66b42b04af1ad2ac1a66a4297d9439318f48e18b38a10008738168017c47847717527327030006e20006d10006c10006846175f20005d25a30005730005615335125010000000004e20004d14854354123d43b23a13553410003130002f20000000002c30002662420002220002111d40001b20001a10001911630d901c001 0x599405762853341483293f31d1f012493353e31d1e0125994c566284a3413d31d1d0124f3353c31d1c012473351b0125764c566404d3413b3294631d1a0123a31c1801052942499404f628453283931c170103831c16010529584e6283731c15010140103631c13010120104f64c4e64247640353284431c110103431c2d01c5394d519434a941506434d62a4332a4131e3331c4c0433101f2c01d280110f0104994c476280e0100d010499403c628453400c0100b01047640443400a0103631c4564c353284431c4ac4c489583b634466284334c09010300114134c2f01d27011080103e9403c6283934007010060103e94c0501036334040103c64c3534003010386363631c3864c3634039641376373531e340373f94d3d9413b62a3a3423334026011020103031c250103034c240103134d2f31d230122b31e2d042220102b34c2c3412a31f210122501e2201c2401c2504c2401c220402834c2732a263282302a210281e9401c628170400c0280701c0d0340601c1e94c1b6280e0400501c130340401c0b0341c64c1b64011040030280a01c10040166360d6341331c1664c1231c13340123360b33417641156370e635143371131e100110d6400b31c0d6340431c0b3340e9400c64c033280a31c066340431c066400434007641056350331e1f94d1d9411a62a1931d180420f0400902a0801e0201c5a94d589415562a543434b3414232b4031f3231d2e01f2901d20013010120036b 12 4 12 7 1 4
def qwo : (Nat → Nat × Nat) := fun i => qir 7 19 0x129a06532cca08164cacc81598a809a18194d992b14a50e6321cc64c9cc85398aa6021cc341038990e5024cac436408ec510d932218e4434c8665604d32098f8194d67298fa5059b263c62a66684cd905a3263863768680d8c79a01bb43406663a04d3579a63031d5e03e0410969a0aa34c5663ea807409a62132a4265084131200e2402a42080880a108098194d052987a50413261b64036c5408c7410210264120c98598dc819b903402466c48c7880089004005280298d06b260a33416638280a8100f0264106c80198d419a00431e060380804809b580 i
def qxs := qdn q11u 44 (qg7 qb5 0xffc0000000000001f00000fe00000000001ff00001800000e0f804000000007e3c00000000003003fe0000000000000000000001fffe00000000001ff 0xe1f090801608128590000a1a04046ca0504010000080408080800402052200313000000210400100e6846010000000010000c010630c800200010820f 44) 11 qwo
def qlz := quk q11u qb5 11 1 qwo
def qgi : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qro := qp4 qgi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qty : qja q11u qze 36 qro := q6u (by decide +kernel)
def que := qd4 q11u qze qtk (q7f qze q14a) 91 qlz qro qsc qjk qxs
def qk5 (token : Nat) : Bool :=
  let s := qjt qb5 11 1 token
  !q8o qct s.2.2.1 || qu3 q11u qze qtk (q7f qze q14a) s ||
  q17e 91 qlz qro qsc 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qai : qmz 0 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8b : qmz 64 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5u : qmz 128 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5k : qmz 192 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6q : qmz 256 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5t : qmz 320 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q69 : qmz 384 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5d : qmz 448 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65 : qmz 512 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6a : qmz 576 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63 : qmz 640 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q68 : qmz 704 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7i : qmz 768 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4b : qmz 832 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q53 : qmz 896 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6n : qmz 960 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3r : qmz 1024 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3p : qmz 1088 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41 : qmz 1152 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3f : qmz 1216 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2r : qmz 1280 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2x : qmz 1344 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q31 : qmz 1408 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2s : qmz 1472 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3q : qmz 1536 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q37 : qmz 1600 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3u : qmz 1664 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3w : qmz 1728 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3g : qmz 1792 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2k : qmz 1856 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3m : qmz 1920 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3h : qmz 1984 64 qk5 = true := by decide +kernel
theorem q7a : qmz 0 2048 qk5 = true := (@q4c 0 1024 1024 qk5 (@q4c 0 512 512 qk5 (@q4c 0 256 256 qk5 (@q4c 0 128 128 qk5 (@q4c 0 64 64 qk5 qai q8b) (@q4c 128 64 64 qk5 q5u q5k)) (@q4c 256 128 128 qk5 (@q4c 256 64 64 qk5 q6q q5t) (@q4c 384 64 64 qk5 q69 q5d))) (@q4c 512 256 256 qk5 (@q4c 512 128 128 qk5 (@q4c 512 64 64 qk5 q65 q6a) (@q4c 640 64 64 qk5 q63 q68)) (@q4c 768 128 128 qk5 (@q4c 768 64 64 qk5 q7i q4b) (@q4c 896 64 64 qk5 q53 q6n)))) (@q4c 1024 512 512 qk5 (@q4c 1024 256 256 qk5 (@q4c 1024 128 128 qk5 (@q4c 1024 64 64 qk5 q3r q3p) (@q4c 1152 64 64 qk5 q41 q3f)) (@q4c 1280 128 128 qk5 (@q4c 1280 64 64 qk5 q2r q2x) (@q4c 1408 64 64 qk5 q31 q2s))) (@q4c 1536 256 256 qk5 (@q4c 1536 128 128 qk5 (@q4c 1536 64 64 qk5 q3q q37) (@q4c 1664 64 64 qk5 q3u q3w)) (@q4c 1792 128 128 qk5 (@q4c 1792 64 64 qk5 q3g q2k) (@q4c 1920 64 64 qk5 q3m q3h)))))
theorem qqr : qbr q11u qze qtk (q7f qze q14a) qct (q17e 91 qlz qro qsc 0) qb5 11 1 = true := q7a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnf : qmz 0 16 que = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhg : qmz 16 16 que = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qj2 : qmz 32 16 que = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhd : qmz 48 16 que = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhm : qmz 64 16 que = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qib : qmz 80 11 que = true := by decide +kernel
theorem qgo : qmz 0 91 que = true := (@q4c 0 48 43 que (@q4c 0 16 32 que qnf (@q4c 16 16 16 que qhg qj2)) (@q4c 48 16 27 que qhd (@q4c 64 16 11 que qhm qib)))
theorem qjx : qmz 0 91 que = true := qgo
theorem qpu : q17d q14a := qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qnt) qv0) qrw) qtp) qs0) qpv) qsm) qto) qun) qq3) qqw) qtx) qp5) qvf) qr4) qui) qpc) qqx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo6 : q179 1 q11u qb5 qze 12 := by
  apply qhl _ _ _ _ qty _ _ _ (q6h (by decide) qrf) qpu _ qqr qjx
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [q14a, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def qob : Nat := 0xfc0ffffff
abbrev qof : Nat := q18h &&& qob
abbrev q7m : List Nat := q4x qob q18g [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 5]
def qpr : (Nat × Nat × List Nat × Nat × Nat) := (1, qob, q7m, 12, qof)
def qv7 : List (Nat × Nat × List Nat × Nat × Nat) := [q15f, q10k, q11g, q16p, q146, q141]
def qma : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 18, 1, 7, 2, 8, 20, 3, 15, 21, 16, 6, 13, 19, 14, 9, 4, 10, 22, 5, 17, 23, 31], rfl⟩
def qie : (Nat × Nat) := (0x46211108440210f8841215100502e140b0502614070502e120b048261211040221006840141002040220c070301a0c1182c2e0b0482c0a0b1002012080f81c26070481c1203100083e01098040a01028000800, 37)
def qci := q5r q7m []
def qmw : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x2040079319640000289248900204c859001440049000b01801 0x4c10060104d900a01c52538b32924ca1204e1c04850103c0d8e0343ccd8e33441908d04210040a0422cd34934c0c0482010100a0664210130704d141303029080a1134d30d30832904048036f 9 3 12 5 1 3
def qpg : (Nat → Nat × Nat) := fun i => qir 5 17 0x129d2640982748d342c84d336719a38109a698134d482128d312652104d1321181304098402910140804826de0 i
def qsu := qdn qob 37 (qg7 q7m 0x780000000000001e000000f80000f8000002003e00030800000007380070700030ff8000000003fc000000001ff0000000007f 0x7a020228c208889a00c822980001080001260122008208042242063000000000003b80208400219c0000200204980000081007 37) 11 qpg
def qhz := quk qob q7m 11 1 qpg
def qe4 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qkm := qp4 qe4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qme : qja qob qof 36 qkm := q6u (by decide +kernel)
def qkg := qd4 qob qof qma (q7f qof qv7) 21 qhz qkm qmw qie qsu
def qhb (token : Nat) : Bool :=
  let s := qjt q7m 11 1 token
  !q8o qci s.2.2.1 || qu3 qob qof qma (q7f qof qv7) s ||
  q17e 21 qhz qkm qmw 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7n : qmz 0 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5c : qmz 64 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2z : qmz 128 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q34 : qmz 192 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3d : qmz 256 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3s : qmz 320 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2j : qmz 384 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2o : qmz 448 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q36 : qmz 512 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3o : qmz 576 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3z : qmz 640 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q38 : qmz 704 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3x : qmz 768 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3v : qmz 832 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3n : qmz 896 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3e : qmz 960 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1n : qmz 1024 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx : qmz 1088 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1z : qmz 1152 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2d : qmz 1216 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21 : qmz 1280 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1a : qmz 1344 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qm : qmz 1408 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qj : qmz 1472 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2i : qmz 1536 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q22 : qmz 1600 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1f : qmz 1664 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2g : qmz 1728 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1x : qmz 1792 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23 : qmz 1856 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29 : qmz 1920 64 qhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2b : qmz 1984 64 qhb = true := by decide +kernel
theorem q2t : qmz 0 2048 qhb = true := (@q4c 0 1024 1024 qhb (@q4c 0 512 512 qhb (@q4c 0 256 256 qhb (@q4c 0 128 128 qhb (@q4c 0 64 64 qhb q7n q5c) (@q4c 128 64 64 qhb q2z q34)) (@q4c 256 128 128 qhb (@q4c 256 64 64 qhb q3d q3s) (@q4c 384 64 64 qhb q2j q2o))) (@q4c 512 256 256 qhb (@q4c 512 128 128 qhb (@q4c 512 64 64 qhb q36 q3o) (@q4c 640 64 64 qhb q3z q38)) (@q4c 768 128 128 qhb (@q4c 768 64 64 qhb q3x q3v) (@q4c 896 64 64 qhb q3n q3e)))) (@q4c 1024 512 512 qhb (@q4c 1024 256 256 qhb (@q4c 1024 128 128 qhb (@q4c 1024 64 64 qhb q1n qx) (@q4c 1152 64 64 qhb q1z q2d)) (@q4c 1280 128 128 qhb (@q4c 1280 64 64 qhb q21 q1a) (@q4c 1408 64 64 qhb qm qj))) (@q4c 1536 256 256 qhb (@q4c 1536 128 128 qhb (@q4c 1536 64 64 qhb q2i q22) (@q4c 1664 64 64 qhb q1f q2g)) (@q4c 1792 128 128 qhb (@q4c 1792 64 64 qhb q1x q23) (@q4c 1920 64 64 qhb q29 q2b)))))
theorem qmh : qbr qob qof qma (q7f qof qv7) qci (q17e 21 qhz qkm qmw 0) q7m 11 1 = true := q2t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qi4 : qmz 0 16 qkg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgq : qmz 16 5 qkg = true := by decide +kernel
theorem qcu : qmz 0 21 qkg = true := (@q4c 0 16 5 qkg qi4 qgq)
theorem qhc : qmz 0 21 qkg = true := qcu
theorem qkz : q17d qv7 := qf3 (qf3 (qf3 (qf3 (qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qto) qo3) qre) qrz) qvc) qqx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qjh : q179 1 qob q7m qof 12 := by
  apply qhl _ _ _ _ qme _ _ _ (q6h (by decide) qon) qkz _ qmh qhc
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [qv7, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def qqk : Nat := 0xfffffffff
abbrev qot : Nat := q18h &&& qqk
abbrev q8i : List Nat := q4x qqk q18g [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]
def qsk : List (Nat × Nat × List Nat × Nat × Nat) := [qz3, qpr]
def qlh : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 18, 24, 1, 7, 2, 8, 20, 3, 15, 21, 6, 13, 19, 25, 14, 26, 9, 4, 10, 22, 5, 17], rfl⟩
def qiz : (Nat × Nat) := (0x0, 0)
def q92 := q5r q8i []
def qm9 : (Nat → Nat → Option (Nat × Nat)) :=
  q8l 0x0 0x0 2 1 1 1 1 1
def qpj : (Nat → Nat × Nat) := fun _ => (0,0)
def qox := qdn qqk 0 (qg7 q8i 0x0 0x0 0) 12 qpj
def qhi := quk qqk q8i 12 1 qpj
def qfc : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qna := qp4 qfc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qjv : qja qqk qot 36 qna := q6u (by decide +kernel)
def qlo := qd4 qqk qot qlh (q7f qot qsk) 0 qhi qna qm9 qiz qox
def qha (token : Nat) : Bool :=
  let s := qjt q8i 12 1 token
  !q8o q92 s.2.2.1 || qu3 qqk qot qlh (q7f qot qsk) s ||
  q17e 0 qhi qna qm9 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8q : qmz 0 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46 : qmz 64 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3c : qmz 128 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2n : qmz 192 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2q : qmz 256 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2l : qmz 320 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q39 : qmz 384 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3t : qmz 448 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2y : qmz 512 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q32 : qmz 576 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3i : qmz 640 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3y : qmz 704 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2w : qmz 768 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q33 : qmz 832 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2v : qmz 896 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3j : qmz 960 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1m : qmz 1024 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1v : qmz 1088 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1p : qmz 1152 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2c : qmz 1216 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1i : qmz 1280 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25 : qmz 1344 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy : qmz 1408 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2h : qmz 1472 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp : qmz 1536 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2e : qmz 1600 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11 : qmz 1664 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15 : qmz 1728 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20 : qmz 1792 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13 : qmz 1856 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18 : qmz 1920 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo : qmz 1984 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq : qmz 2048 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1u : qmz 2112 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv : qmz 2176 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12 : qmz 2240 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1w : qmz 2304 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24 : qmz 2368 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn : qmz 2432 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1k : qmz 2496 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1q : qmz 2560 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14 : qmz 2624 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql : qmz 2688 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28 : qmz 2752 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2a : qmz 2816 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2f : qmz 2880 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1h : qmz 2944 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27 : qmz 3008 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1t : qmz 3072 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1o : qmz 3136 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1e : qmz 3200 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw : qmz 3264 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu : qmz 3328 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26 : qmz 3392 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qh : qmz 3456 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz : qmz 3520 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1j : qmz 3584 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qg : qmz 3648 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt : qmz 3712 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16 : qmz 3776 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1c : qmz 3840 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1r : qmz 3904 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1b : qmz 3968 64 qha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17 : qmz 4032 64 qha = true := by decide +kernel
theorem q3b : qmz 0 4096 qha = true := (@q4c 0 2048 2048 qha (@q4c 0 1024 1024 qha (@q4c 0 512 512 qha (@q4c 0 256 256 qha (@q4c 0 128 128 qha (@q4c 0 64 64 qha q8q q46) (@q4c 128 64 64 qha q3c q2n)) (@q4c 256 128 128 qha (@q4c 256 64 64 qha q2q q2l) (@q4c 384 64 64 qha q39 q3t))) (@q4c 512 256 256 qha (@q4c 512 128 128 qha (@q4c 512 64 64 qha q2y q32) (@q4c 640 64 64 qha q3i q3y)) (@q4c 768 128 128 qha (@q4c 768 64 64 qha q2w q33) (@q4c 896 64 64 qha q2v q3j)))) (@q4c 1024 512 512 qha (@q4c 1024 256 256 qha (@q4c 1024 128 128 qha (@q4c 1024 64 64 qha q1m q1v) (@q4c 1152 64 64 qha q1p q2c)) (@q4c 1280 128 128 qha (@q4c 1280 64 64 qha q1i q25) (@q4c 1408 64 64 qha qy q2h))) (@q4c 1536 256 256 qha (@q4c 1536 128 128 qha (@q4c 1536 64 64 qha qp q2e) (@q4c 1664 64 64 qha q11 q15)) (@q4c 1792 128 128 qha (@q4c 1792 64 64 qha q20 q13) (@q4c 1920 64 64 qha q18 qo))))) (@q4c 2048 1024 1024 qha (@q4c 2048 512 512 qha (@q4c 2048 256 256 qha (@q4c 2048 128 128 qha (@q4c 2048 64 64 qha qq q1u) (@q4c 2176 64 64 qha qv q12)) (@q4c 2304 128 128 qha (@q4c 2304 64 64 qha q1w q24) (@q4c 2432 64 64 qha qn q1k))) (@q4c 2560 256 256 qha (@q4c 2560 128 128 qha (@q4c 2560 64 64 qha q1q q14) (@q4c 2688 64 64 qha ql q28)) (@q4c 2816 128 128 qha (@q4c 2816 64 64 qha q2a q2f) (@q4c 2944 64 64 qha q1h q27)))) (@q4c 3072 512 512 qha (@q4c 3072 256 256 qha (@q4c 3072 128 128 qha (@q4c 3072 64 64 qha q1t q1o) (@q4c 3200 64 64 qha q1e qw)) (@q4c 3328 128 128 qha (@q4c 3328 64 64 qha qu q26) (@q4c 3456 64 64 qha qh qz))) (@q4c 3584 256 256 qha (@q4c 3584 128 128 qha (@q4c 3584 64 64 qha q1j qg) (@q4c 3712 64 64 qha qt q16)) (@q4c 3840 128 128 qha (@q4c 3840 64 64 qha q1c q1r) (@q4c 3968 64 64 qha q1b q17))))))
theorem qmg : qbr qqk qot qlh (q7f qot qsk) q92 (q17e 0 qhi qna qm9 0) q8i 12 1 = true := q3b
theorem qj9 : qmz 0 0 qlo = true := rfl
theorem qkr : q17d qsk := qf3 (qf3 (show q17d [] from fun _ h => False.elim (List.not_mem_nil h)) qjh) qo6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qke : q179 1 qqk q8i qot 13 := by
  apply qhl _ _ _ _ qjv _ _ _ (q6h (by decide) qvg) qkr _ qmg qj9
  · unfold q17v; decide +kernel
  · unfold q17v; decide +kernel
  · unfold qip; decide +kernel
  · exact qek (by decide +kernel)
  · exact q8 (by decide +kernel)
  · exact q1l (by decide +kernel)
  · decide +kernel
  · simp only [qsk, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q8e : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 10]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [0, 16]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [1, 17]⟩, ⟨.and, [17, 18]⟩, ⟨.not, [20]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [21, 22]⟩, ⟨.and, [19, 23]⟩], 24⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qin : PEqualNP.MetaComplexity.FanInTwo q8e := by
  intro g hg
  simp only [q8e, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3k : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 q8e := by
  have h : ∀ j : Fin q8e.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt q8e j.val).inputs, i < 12 + j.val := by
    decide
  intro j hj
  exact h ⟨j, hj⟩
end PEqualNP.Outside.V_meta_124982__k13_aux
open PEqualNP.Outside.V_meta_124982__k13_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124982__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10086619535 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10086619535 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  constructor
  · refine ⟨q8e, qin, q3k, by decide, by decide, ?_⟩
    decide +kernel
  · intro C hfan _ hnot hrep
    by_contra hlt
    have hle : C.size ≤ 12 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
    let raw : List (BitVec (6 * 6)) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
    let target : BitVec (6 * 6) := 0x25935998f
    let stock : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820, 0xfc0000000]
    have checked : q179 1 (qrq (6 * 6)) stock target.toNat 13 :=
      qgh (by decide +kernel) (by decide +kernel) (by decide +kernel) qke
    have root := qa (raw := raw.map BitVec.toNat) (by decide +kernel) checked
    exact qb7 raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
      ⟨C, hfan, hnot, hle, hrep⟩
