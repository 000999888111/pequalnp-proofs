import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124688__k13_aux
def q1s7 (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def qqm (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := q1s7 packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)
def q113 (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem qk9 {start count i : Nat} {check : Nat → Bool}
    (h : q113 start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && q113 (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem qa6 {start left right : Nat} {check : Nat → Bool}
    (a : q113 start left check = true)
    (b : q113 (start + left) right check = true) :
    q113 start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && q113 (start + 1) (left + right) check) = true
    change (check start && q113 (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
def q10w (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def q128 (base : List Nat) (fuel remNot token : Nat) :
    (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, remNot, q10w base token, [])
def qsc (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
def qp3 (mask token : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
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
      some (fuel - 1, nextRem, qsc w rest, (w, x, y) :: history)
def q12n (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep
def q11u (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed
def qnh (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (q11u mask stock seen word)) words) []
def qet (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then q11u mask stock (q11u mask stock seen a) b else seen))
    history start
def qln (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  qet mask stock history (qnh mask stock words)
def q1cp (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def qxn (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if q1cp mask word then count + 1 else count) words
def qq6 (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w
def qb0 (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  qq6 mask bank a && qq6 mask bank b && (w == a &&& b || w == a ||| b)
def qf2 (mask : Nat) (bank : List Nat) (w a : Nat) : Bool :=
  qq6 mask bank a && (w == mask ^^^ a)
def qdd (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : (List Nat × Nat) :=
  List.rec (motive := fun _ => List Nat → (List Nat × Nat)) (fun _ => ([], 0))
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !qq6 mask bank v then
        if qb0 mask bank v (a &&& mask) (b &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2)
        else if qf2 mask bank v (a &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2 + 1)
        else next bank
      else next bank) recipes bank
def qjf (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - qxn mask ws
     if remaining < lower then
       let start := qnh mask stock ws
       if start.length + remaining < lower then
         let needed := qet mask stock history start
         if needed.length + remaining < lower then
           let r := qdd mask needed history.reverse stock
           (r.2 + remNot ≤ boundNb) && (r.1.length + remaining < lower) &&
             ws.all (fun w => qq6 mask (r.1 ++ stock) (w &&& mask))
         else false
       else false
     else false)
def qlt (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => qjf target state bound || later) bounds
def qfo (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def qis (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a b, qfo mask bank a ∧ qfo mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)
def qom (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a, qfo mask bank a ∧ out = mask ^^^ a
def q13z (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  qom mask bank out ∨ qis mask bank out
def qmf (mask : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | _, [] => True
  | 0, w :: ws => qis mask roots w ∧ qmf mask (w :: roots) 0 ws
  | nb + 1, w :: ws =>
      (qis mask roots w ∧ qmf mask (w :: roots) (nb + 1) ws) ∨
      (qom mask roots w ∧ qmf mask (w :: roots) nb ws)
def q1rn (nb mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, qmf mask roots nb values →
    qfo mask (values ++ roots) target → minimum ≤ values.length
def q1rq (bounds : List (Nat × Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, q1rn bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1
theorem qj9 (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp
theorem q9l {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, qfo mask big x)
    (av : qfo mask small w) : qfo mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
theorem qah {mask : Nat} {roots values : List Nat} {nb1 nb2 : Nat}
    (hle : nb1 ≤ nb2) (h : qmf mask roots nb1 values) :
    qmf mask roots nb2 values := by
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
theorem q96 {nb mask : Nat} {roots : List Nat} {target m1 m2 : Nat}
    (hle : m1 ≤ m2) (h : q1rn nb mask roots target m2) :
    q1rn nb mask roots target m1 :=
  fun values build hit => Nat.le_trans hle (h values build hit)
theorem qlv {bound : (Nat × Nat × List Nat × Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    (old : q1rq bounds)
    (new : q1rn bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1) :
    q1rq (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
def q13w (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j
theorem qr5 {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, qfo n bank (f v))
    {values : List Nat} (h : qmf m roots nb values) :
    qmf n bank nb (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, qfo n bank (f v))
      (h : qfo m roots v) : qfo n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  have stepSup {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qfo n bank (f u)) :
      ∀ w ∈ v :: roots, qfo n (f v :: bank) (f w) := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact q9l (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (src _ hw)
  have mapMono {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qfo n bank (f u))
      (gm : qis m roots v) : qis n bank (f v) := by
    rcases gm with ⟨a, b, ha, hb, eq | eq⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inl (eq ▸ meet a b)⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inr (eq ▸ join a b)⟩
  have mapNot {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qfo n bank (f u))
      (gn : qom m roots v) : qom n bank (f v) := by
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
theorem qy1 {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, qfo n bank (f v))
    (bound : q1rn nb n bank (f goal) minimum) :
    q1rn nb m roots goal minimum := by
  intro values build hit
  suffices qfo n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (qr5 f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact q9l (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)
theorem qhh {mask nb : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, qfo mask big w) (build : qmf mask small nb values) :
    qmf mask big nb values := by
  simpa using qr5 id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply build
theorem qlj {nb mask goal minimum : Nat} {old new : List Nat}
    (lower : q1rn nb mask old goal minimum) (supply : ∀ w ∈ new, qfo mask old w) :
    q1rn nb mask new goal minimum := by
  apply qy1 id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower
def qrd (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask
def q1la (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b
theorem qk1 (d : Bool) (a b : Nat) : q1la d a b = q1la d b a := by
  cases d <;> simp [q1la, Nat.land_comm, Nat.lor_comm]
variable {mask : Nat} {target : Nat}
def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ qrd mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ qrd mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ qrd mask a ∧ qrd mask b ∧ a ≠ b ∧
      q1la d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (q1la d a b) U))
theorem LiveWord.stop {target : Nat} (hp : qrd mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qrd mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : qrd mask a) (hb : qrd mask b) (hab : a ≠ b)
    (hfresh : q1la d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q1la d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : qrd mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qrd mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : qrd mask a) (hb : qrd mask b) (hab : a ≠ b)
      (hfresh : q1la d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q1la d a b) U)),
      motive k t (insert (q1la d a b) U) tail →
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
theorem qcz {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, qrd mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem qkl {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : q1la d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def q1ix (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬qrd mask w
def qja (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  ∃ a ∈ ws, qrd mask a ∧ w = mask ^^^ a
def qel (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ qrd mask a ∧ qrd mask b ∧
    a ≠ b ∧ out = q1la d a b
theorem qlw {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q1ix mask w z ∨ qel mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + 1 ∧ LiveWord mask target k' t S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := qcz h z hm
      rcases hz with hr | ⟨d, a, b, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (q1la d a b)
        have ht : LiveWord mask target k t (insert (q1la d a b) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : q1la d a b ∉ insert a (insert b U) := by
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
theorem qmw {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q1ix mask w z ∨ qja mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ t' ≤ t + 1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := qcz h z hm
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
def q1r1 (mask word : Nat) : Prop := word &&& mask = word
theorem q8l {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, q1r1 mask w) (aw : qfo mask bank word) :
    q1r1 mask word := by
  rcases aw with rfl | rfl | hw
  · simp [q1r1]
  · simp [q1r1]
  · exact all _ hw
theorem qta {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q1r1 mask w) (g : q13z mask bank out) :
    q1r1 mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have ma := q8l all ha
    unfold q1r1 at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := q8l all ha
    have mb := q8l all hb
    simp only [q1r1] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := q8l all ha
    have mb := q8l all hb
    unfold q1r1 at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all
theorem qbe {bank : List Nat}
    (all : ∀ w ∈ bank, q1r1 mask w) (d : Bool) {a b : Nat}
    (ha : qfo mask bank a) (hb : qfo mask bank b) :
    q1ix mask bank (q1la d a b) ∨ qel mask bank (q1la d a b) := by
  have c0 : q1ix mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q1ix mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : qfo mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ qrd mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := q8l all ha
  have mb : b &&& mask = b := q8l all hb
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
  · rw [qk1]
    cases d
    · exact Or.inl (by simpa [q1la] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q1la, hz] using c0)
      · exact Or.inl (by simpa [q1la, hm] using cm)
      · exact Or.inl (by simpa [q1la, q1ix] using (Or.inl hv : q1ix mask bank b))
  · rw [hma, qk1]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q1la, hz] using c0)
      · exact Or.inl (by simpa [q1la, hm] using cm)
      · exact Or.inl (by simpa [q1la, mb, q1ix] using (Or.inl hv : q1ix mask bank b))
    · exact Or.inl (by simpa [q1la, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [q1la] using c0)
    · exact Or.inl (by simpa [q1la, q1ix] using (Or.inl ha' : q1ix mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [q1la, ma, q1ix] using (Or.inl ha' : q1ix mask bank a))
    · exact Or.inl (by simpa [q1la, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [q1la, q1ix] using (Or.inl ha' : q1ix mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩
theorem q69 {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q1r1 mask w) (gate : qis mask bank out) :
    q1ix mask bank out ∨ qel mask bank out := by
  rcases gate with ⟨a, b, ha, hb, h | h⟩
  · subst out; exact qbe all false ha hb
  · subst out; exact qbe all true ha hb
theorem q9a {bank : List Nat} {out : Nat}
    (gate : qom mask bank out) :
    q1ix mask bank out ∨ qja mask bank out := by
  have c0 : q1ix mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q1ix mask bank mask := Or.inr fun h => h.2 rfl
  rcases gate with ⟨a, ha, rfl⟩
  by_cases zh : a = 0
  · subst zh; exact Or.inl (by simpa using cm)
  by_cases mh : a = mask
  · subst mh; exact Or.inl (by simpa using c0)
  exact Or.inr ⟨a, (ha.resolve_left zh).resolve_left mh, ⟨zh, mh⟩, rfl⟩
theorem q7c {roots values : List Nat} {nb : Nat}
    (all : ∀ w ∈ roots, q1r1 mask w) (builds : qmf mask roots nb values)
    (hit : qfo mask (values ++ roots) target) (p : qrd mask target) :
    ∃ k t S, k ≤ values.length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots nb with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have ht : qfo mask (ws ++ w :: roots) target :=
      Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    have stepMono {nb' : Nat} (gm : qis mask roots w)
        (tl : qmf mask (w :: roots) nb' ws) (hle : nb' ≤ nb) :
        ∃ k t S, k ≤ (w :: ws).length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ u ∈ S, u ∈ roots := by
      have next : ∀ v ∈ w :: roots, q1r1 mask v := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact qta all (Or.inr gm)
        · exact all _ hv
      obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
      have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
      obtain ⟨k', S', hk', hl, hsub⟩ := qlw live (q69 all gm) available
      exact ⟨k', t, S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
    cases nb with
    | zero =>
      exact stepMono builds.1 builds.2 (Nat.le_refl 0)
    | succ nb =>
      rcases builds with ⟨gm, tl⟩ | ⟨gn, tl⟩
      · exact stepMono gm tl (Nat.le_refl _)
      · have next : ∀ v ∈ w :: roots, q1r1 mask v := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact qta all (Or.inl gn)
          · exact all _ hv
        obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
        have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
        obtain ⟨k', t', S', hk', htn, hl, hsub⟩ := qmw live (q9a gn) available
        exact ⟨k', t', S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
theorem qe0 {x w : Nat} {ws : List Nat} :
    x ∈ qsc w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [qsc]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: qsc w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem q9t {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (qsc w ws).Nodup := by
  induction ws with
  | nil => simp [qsc]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: qsc w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [qe0, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem qfu (w : Nat) (ws : List Nat) :
    (qsc w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [qe0]
theorem qjc {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
theorem qad {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    q12n a b op keep % 4 = keep ∧
    q12n a b op keep / 4 % 3 = op ∧
    q12n a b op keep / (4 * 3 * 64) = a ∧
    q12n a b op keep / (4 * 3) % 64 = b := by
  unfold q12n
  omega
def q16g (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w
theorem qxv {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (q16g save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem qou (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ q16g save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem q1hf {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (q16g (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [q16g, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [q16g, hw, qjc nd, eq]
theorem qms {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (q16g (decide (b ∈ U)) b (q16g (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := q1hf nd eq
  rw [x] at h
  exact q1hf (qxv nd _ _) h
theorem q1h1 {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem qsh {mask fuel remNot a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hr : remNot ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : qrd mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    qp3 mask (q12n a a 2 keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot - 1, qsc (mask ^^^ x) (q16g (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := qad (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [qp3, ke, op, aa, bb, hx]
  simp [hf, hr, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, q16g]
theorem qnb {mask fuel remNot a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : qrd mask (q1la d x y)) (fresh : q1la d x y ∉ ws) :
    qp3 mask (q12n a b (if d then 1 else 0) keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot, qsc (q1la d x y)
        (q16g (keep.testBit 1) y (q16g (keep.testBit 0) x ws)),
        (q1la d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := qad (a := a) hb64 oh hk
  simp only [qp3, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, q16g, q1la, qrd]
def qsl (mask : Nat) (target : Nat)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.2.1.Nodup ∧ ∃ k, k ≤ state.1 ∧ LiveWord mask target k state.2.1 state.2.2.1.toFinset
def q18l (mask : Nat) (state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.2.1.length ∧
    ((a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    qp3 mask (q12n a b op keep) state = some child
theorem qhl {mask fuel u k : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k u (insert (mask ^^^ x) U)) :
    ∃ child, q18l mask (fuel, u + 1, ws, history) child ∧ qsl mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := q1h1 xm
  have p := qcz tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by unfold keep; cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := q16g save x ws
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, u, qsc (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, Nat.succ_ne_zero u, keepLt⟩, ?_⟩, ?_⟩
  · have eq := qsh (fuel := fuel) (remNot := u + 1) (history := history) ha (by omega)
      (by omega) (Nat.succ_ne_zero u) keepLt hx p fn
    rw [keepBit] at eq
    simpa [child] using eq
  · refine ⟨q9t (qxv nd save x) (fun h => fn (qou save x ws _ h)),
      k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k u (qsc (mask ^^^ x) rest).toFinset
    rw [qfu, q1hf nd he]
    exact tail
theorem qay {mask fuel remNot k : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : q1la d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k remNot (insert (q1la d x y) U)) :
    ∃ child, q18l mask (fuel, remNot, ws, history) child ∧ qsl mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := q1h1 xm
  have hy : ws.getD b 0 = y := q1h1 ym
  let v := q1la d x y
  have p := qcz tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep; cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := q16g saveY y (q16g saveX x ws)
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, remNot, qsc v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := qnb (fuel := fuel) (remNot := remNot) (history := history) d hab hb (by omega)
      (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨q9t (qxv (qxv nd saveX x) saveY y)
      (fun h => fn (qou saveX x ws _ (qou saveY y _ _ h))), k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k remNot (qsc v rest).toFinset
    rw [qfu, qms nd xy he]
    exact tail
theorem qk7 {mask : Nat} {target : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.2.1.length ≤ 64) (h : qsl mask target state) :
    (state.2.1 = 0 ∧ target ∈ state.2.2.1) ∨
      ∃ child, q18l mask state child ∧ qsl mask target child := by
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
    · exact qhl nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← q1h1 xm, same, q1h1 ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact qay nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : q1la d y x ∉ insert y (insert x U) := by
        rw [qk1 d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k remNot (insert (q1la d y x) U) := by
        rw [qk1 d y x]; exact tail
      exact qay nd width cap eq' xy.symm (by omega) fresh' tail'
theorem qao (base : List Nat) (token : Nat) : (q10w base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then q10w ws (token >>> 1)
      else w :: q10w ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem qu6 (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (q10w base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [q10w]⟩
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
    · change (if code &&& 1 == 0 then q10w ws (code >>> 1)
        else w :: q10w ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
theorem qs7 {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : q13w i j mask)
    (all : ∀ w ∈ S, q13w i j w) : q13w i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [q13w, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [q13w, q1la, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem qbm {i : Nat} (mt : q1r1 mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def q192 (rows : Nat) : Nat := 2 ^ rows - 1
theorem q1rh (v : BitVec rows) : (~~~v).toNat = q192 rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem qbk (bank : List (BitVec rows)) (i : Nat) :
    qfo (q192 rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
def qr6 (m g : Nat) : Nat → Nat → Finset Nat → Prop
  | 0, _, s => g ∈ s
  | n + 1, 0, s => qr6 m g n 0 s ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qr6 m g n 0 (insert (q1la d a b) s))
  | n + 1, t + 1, s => qr6 m g n (t + 1) s ∨
      (∃ a ∈ s, qr6 m g n t (insert (m ^^^ a) s)) ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qr6 m g n (t + 1) (insert (q1la d a b) s))
theorem qo2 {m g : Nat} {n t : Nat} {s q : Finset Nat} (sub : s ⊆ q)
    (h : qr6 m g n t s) : qr6 m g n t q := by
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
theorem qg3 {m g : Nat} {n t1 t2 : Nat} {s : Finset Nat} (hle : t1 ≤ t2)
    (h : qr6 m g n t1 s) : qr6 m g n t2 s := by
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
abbrev qsr (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m
def q1o6 (m : Nat) (s : Finset Nat) := s.filter (qsr m)
def qm6 (m : Nat) (s : Finset Nat) := s.image fun w => w &&& m
theorem q1s9 {m a : Nat} {s : Finset Nat} (ha : a ∉ s) :
    (q1o6 m (insert a s)).card = (q1o6 m s).card + (if qsr m a then 1 else 0) := by
  by_cases f : qsr m a <;> simp [q1o6, Finset.filter_insert, f, ha]
theorem q1sg (m a : Nat) (s : Finset Nat) :
    (q1o6 m (insert a s)).card ≤ (q1o6 m s).card + (if qsr m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [q1s9 old]
theorem q1sd (m a : Nat) (s : Finset Nat) :
    qm6 m (insert a s) = insert (a &&& m) (qm6 m s) := Finset.image_insert ..
theorem q1re {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem q10v (m a b : Nat) (d : Bool) :
    q1la d a b &&& m = q1la d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [q1la, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem q1sa {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    qsr m (mask ^^^ a) ↔ qsr m a := by
  unfold qsr
  rw [q1re sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
theorem q1s4 {m a b : Nat} {d : Bool} (ha : qsr m a) (hb : qsr m b) :
    qsr m (q1la d a b) := by
  unfold qsr at *
  rw [q10v]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [q1la, ha, hb]
theorem qw4 {m a b : Nat} {d : Bool} (h : qsr m a ∨ qsr m b) :
    q1la d a b &&& m = 0 ∨ q1la d a b &&& m = m ∨
      q1la d a b &&& m = a &&& m ∨ q1la d a b &&& m = b &&& m := by
  rw [q10v]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := qj9 m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha | ha) | (hb | hb) <;> cases d <;>
    simp [q1la, *, top1, top2, right1, right2]
def qdj (m : Nat) (s : Finset Nat) := insert 0 (insert m (qm6 m s))
theorem qj7 {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat)
    (submask : mask &&& m = m) (properGoal : ¬ qsr m goal) :
    ∃ n, n + (q1o6 m s).card ≤ k ∧ qr6 m (goal &&& m) n t (qdj m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0, ?_, ?_⟩
    · simp only [q1o6, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ qdj m {goal}
      simp [qdj, qm6]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n, cap, built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [q1s9 nn] at cap
    have card := q1sg m a u
    have old : a &&& m ∈ qdj m (insert a u) := by simp [qdj, q1sd]
    by_cases f : qsr m a
    · have ff := (q1sa submask a).mpr f
      simp only [f, ff, ite_true] at cap card
      refine ⟨n, by omega, qg3 (Nat.le_succ t) (qo2 ?_ built)⟩
      intro w hw
      simp only [qdj, q1sd, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (q1sa submask a).mp f
      simp only [f, nf, ite_false] at cap card
      refine ⟨n + 1, by omega, Or.inr (Or.inl ⟨_, old, qo2 ?_ built⟩)⟩
      intro w hw
      simp only [qdj, q1sd, Finset.mem_insert] at hw ⊢
      rw [q1re submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := q1la d a b
    obtain ⟨n, cap, built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + (q1o6 m (insert v u)).card ≤ k at cap
    rw [q1s9 nn] at cap
    have ca := q1sg m a (insert b u)
    have cb := q1sg m b u
    by_cases simple : qsr m a ∨ qsr m b
    · have budget : n + (q1o6 m (insert a (insert b u))).card ≤ k + 1 := by
        by_cases fa : qsr m a <;> by_cases fb : qsr m b <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | have vf : qsr m v := q1s4 fa fb; simp only [vf, ite_true] at cap; omega | omega | tauto
      refine ⟨n, budget, qo2 ?_ built⟩
      intro w hw
      simp only [qdj, q1sd, Finset.mem_insert] at hw ⊢
      rcases hw with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := qw4 (d := d) simple
        tauto
      · tauto
    · have fa : ¬qsr m a := fun h => simple (Or.inl h)
      have fb : ¬qsr m b := fun h => simple (Or.inr h)
      simp only [fa, fb, ite_false] at ca cb
      have ha : a &&& m ∈ qdj m (insert a (insert b u)) := by simp [qdj, q1sd]
      have hb : b &&& m ∈ qdj m (insert a (insert b u)) := by simp [qdj, q1sd]
      have sub : qdj m (insert v u) ⊆ insert (q1la d (a &&& m) (b &&& m))
          (qdj m (insert a (insert b u))) := by
        intro w hw
        simp only [qdj, q1sd, Finset.mem_insert] at hw ⊢
        rw [q10v] at hw
        tauto
      refine ⟨n + 1, by omega, ?_⟩
      cases t with
      | zero => exact Or.inr ⟨a &&& m, ha, b &&& m, hb, d, qo2 sub built⟩
      | succ t => exact Or.inr (Or.inr ⟨a &&& m, ha, b &&& m, hb, d, qo2 sub built⟩)
theorem q8j {mask : Nat} {bank : List Nat} {v : Nat} :
    qq6 mask bank v = true ↔ qfo mask bank v := by
  simp [qq6, qfo, or_assoc]
theorem q7 {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : qb0 mask bank v a b = true) : qis mask bank v := by
  simp only [qb0, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, q8j] at h
  exact ⟨a, b, h.1.1, h.1.2, h.2⟩
theorem q9 {mask : Nat} {bank : List Nat} {v a : Nat}
    (h : qf2 mask bank v a = true) : qom mask bank v := by
  simp only [qf2, Bool.and_eq_true, beq_iff_eq, q8j] at h
  exact ⟨a, h.1, h.2⟩
theorem q4 (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) :
    let r := qdd mask needed recipes bank
    qmf mask bank r.2 r.1 := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change
      (let v := w &&& mask
       let res :=
         if needed.contains v && !qq6 mask bank v then
           if qb0 mask bank v (a &&& mask) (b &&& mask) then
             let r := qdd mask needed recipes (v :: bank)
             (v :: r.1, r.2)
           else if qf2 mask bank v (a &&& mask) then
             let r := qdd mask needed recipes (v :: bank)
             (v :: r.1, r.2 + 1)
           else qdd mask needed recipes bank
         else qdd mask needed recipes bank
       qmf mask bank res.2 res.1)
    dsimp only
    split
    · split
      · rename_i _ hm
        have htl := ih ((w &&& mask) :: bank)
        have hgm := q7 hm
        dsimp only at htl ⊢
        cases hr : (qdd mask needed recipes ((w &&& mask) :: bank)).2 with
        | zero => rw [hr] at htl; exact ⟨hgm, htl⟩
        | succ n => rw [hr] at htl; exact Or.inl ⟨hgm, htl⟩
      · split
        · rename_i _ _ hn
          exact Or.inr ⟨q9 hn, ih ((w &&& mask) :: bank)⟩
        · exact ih bank
    · exact ih bank
theorem qi5 (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    qxn mask words = (q1o6 mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : q1cp mask w = true ↔ qsr mask w := by
      simp [q1cp, qsr]
    change (if q1cp mask w then qxn mask ws + 1 else qxn mask ws) = _
    rw [List.toFinset_cons, q1s9 fresh, ih nd.2]
    by_cases h : qsr mask w
    · simp [h, bool.mpr h]
    · have no : q1cp mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
theorem qi8 {mask nb1 nb2 : Nat} {roots first second : List Nat}
    (left : qmf mask roots nb1 first)
    (right : qmf mask (first ++ roots) nb2 second) :
    qmf mask roots (nb1 + nb2) (first ++ second) := by
  have permWeak {nb : Nat} {bank other vals : List Nat} (perm : bank.Perm other)
      (h : qmf mask bank nb vals) : qmf mask other nb vals :=
    qhh (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h
  induction first generalizing roots nb1 with
  | nil => exact qah (Nat.le_add_left nb2 nb1) right
  | cons w ws ih =>
    have right' : qmf mask (ws ++ w :: roots) nb2 second :=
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
theorem qa4 {mask goal n t : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : qr6 mask goal n t pool) (supply : ∀ w ∈ pool, qfo mask bank w) :
    ∃ values, values.length ≤ n ∧ qmf mask bank t values ∧
      qfo mask (values ++ bank) goal := by
  induction n generalizing t pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have addMono {w : Nat} (g : qis mask bank w)
        (tail : qr6 mask goal n t (insert w pool)) :
        ∃ values, values.length ≤ n + 1 ∧ qmf mask bank t values ∧
          qfo mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, qfo mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact q9l (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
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
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [q1la]⟩ h
    | succ t =>
      rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
      · obtain ⟨values, cap, build, hit⟩ := ih h supply
        exact ⟨values, by omega, build, hit⟩
      · have growing : ∀ v ∈ insert (mask ^^^ a) pool, qfo mask ((mask ^^^ a) :: bank) v := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inr (Or.inr List.mem_cons_self)
          · exact q9l (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
        obtain ⟨values, budget, build, hit⟩ := ih h growing
        refine ⟨(mask ^^^ a) :: values, by simp only [List.length_cons]; omega,
          Or.inr ⟨⟨a, supply a ha, rfl⟩, build⟩, ?_⟩
        rcases hit with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [q1la]⟩ h
theorem q1a {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {bound : (Nat × Nat × List Nat × Nat × Nat)}
    (known : q1rn bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1)
    (submask : mask &&& bound.2.1 = bound.2.1)
    (viable : qsl mask target state) :
    qjf target state bound = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k remNot ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let r := qdd cut (qln cut stock ws history) history.reverse stock
  change (decide (remNot ≤ boundNb) && (target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - qxn cut ws < minimum then
      if (qnh cut stock ws).length + (fuel - qxn cut ws) < minimum then
        if (qln cut stock ws history).length + (fuel - qxn cut ws) < minimum then
          decide (r.2 + remNot ≤ boundNb) &&
            decide (r.1.length + (fuel - qxn cut ws) < minimum) &&
            ws.all (fun w => qq6 cut (r.1 ++ stock) (w &&& cut))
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
  have pn : ¬qsr cut target := by simpa [qsr, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := qj7 live cut submask pn
  rw [← qi5 cut nd] at hn
  change n + qxn cut ws ≤ k at hn
  have supply : ∀ w ∈ qdj cut ws.toFinset, qfo cut (r.1 ++ stock) w := by
    intro w hw
    simp only [qdj, qm6, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact q8j.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := qa4 build supply
  have rBuilt : qmf cut stock r.2 r.1 := q4 cut _ history.reverse stock
  have both := qah notFit (qi8 rBuilt built)
  have hit : qfo cut ((r.1 ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact q9l (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (r.1 ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem q1h {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (known : q1rq bounds) (submask : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (viable : qsl mask target state) :
    qlt target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (qjf target state bound || qlt target bounds state) = false
    rw [q1a (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
def qn6 (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem qv2 (f : (Fin rows → Bool)) (i : Fin rows) :
    (qn6 f).getLsbD i.val = f i := by
  simp only [qn6, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem qzv (a b : (Fin rows → Bool)) :
    qn6 (fun i => a i && b i) = qn6 a &&& qn6 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, qv2 a ⟨i, hi⟩, qv2 b ⟨i, hi⟩, qv2 _ ⟨i, hi⟩]
theorem q16x (a b : (Fin rows → Bool)) :
    qn6 (fun i => a i || b i) = qn6 a ||| qn6 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, qv2 a ⟨i, hi⟩, qv2 b ⟨i, hi⟩, qv2 _ ⟨i, hi⟩]
def qyw (f : (Fin rows → Bool)) : Nat := (qn6 f).toNat
def q1gq (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  qyw fun i => word.testBit (sourceIndex i).val
theorem qwr : qyw (fun _ : Fin rows => false) = 0 := by
  have eq : qn6 (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [qv2 _ ⟨i, hi⟩]
    simp
  simp [qyw, eq]
theorem qoj (sourceIndex : Fin rows → Fin rows) : q1gq sourceIndex 0 = 0 := by
  simpa [q1gq] using (qwr (rows := rows))
theorem qrj (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1gq sourceIndex (a &&& b) = q1gq sourceIndex a &&& q1gq sourceIndex b := by
  simp only [q1gq, Nat.testBit_and, qyw, qzv, BitVec.toNat_and]
theorem qx7 (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1gq sourceIndex (a ||| b) = q1gq sourceIndex a ||| q1gq sourceIndex b := by
  simp only [q1gq, Nat.testBit_or, qyw, q16x, BitVec.toNat_or]
theorem qpg (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1gq sourceIndex (a ^^^ b) = q1gq sourceIndex a ^^^ q1gq sourceIndex b := by
  have eq : qn6 (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      qn6 (fun i => a.testBit (sourceIndex i).val) ^^^
      qn6 (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, qv2 _ ⟨i, hi⟩, qv2 _ ⟨i, hi⟩, qv2 _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [q1gq, qyw, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem q5 (sourceIndex : Fin rows → Fin rows)
    {nb oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : q1rn nb oldMask bank src minimum)
    (masks : q1gq sourceIndex newMask = oldMask)
    (goal : q1gq sourceIndex dst = src)
    (supply : ∀ w ∈ roots, qfo oldMask bank (q1gq sourceIndex w)) :
    q1rn nb newMask roots dst minimum := by
  apply qy1 (q1gq sourceIndex) (qoj sourceIndex) masks
    (fun w => by rw [qpg, masks]) (qrj sourceIndex) (qx7 sourceIndex) supply
  rwa [goal]
theorem qqj (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (q1gq sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  qv2 _ i
theorem qb5 (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (q1gq sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (qn6 _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem qpy (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : q1r1 (q192 rows) a) (bb : q1r1 (q192 rows) b)
    (eq : q1gq sourceIndex a = q1gq sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [qqj, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, q192, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
theorem q1j2 (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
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
theorem q1r3 (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1s2 (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1sc (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1se (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
def qnu (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
theorem qst {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : qnu goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := q1la op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (qkl tail).2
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
    · exact q1j2 goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q1r3 a b e i h1 h2 h3) (fun e i h1 h2 h3 => q1s2 a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact q1j2 goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q1sc a b e i h1 h2 h3) (fun e i h1 h2 h3 => q1se a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)
theorem qjg {mask goal : Nat} {k : Nat} {S : Finset Nat}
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
        · exact ⟨a, Finset.mem_insert_self .., q1r3 a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q1s2 a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., q1sc a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q1se a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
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
def qn3 (w : (Nat × Nat × Nat)) : Nat := w.1
def qq9 (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
def qbv (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p && !w.testBit n) &&
    stock.all (fun x => x == w || !x.testBit p || x.testBit n)
theorem q2g {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : qq9 mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    qn3 entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [qq9, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp, mn⟩, tp⟩, tn⟩, unequal⟩, rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, q13w p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [qn3, e] using hx)
    simpa [hw, q13w] using h
  have agree := qs7 live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [q13w, tp, falseBit] at agree
theorem q2 {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : qbv mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    qn3 entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [qbv, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, _⟩, tp⟩, tn⟩, _⟩, rest⟩ := ok
  have falseBit : target.testBit n = false := by simpa using tn
  obtain ⟨u, hu, up, un⟩ := qjg live tp falseBit
  have h := List.all_eq_true.mp rest u (sub u hu)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', up, un] at h
  rcases h with (rfl | h) | h
  · exact hu
  · simp at h
  · simp at h
theorem q3 {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : witnesses.all (qbv mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    (witnesses.map qn3).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact q2 (List.all_eq_true.mp ok entry mem) sub live
theorem q8 {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : qrd mask target)
    (masked : ∀ w ∈ stock, q1r1 mask w)
    (ok : witnesses.all (qbv mask target stock) = true)
    (bound : minimum ≤ (witnesses.map qn3).toFinset.card - 1) :
    q1rn 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q7c masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have card := Finset.card_le_card (q3 ok sub live)
  have size := (qkl live).2
  omega
theorem q1m {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : qrd mask target)
    (masked : ∀ w ∈ stock, q1r1 mask w)
    (ok : witnesses.all (qbv mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : qrd cut (target &&& cut))
    (supplies : ∀ w ∈ stock, qfo cut cutStock (w &&& cut))
    (known : q1rn 0 cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (q1o6 cut (witnesses.map qn3).toFinset).card) :
    q1rn 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q7c masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have subW := q3 ok sub live
  have subFlat : q1o6 cut (witnesses.map qn3).toFinset ⊆ q1o6 cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬qsr cut target := by simpa [qsr, qrd] using cutProper
  obtain ⟨n, budget, built⟩ := qj7 live cut submask pf
  have starts : ∀ w ∈ qdj cut S, qfo cut cutStock w := by
    intro w hw
    simp only [qdj, qm6, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys, len, built', out⟩ := qa4 built starts
  have lower := known ys built' out
  omega
def qam (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes
def q1mv (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ q1gq select mask = mask ∧ q1gq select goal = goal
def q1ij (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def q10b (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem qfe : q10b (fun _ => 0) := by
  simp [q10b]
theorem qo3 {f g : Nat → Nat} (hf : q10b f) (hg : q10b g) :
    q10b (fun w => f w ||| g w) := by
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
theorem qfx (mask n : Nat) : q10b (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem qdf (mask n : Nat) : q10b (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem qhz (move : (List (Nat × Nat) × List (Nat × Nat))) : q10b (q1ij move) := by
  obtain ⟨left, right⟩ := move
  unfold q1ij
  apply qo3
  · induction left with
    | nil => exact qfe
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qo3 (qfx part count) ih
  · induction right with
    | nil => exact qfe
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qo3 (qdf part count) ih
def q1q6 (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (q1ij step w)) move) w
theorem qnq : q10b id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem qfj {f g : Nat → Nat} (hf : q10b f) (hg : q10b g) :
    q10b (fun w => f (g w)) := by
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
theorem qgb (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : q10b (q1q6 move) := by
  induction move with
  | nil => exact qnq
  | cons op ops ih =>
    change q10b (fun w => q1q6 ops (q1ij op w))
    exact qfj ih (qhz op)
theorem qgd (select : Fin rows → Fin rows) : q10b (q1gq select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (q1gq select w).testBit ii.val = true ↔ _
    rw [qqj]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (q1gq select (2 ^ (select ii).val)).testBit ii.val = true
      rw [qqj, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (q1gq select (2^j)).testBit ii.val = true at bit
      rw [qqj, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [qb5 _ _ _ (Nat.le_of_not_gt inside)]
    simp [qb5 _ _ _ (Nat.le_of_not_gt inside)]
theorem q25 {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : q1r1 (q192 rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q1q6 move (2 ^ i.val) = q1gq select (2 ^ i.val))
    {w : Nat} (masked : q1r1 mask w) : q1q6 move w = q1gq select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [qgb, qgd]
  have source {j : Nat} (bit : w.testBit j = true) :
      q1q6 move (2^j) = q1gq select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, q192, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
theorem ql7 {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      q1gq select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (q1gq select (2 ^ j.val)).testBit pos.val = _
    rw [qqj, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [qb5 _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem q8g {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : q1r1 (q192 rows) mask)
    (gm : q1r1 mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q1q6 move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : q1q6 move mask = mask) (sameGoal : q1q6 move goal = goal) :
    q1mv mask goal select ∧ ∀ w, q1r1 mask w → q1q6 move w = q1gq select w := by
  have agree {w : Nat} (hw : q1r1 mask w) : q1q6 move w = q1gq select w :=
    q25 bm (fun i h => (basis i h).trans (ql7 left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [q1r1])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem qmh {mask w : Nat} (bm : q1r1 (q192 rows) mask)
    (bw : q1r1 mask w) : q1r1 (q192 rows) w := by
  unfold q1r1 at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem qai {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : q1mv mask goal select) (maskBounds : q1r1 (q192 rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, q1r1 mask w) :
    LiveWord mask goal k t (S.image (q1gq select)) := by
  let f := q1gq select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : q1r1 mask a) (mb : q1r1 mask b) :
      f a = f b → a = b :=
    qpy select auto.1 (qmh maskBounds ma) (qmh maskBounds mb)
  have proper {a : Nat} (ma : q1r1 mask a) (ha : qrd mask a) :
      qrd mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [q1r1]) (eq.trans (qoj select).symm)),
      fun eq => ha.2 (inj ma (by simp [q1r1]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : q1r1 mask v)
      (ms : ∀ w ∈ S, q1r1 mask w) : f v ∉ S.image f := by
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
    have mv : q1r1 mask v := by
      apply qta (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, q1r1 mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change q1gq select (mask ^^^ a) = _
      rw [qpg, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := q1la op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : q1r1 mask v := by
      apply qta (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, q1la]⟩
    have hnew : ∀ w ∈ insert v U, q1r1 mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = q1la op (f a) (f b) := by
      cases op
      · exact qrj ..
      · exact qx7 ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht
def ql5 (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => qsc (q1q6 m w) next) ws
theorem qp6 {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, q1q6 m w = q1gq select w) :
    (ql5 m ws).toFinset = ws.toFinset.image (q1gq select) := by
  induction ws with
  | nil => simp [ql5]
  | cons w ws ih =>
    change (qsc (q1q6 m w) (ql5 m ws)).toFinset = _
    rw [qfu, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def q1ej (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0
def qvw (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows
theorem qic (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (qvw w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (qvw w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]
def q110 (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := qvw w chart.val
def q1pf (mask goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, mask.testBit (q1ej chart i.val) = true ∧ goal.testBit (q1ej chart i.val) = true) ∧
  (∀ i : Fin 12, mask.testBit (q1ej chart (12 + i.val)) = true ∧ goal.testBit (q1ej chart (12 + i.val)) = false)
def qrq (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (q1pf mask goal c) (by unfold q1pf; infer_instance)
theorem qio {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : qrq mask goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    q1pf mask goal c := by
  subst chart
  unfold q1pf
  exact of_decide_eq_true ok
theorem qj3 (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (q110 chart w).testBit i = w.testBit (q1ej chart i) := by
  exact qic w chart.val i (by rw [chart.property]; exact hi)
theorem qir {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1pf mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (q1ej chart i) = true := (ok.1 ⟨i, hi⟩).1
theorem q17f {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1pf mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (q1ej chart i) = true := (ok.1 ⟨i, hi⟩).2
theorem qlr {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1pf mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (q1ej chart (12 + i)) = true := (ok.2 ⟨i, hi⟩).1
theorem q15p {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1pf mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (q1ej chart (12 + i)) = false := (ok.2 ⟨i, hi⟩).2
theorem q95 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : q1pf mask goal chart) (nd : ws.Nodup) (kw : qnu goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (q110 chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (q1ej chart p) (q1ej chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (q110 chart w))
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
      exact (rectangle _ _ _ _ (q17f ok hp) (q17f ok hp') (q15p ok hn)
        (q15p ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (q17f ok (show q / 12 < 12 by omega))
        (q15p ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (q17f ok hp) (q15p ok hn)).2
      change (label (q / 12) (q % 12)).testBit (q1ej chart (q / 12)) = true ∧
        (label (q / 12) (q % 12)).testBit (q1ej chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (q110 chart w) (q / 12) (q % 12) hp hn
        ((qj3 chart w (by omega)).trans h.1)
        ((qj3 chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw
theorem qqv {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : q1pf mask goal chart) (tight : ws.length = fuel + 1)
    (viable : qsl mask goal (fuel, 0, ws, [])) : PackedRect.rectOK1 (ws.map (q110 chart)) = true := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qkl live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 0 ≤ k + 1 at card
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  exact q95 ok nd (qst live hk)
def qrn (mask : Nat) (sign : Nat → Bool) (w : Nat) : Nat :=
  if sign w then mask ^^^ w else w
def q1y (mask goal : Nat) (ws : Finset Nat) (sign : Nat → Bool) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ ws ∧ (qrn mask sign (f e i)).testBit e = true ∧
        (qrn mask sign (f e i)).testBit i = false) ∧
    (∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
theorem qcg (mask goal : Nat) (D D' : Finset Nat) (sign sign' : Nat → Bool)
    (u v w : Nat) (c : Nat → Nat → Bool) (f : Nat → Nat → Nat)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D ∧ sign x = sign' x)
    (hf : ∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ D' ∧ (qrn mask sign' (f e i)).testBit e = true ∧
        (qrn mask sign' (f e i)).testBit i = false)
    (hr : ∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qrn mask sign' w).testBit e = true → (qrn mask sign' w).testBit i = false →
      c e i = true → (qrn mask sign u).testBit e = true ∧ (qrn mask sign u).testBit i = false)
    (hcv : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qrn mask sign' w).testBit e = true → (qrn mask sign' w).testBit i = false →
      c e i = false → (qrn mask sign v).testBit e = true ∧ (qrn mask sign v).testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    q1y mask goal D sign := by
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
      exact ⟨hmem, by simpa [qrn, hsg] using h2, by simpa [qrn, hsg] using h3⟩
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
theorem q1ok (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hai : a.testBit i <;> cases hbi : b.testBit i <;> simp_all
theorem q1o1 (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q1s1 (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> simp_all
theorem q1qx (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q6o {mask goal : Nat} {k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (tight : S.card + t = k + 1) :
    ∃ sign : Nat → Bool, q1y mask goal S sign := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, _⟩ := live
    refine ⟨fun _ => false, fun _ _ => goal, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    intro e i _ he _ hi
    exact ⟨by simp, by simpa [qrn] using he, by simpa [qrn] using hi⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, rfl, rfl, pa, fresh, tail⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · let v := mask ^^^ a
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have tailSize := (qkl tail).2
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
          (qrn mask sign a).testBit r = (qrn mask sign' v).testBit r := by
        simp only [qrn, sign, ite_true, v]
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
            by simpa [qrn, sign, hne] using h2,
            by simpa [qrn, sign, hne] using h3⟩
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
    · let v := q1la op a b
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have vB : v ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
      have tailSize := (qkl tail).2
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
        have hwa : qrn mask sign a = a := by simp [qrn, hsa, hs]
        have hwb : qrn mask sign b = b := by simp [qrn, hsb, hs]
        have hwv : qrn mask sign' v = q1la op a b := by simp [qrn, s, hs, v]
        cases op
        · exact qcg mask goal _ _ sign sign' a b v (fun _ i => !(a.testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1r3 a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1s2 a b e i h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
        · exact qcg mask goal _ _ sign sign' a b v (fun e _ => a.testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1sc a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1se a b e i h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
      | true =>
        have hwa : qrn mask sign a = mask ^^^ a := by simp [qrn, hsa, hs]
        have hwb : qrn mask sign b = mask ^^^ b := by simp [qrn, hsb, hs]
        have hwv : qrn mask sign' v = mask ^^^ q1la op a b := by simp [qrn, s, hs, v]
        cases op
        · exact qcg mask goal _ _ sign sign' a b v (fun e _ => (mask ^^^ a).testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1ok mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1o1 mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
        · exact qcg mask goal _ _ sign sign' a b v (fun _ i => !((mask ^^^ a).testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1s1 mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1qx mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
theorem q1 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    {ws : List Nat} {sign : Nat → Bool}
    (ok : q1pf mask goal chart) (nd : ws.Nodup) (kw : q1y mask goal ws.toFinset sign) :
    PackedRect.avOK1Cov (ws.map (fun w => PackedRect.rectW (q110 chart (qrn mask sign w)))) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (q1ej chart p) (q1ej chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (q110 chart (qrn mask sign w)))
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
      exact (rectangle _ _ _ _ (qir ok hp) (q17f ok hp) (qir ok hp') (q17f ok hp')
        (qlr ok hn) (q15p ok hn) (qlr ok hn') (q15p ok hn')
        (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt q (by decide)
      have member := (good _ _ (qir ok hp) (q17f ok hp) (qlr ok hn) (q15p ok hn)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (qir ok hp) (q17f ok hp) (qlr ok hn) (q15p ok hn)).2
      change (qrn mask sign (label (q / 12) (q % 12))).testBit (q1ej chart (q / 12)) = true ∧
        (qrn mask sign (label (q / 12) (q % 12))).testBit (q1ej chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (q110 chart (qrn mask sign w)) (q / 12) (q % 12) hp hn
        ((qj3 chart _ (by omega)).trans h.1)
        ((qj3 chart _ (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1Cov_sound partition
  simpa only [List.map_map, Function.comp_def, part] using hw
def qjn {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem qaq {α : Type} (word : Nat) (cont : Nat → α) :
    qjn word cont = cont word := by cases word <;> rfl
def qf8 (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => qjn w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem q8m (words : List Nat) (cont : List Nat → Bool) :
    qf8 words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change qjn w (fun v => qf8 ws (fun rest => cont (v :: rest))) = _
    rw [qaq, ih]
def q97 (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    qjn (fuel - qxn mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        qf8 (qnh mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            qf8 (qet mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                let r := qdd mask needed history.reverse stock
                qf8 r.1 (fun replay =>
                  decide (r.2 + remNot ≤ boundNb) && decide (replay.length + remaining < lower) &&
                    ws.all (fun w => qq6 mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)
theorem q15 (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) :
    q97 target state bound = qjf target state bound := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, mask, stock, lower, goal⟩ := bound
  simp [q97, qjf, q8m, qaq, Nat.blt_eq]
def q8d (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => q97 target state bound || later) bounds
theorem q21 (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    q8d target bounds state = qlt target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (q97 target state bound || q8d target bounds state) =
      (qjf target state bound || qlt target bounds state)
    rw [q15, ih]
def qcx (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (qn3 entry))
def q15m (mask : Nat) (stock : List Nat) (fuel remNot : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (q128 stock fuel remNot token) else none
      else (previous (parent - 1)).bind (qp3 mask token)) (fuel + 1)) i
def q1rl (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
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
               | some m => saved.2.2.1 == ql5 m state.2.2.1
def qlm (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      qjn (p &&& w) (fun up =>
        qjn (n &&& w) (fun down =>
          rest up down &&
            qjn (p ^^^ up) (fun offP =>
              qjn (if directed then n else n ^^^ down) (rest offP))))) ws
theorem qot {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem q2x {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : qlm directed ws positive negative = false) :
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
      qjn (positive &&& w) (fun up =>
        qjn (negative &&& w) (fun down =>
          qlm directed ws up down &&
            qjn (positive ^^^ up) (fun offP =>
              qjn (if directed then negative else negative ^^^ down)
                (qlm directed ws offP))))) = false at fail
    simp only [qaq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p, n, hp, hn, agree⟩ := ih off
      have hp' := qot hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply qot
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
theorem q73 {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : q1r1 mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    qlm directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : qlm directed ws goal (mask ^^^ goal) = false := by
    cases h : qlm directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, agree⟩ := q2x openPair
  have pm := qbm goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => qbm goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := qs7 live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode, q13w] using agree w (List.mem_toFinset.mp hw))
    simp [q13w, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w, hw, a, b⟩ := qjg live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same
def qqt (ws : List Nat) : Nat → Nat → (Nat × Nat) :=
  List.rec
    (fun p n => if Nat.beq p 0 || Nat.beq n 0 then (0, 0) else (p, n))
    (fun w _ rest p n =>
      if Nat.beq p 0 || Nat.beq n 0 then (0, 0)
      else
        qjn (p &&& w) (fun up =>
          qjn (n &&& w) (fun down =>
            let r1 := rest up down
            qjn (p ^^^ up) (fun offP =>
              let r2 := rest offP n
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))) ws
theorem q8i {ws : List Nat} {positive negative : Nat} :
    (∀ p, (qqt ws positive negative).1.testBit p = true →
      ∃ n, positive.testBit p = true ∧ negative.testBit n = true ∧
        ∀ w ∈ ws, w.testBit p = true → w.testBit n = true) ∧
    (∀ n, (qqt ws positive negative).2.testBit n = true →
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
        else qjn (positive &&& w) (fun up =>
          qjn (negative &&& w) (fun down =>
            let r1 := qqt ws up down
            qjn (positive ^^^ up) (fun offP =>
              let r2 := qqt ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).1.testBit p = true at hp
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, qaq, Nat.testBit_or, Bool.or_eq_true] at hp
        rcases hp with h1 | h2
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).1 p h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨n, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).1 p h2
          have hpo := qot hp'
          refine ⟨n, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hp
    · intro n hn
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0)
        else qjn (positive &&& w) (fun up =>
          qjn (negative &&& w) (fun down =>
            let r1 := qqt ws up down
            qjn (positive ^^^ up) (fun offP =>
              let r2 := qqt ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).2.testBit n = true at hn
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, qaq, Nat.testBit_or, Bool.or_eq_true] at hn
        rcases hn with h1 | h2
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).2 n h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨p, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).2 n h2
          have hpo := qot hp'
          refine ⟨p, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hn
theorem q7k {mask goal : Nat} {k : Nat} {S : Finset Nat}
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
        obtain ⟨w, hw, wp, wn⟩ := qjg tail hp hn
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
          cases op <;> simp only [q1la, Bool.false_eq_true, ite_true, ite_false,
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
              · exact ⟨a, Finset.mem_insert_self .., q1r3 a b p n wp wn (by simp [ha])⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q1s2 a b p n wp wn (by cases h' : a.testBit n <;> simp_all)⟩
            · by_cases ha : a.testBit p = true
              · exact ⟨a, Finset.mem_insert_self .., q1sc a b p n wp wn ha⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q1se a b p n wp wn (by cases h' : a.testBit p <;> simp_all)⟩
          · exact Or.inl ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU), wp, wn⟩
        · exact Or.inr hneg
theorem qfa {mask goal : Nat} {ws : List Nat} {k : Nat}
    (goalMask : q1r1 mask goal) (live : LiveWord mask goal k 1 ws.toFinset) :
    let miss := qqt ws goal (mask ^^^ goal)
    qlm true ws miss.2 miss.1 = true := by
  dsimp only
  by_contra fail
  have openPair : qlm true ws (qqt ws goal (mask ^^^ goal)).2
      (qqt ws goal (mask ^^^ goal)).1 = false := by
    cases h : qlm true ws (qqt ws goal (mask ^^^ goal)).2
        (qqt ws goal (mask ^^^ goal)).1 <;> simp_all
  obtain ⟨n1, p2, hn1, hp2, hfall⟩ := q2x openPair
  obtain ⟨p1, hp1, hmn1, hall1⟩ := (q8i (ws := ws) (positive := goal) (negative := mask ^^^ goal)).2 n1 hn1
  obtain ⟨n2, hp2g, hmn2, hall2⟩ := (q8i (ws := ws) (positive := goal) (negative := mask ^^^ goal)).1 p2 hp2
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => qbm goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have xn1 := negInfo hmn1
  have xn2 := negInfo hmn2
  obtain ⟨h, hmono, hsep⟩ := q7k live
  have hn1_h : h.testBit n1 = true := by
    rcases hsep p1 n1 (qbm goalMask hp1) hp1 xn1.1 xn1.2 with ⟨w, hw, wp, wn⟩ | ⟨_, h1⟩
    · have := hall1 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h1
  have hp2_h : h.testBit p2 = false := by
    rcases hsep p2 n2 (qbm goalMask hp2g) hp2g xn2.1 xn2.2 with ⟨w, hw, wp, wn⟩ | ⟨h0, _⟩
    · have := hall2 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h0
  have hcont := hmono n1 p2 (fun w hw => by simpa using hfall w (List.mem_toFinset.mp hw)) hn1_h
  simp [hp2_h] at hcont
def q10j (ws : List Nat) (idx p n seenP seenN : Nat) (acc : Nat × Nat) : Nat × Nat :=
  if Nat.beq p 0 || Nat.beq n 0 then acc
  else match ws with
  | [] => (acc.1 ||| seenP, acc.2 ||| seenN)
  | w :: rest =>
    qjn (p &&& w) fun p1 =>
      qjn (n &&& w) fun n1 =>
        qjn (p ^^^ p1) fun p0 =>
          qjn (n ^^^ n1) fun n0 =>
            let a1 := q10j rest (idx + 1) p1 n1 seenP seenN acc
            let a2 := q10j rest (idx + 1) p0 n0 seenP seenN a1
            if Nat.beq seenP 0 && Nat.beq seenN 0 then
              let bit := 1 <<< idx
              let a3 := q10j rest (idx + 1) p1 n0 bit 0 a2
              q10j rest (idx + 1) p0 n1 0 bit a3
            else a2
def qc (mask : Nat) (c : { rows : List Nat // rows.length = 24 })
    (fpMask fnMask : Nat) : List Nat → Nat → Nat → (List Nat → Bool) → Bool
  | [], _, _, k => k []
  | w :: rest, idx, ambig, k =>
    if fpMask.testBit idx then
      qjn (PackedRect.rectW (q110 c w)) fun rw =>
        qc mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if fnMask.testBit idx then
      qjn (PackedRect.rectW (q110 c (mask ^^^ w))) fun rw =>
        qc mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if ambig == 0 then false
    else
      qjn (PackedRect.rectW (q110 c w)) fun rwP =>
        qjn (PackedRect.rectW (q110 c (mask ^^^ w))) fun rwN =>
          qc mask c fpMask fnMask rest (idx + 1) (ambig - 1) (fun tl => k (rwP :: tl) && k (rwN :: tl))
def qat (mask goal : Nat) (c : { rows : List Nat // rows.length = 24 }) (ws : List Nat) : Bool :=
  let u := q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)
  if !Nat.beq (u.1 &&& u.2) 0 then true
  else qc mask c u.1 u.2 ws 0 4 (fun rws => !PackedRect.avOK1Cov rws)
theorem qc1 {mask : Nat} {all : List Nat} {sign : Nat → Bool} {f : Nat → Nat → Nat}
    {ws : List Nat} {idx p n seenP seenN : Nat} {acc : Nat × Nat}
    (hDrop : all.drop idx = ws)
    (hAcc : (∀ j, acc.1.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, acc.2.testBit j = true → sign (all.getD j 0) = true))
    (hAct : ∀ p' n', p.testBit p' = true → n.testBit n' = true →
      (seenP = 0 ∧ seenN = 0 →
        f p' n' ∈ ws ∧ mask.testBit p' = true ∧ mask.testBit n' = true ∧
        (qrn mask sign (f p' n')).testBit p' = true ∧
        (qrn mask sign (f p' n')).testBit n' = false) ∧
      ((seenP ≠ 0 ∨ seenN ≠ 0) →
        (∀ u ∈ ws, u.testBit p' = u.testBit n') →
        (∀ j, seenP.testBit j = true → sign (all.getD j 0) = false) ∧
        (∀ j, seenN.testBit j = true → sign (all.getD j 0) = true))) :
    (∀ j, (q10j ws idx p n seenP seenN acc).1.testBit j = true → sign (all.getD j 0) = false) ∧
    (∀ j, (q10j ws idx p n seenP seenN acc).2.testBit j = true → sign (all.getD j 0) = true) := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! hall
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i; simp [hall i]
  have sepNe {u : Nat} {p' n' : Nat} (hmp : mask.testBit p' = true) (hmn : mask.testBit n' = true)
      (h1 : (qrn mask sign u).testBit p' = true)
      (h2 : (qrn mask sign u).testBit n' = false)
      (heq : u.testBit p' = u.testBit n') : False := by
    cases hs : sign u <;> simp only [qrn, hs, Bool.false_eq_true, ite_false, ite_true,
      Nat.testBit_xor, hmp, hmn, heq] at h1 h2
    · exact Bool.noConfusion (h1.symm.trans h2)
    · exact Bool.noConfusion (h1.symm.trans h2)
  induction ws generalizing idx p n seenP seenN acc with
  | nil =>
    unfold q10j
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
    unfold q10j
    by_cases h0 : (Nat.beq p 0 || Nat.beq n 0) = true
    · simp only [h0, ite_true]; exact hAcc
    · simp only [h0, Bool.false_eq_true, ite_false, qaq]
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
      have hA1 : (∀ j, (q10j rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (q10j rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).2.testBit j = true →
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
      have hA2 : (∀ j, (q10j rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (q10j rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (q10j rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (q10j rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).2.testBit j = true →
            sign (all.getD j 0) = true) := by
        apply ih hDrop' hA1
        intro p' n' hp' hn'
        have hp0 := qot hp'
        have hn0 := qot hn'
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
          have hn0 := qot hn'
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
                simp only [qrn, hs, ite_true, Nat.testBit_xor, hmp, hp'.2] at h1
                simp at h1
            exact ⟨fun j hj => by rw [bitTest j hj, hwEq]; exact hsw, fun j hj => by simp at hj⟩)
        apply ih hDrop' hA3
        intro p' n' hp' hn'
        have hp0 := qot hp'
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
              simp only [qrn, hs, Bool.false_eq_true, ite_false] at h1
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
    k (xs.map (fun w => PackedRect.rectW (q110 c (qrn mask sign w)))) = true := by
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
          simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false, qaq] at hok
          have r := ih hDrop' hok
          rcases Bool.and_eq_true_iff.mp r with ⟨rP, rN⟩
          cases hs : sign w
          · simpa [qrn, hs] using rP
          · simpa [qrn, hs] using rN
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false, ite_true, qaq] at hok
        have hs : sign w = true := by rw [← hwEq]; exact hMask.2 idx hfn
        simpa [qrn, hs] using ih hDrop' hok
    · simp only [hfp, ite_true, qaq] at hok
      have hs : sign w = false := by rw [← hwEq]; exact hMask.1 idx hfp
      simpa [qrn, hs] using ih hDrop' hok
theorem qf5 {mask goal fuel : Nat} {c : { rows : List Nat // rows.length = 24 }} {ws : List Nat}
    (goalMask : q1r1 mask goal) (ok : q1pf mask goal c) (tight : ws.length = fuel)
    (viable : qsl mask goal (fuel, 1, ws, [])) :
    qat mask goal c ws = false := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qkl live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 1 ≤ k + 1 at card
  have hk : ws.toFinset.card + 1 = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  obtain ⟨sign, skw⟩ := q6o live hk
  have rectTrue := q1 ok nd skw
  obtain ⟨f, hf, _⟩ := skw
  apply Bool.eq_false_iff.mpr
  intro hbad
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => qbm goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have hU := qc1 (all := ws) (sign := sign) (f := f) (ws := ws) (idx := 0)
    (p := goal) (n := mask ^^^ goal) (seenP := 0) (seenN := 0) (acc := (0, 0))
    (by simp) ⟨fun j h => by simp at h, fun j h => by simp at h⟩ (fun p' n' hp' hn' => by
      have pm := qbm goalMask hp'
      have nm := negInfo hn'
      have fspec := hf p' n' pm hp' nm.1 nm.2
      exact ⟨fun _ => ⟨List.mem_toFinset.mp fspec.1, pm, nm.1, fspec.2.1, fspec.2.2⟩,
        fun hne _ => False.elim (hne.elim (fun h => h rfl) (fun h => h rfl))⟩)
  unfold qat at hbad
  dsimp only at hbad
  by_cases hcon : (Nat.beq ((q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
      (q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0) = false
  · have hne : ((q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) ≠ 0 := by
      intro hz; simp [hz] at hcon
    have hex : ∃ j, ((q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2).testBit j = true := by
      by_contra! hall
      apply hne; apply Nat.eq_of_testBit_eq; intro i; simp [hall i]
    obtain ⟨j, hj⟩ := hex
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact Bool.noConfusion ((hU.1 j hj.1).symm.trans (hU.2 j hj.2))
  · have hzt : Nat.beq ((q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0 = true := by
      cases h : Nat.beq _ 0 <;> simp_all
    simp only [hzt, Bool.not_true, Bool.false_eq_true, ite_false] at hbad
    have contra := q0 (all := ws) (idx := 0) (by simp) hU hbad
    simp [rectTrue] at contra
def qe9 (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      qjn tag.1 (fun up => qjn tag.2 (fun down =>
        next (fun tail => k ((up, down) :: tail))))) tags) use
theorem qa2 (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    qe9 tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a, b⟩ := tag
    change qjn a (fun up => qjn b (fun down =>
      qe9 rest (fun tail => use ((up, down) :: tail)))) = _
    simp only [qaq, ih]
def q1l (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2
def qk6 (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))
def qgk (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0, 0, 0))
    (fun tag _ more k =>
      qjn (q1l directed full tag) (fun column =>
        more (fun acc =>
          qjn (acc.1 ||| column) (fun once =>
            qjn (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              qjn (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once, twice, thrice)))))))
    tags) use
theorem qa7 (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : qgk directed full tags use =
    use (tags.foldr (fun tag acc => qk6 acc (q1l directed full tag)) (0, 0, 0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change qjn (q1l directed full tag) (fun column =>
      qgk directed full tags (fun acc =>
        qjn (acc.1 ||| column) (fun once =>
          qjn (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            qjn (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once, twice, thrice)))))) = _
    simp only [qaq, ih]
    rfl
def qqn (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      qjn (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset + shift))) 8) value 0
def qhf (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else q1l directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else q1l directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  qjn ((rest ||| q1l directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [q1s7 sample.1 18 (qqn missing)])
def qgi (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)
theorem qky {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : q1r1 mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : qgi mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code, _, check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := qs7 live ((qbm masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, q13w] using pair)
    simp [q13w, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word, mem, on, off⟩ := qjg live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode, on, off] at pair
def q13d (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           !qlm true ws goal (mask ^^^ goal) ||
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (q110 c)))
            else false)
         else
           !qlm false ws goal (mask ^^^ goal) ||
           cut state ||
           (if remNot == 1 then
              (let miss := qqt ws goal (mask ^^^ goal)
               !qlm true ws miss.2 miss.1) ||
              (if ws.length == fuel then
                 chart.any (fun c => qat mask goal c ws)
               else false)
            else false))))
def qi0 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (q110 c)))
            else false) ||
           !qlm true ws goal (mask ^^^ goal)
         else
           cut state ||
           (if remNot == 1 then
              (if ws.length == fuel then
                 chart.any (fun c => qat mask goal c ws)
               else false) ||
              (let miss := qqt ws goal (mask ^^^ goal)
               !qlm true ws miss.2 miss.1)
            else false) ||
           !qlm false ws goal (mask ^^^ goal))))
theorem q32 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    qi0 mask goal chart cut state = q13d mask goal chart cut state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  unfold qi0 q13d
  dsimp only
  congr 1; congr 1; congr 1
  cases remNot with
  | zero =>
    simp only [beq_self_eq_true, ite_true]
    cases qlm true ws goal (mask ^^^ goal) <;> cases cut (fuel, 0, ws, history) <;> simp
  | succ r =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false]
    cases r with
    | zero =>
      simp only [beq_self_eq_true, ite_true]
      cases qlm false ws goal (mask ^^^ goal) <;> cases cut (fuel, 1, ws, history) <;>
        cases (if ws.length == fuel then chart.any (fun c => qat mask goal c ws) else false) <;>
        cases qlm true ws (qqt ws goal (mask ^^^ goal)).2 (qqt ws goal (mask ^^^ goal)).1 <;> simp
    | succ r =>
      cases qlm false ws goal (mask ^^^ goal) <;> cases cut (fuel, r + 2, ws, history) <;> simp
def qjp (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1
def qt7 (n fuel remNot token : Nat) : Bool :=
  let op := token / 4 % 3
  let nextRem := if op == 2 then remNot - 1 else remNot
  qjp n op (token % 4) + nextRem > (fuel - 1) + 1
def q1hx (ws : List Nat) (op keep x y : Nat) : List Nat :=
  q16g (op == 2 || keep.testBit 1) y (q16g (keep.testBit 0) x ws)
def qor (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x
def qd3 (mask : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (a b op keep x y out : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, remNot, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    let nextRem := if op == 2 then remNot - 1 else remNot
    some (fuel - 1, nextRem, qsc out (q1hx ws op keep x y), (out, x, y) :: history)
theorem q7i {mask a b op keep : Nat} {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.2.1.getD a 0
    let y := state.2.2.1.getD b 0
    qd3 mask state a b op keep x y (qor mask op x y) =
      qp3 mask (q12n a b op keep) state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨keepEq, opEq, aEq, bEq⟩ := qad (a := a) hb hop hk
  simp only [qp3, keepEq, opEq, aEq, bEq]
  rfl
def qn8 (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, q1s7 positive width i, q1s7 negative width i) :: next (i + 1)) stock) 0
def qqe (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token
def qtb (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank
def qkn (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank
def qrv (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4 * 3 * 64)) (0, 0, 0)
  let y := bank.getD (token / (4 * 3) % 64) (0, 0, 0)
  let tag := (qor mask op x.1 y.1, qor full op x.2.1 y.2.1, qor full op x.2.2 y.2.2)
  qkn tag (qtb (op == 2 || keep.testBit 1) y.1 (qtb (keep.testBit 0) x.1 bank))
def qij (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then qqe root token
      else qrv mask (q192 width) token (previous (parent - 1))) (fuel + 1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags
def qm8 (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& q192 512) ||| (tail <<< 512)) ws
def qkj (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n
def qpn (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512 * a)) ||| (if right then 0 else 1 <<< (512 * b))
def qgz (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    qjn code (fun code =>
      qjn (code &&& 511) (fun p =>
        qjn (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))
theorem qny {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (qm8 ws).testBit (512 * i + row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& q192 512) ||| (qm8 ws <<< 512)).testBit (512 * i + row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [q192, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512 * i.succ + row := by omega
      have offset : 512 * i.succ + row - 512 = 512 * i + row := by omega
      have past : ¬ 512 * i.succ + row < 512 := by omega
      simp [crossed, offset, q192, Nat.testBit_two_pow_sub_one, past, ih hi]
theorem qo8 {length i : Nat} (inside : i < length) :
    (qkj length).testBit (512 * i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (qkj length <<< 512)).testBit (512 * i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512 * i.succ := by omega
      have offset : 512 * i.succ - 512 = 512 * i := by omega
      simp [crossed, offset, ih hi]
def q5f (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat))
    (tags : List (Nat × Nat)) : Bool :=
  let (fuel, remNot, ws, _) := state
  let n := ws.length
  (n ≤ 64) && (remNot != 0 || !ws.contains goal) &&
  qjn (qm8 ws) (fun packed =>
    qjn (qkj n) (fun marks =>
      qe9 tags (fun tags =>
    qjn (q192 sample.2) (fun full =>
      qgk false full tags (fun normal =>
        qgk true full tags (fun tight =>
          let visit := fun a b op retains =>
            qjn (ws.getD a 0) (fun x =>
              qjn (ws.getD b 0) (fun y =>
                qjn (qor mask op x y) (fun out =>
                  if out == 0 || out == mask || ws.contains out then true else
                    let xs := tags.getD a (0, 0)
                    let ys := tags.getD b (0, 0)
                    qjn (qor full op xs.1 ys.1) (fun up =>
                      qjn (qor full op xs.2 ys.2) (fun down =>
                        let nextRem := if op == 2 then remNot - 1 else remNot
                        let directed := nextRem == 0
                        q113 0 retains (fun keep =>
                          let token := q12n a b op keep
                          if qt7 n fuel remNot token then true else
                            let pairs := qhf sample full normal tight xs ys (up, down) directed op keep
                            let erased := qpn a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                            if qgz mask goal packed marks erased out directed pairs then true
                            else match qd3 mask state a b op keep x y out with
                            | none => true
                            | some (cfuel, crem, cws, chist) => qf8 cws (fun forced =>
                              let child := (cfuel, crem, forced, chist)
                              reference token child || qi0 mask goal chart cut child)))))))
          if remNot == 0 then
            let binRet := if n > fuel then 1 else if n == fuel then 3 else 4
            q113 0 n (fun a =>
              q113 (a + 1) (n - (a + 1)) (fun b =>
                q113 0 2 (fun op => visit a b op binRet)))
          else
            let r := remNot - 1
            let unRet := if n + r > fuel then 0 else if n + r == fuel then 1 else 2
            let binRet := if n + r > fuel then 0 else if n + r == fuel then 1 else if n + r + 1 == fuel then 3 else 4
            q113 0 n (fun a =>
              visit a a 2 unRet && q113 (a + 1) (n - (a + 1)) (fun b =>
                q113 0 2 (fun op => visit a b op binRet)))))))))
def qsw (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem qbb {mask : Nat} {ws : List Nat} (ok : qsw mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, q1r1 mask w := by
  simp only [qsw, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
def qkq (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat))))
    (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, remNot, ws, history) => qf8 ws (fun forced =>
      qsw mask forced && q5f mask goal chart cut
        (q1rl count states moves links (i + 1)) (fuel, remNot, forced, history) sample (tags i))
def qhk (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel remNot : Nat) : Bool :=
  q113 0 (2 ^ stock.length) fun token =>
    let state := q128 stock fuel remNot token
    !qcx witnesses state.2.2.1 || q13d mask goal chart cut state || reference token state
theorem qlx {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q1r1 mask goal) (chartOK : ∀ c, chart = some c → q1pf mask goal c)
    (viable : qsl mask goal state) (noCut : cut state = false) :
    q13d mask goal chart cut state = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  have ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qkl live).2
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
      simp [q13d, fit0, hm]
    · have dir := q73 (directed := true) masked live (fun _ => rfl)
      by_cases tight : ws.length = fuel + 1
      · have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (q110 c))) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qsl mask goal (fuel, 0, ws, []) := viable
            have ok := qqv (chartOK c opt) tight vt
            simp [ok]
        simp [q13d, fit0, hz, tight, dir, noCut, noChart]
      · simp [q13d, fit0, hz, tight, dir, noCut]
  | succ rem =>
    have hpos : fuel ≠ 0 := by
      intro hz; subst hz
      have kz : k = 0 := by omega
      subst k
      obtain ⟨h0, _, _⟩ := live
      exact Nat.succ_ne_zero rem h0
    have hne0 : (rem + 1 == 0) = false := by simp
    have hne0' : (rem + 1 != 0) = true := by simp
    have sep := q73 (directed := false) masked live (by simp)
    cases rem with
    | zero =>
      have ch1 := qfa masked live
      by_cases tight : ws.length = fuel
      · have noChart : chart.any (fun c => qat mask goal c ws) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qsl mask goal (fuel, 1, ws, []) := viable
            have ok := qf5 masked (chartOK c opt) tight vt
            simp [ok]
        simp [q13d, fit, hpos, tight, sep, ch1, noCut, noChart]
      · simp [q13d, fit, hpos, tight, sep, ch1, noCut]
    | succ rem =>
      simp [q13d, fit, hpos, sep, noCut]
theorem q9g (w : Nat) (ws : List Nat) :
    (qsc w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: qsc w ws).length = _
    split <;> simp [ih]
theorem qdz (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (q16g keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [q16g]
theorem qkc {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qp3 mask token state = some child)
    (wide : qt7 state.2.2.1.length state.1 state.2.1 token = true) :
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
  let rest := q16g b y (q16g a x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then remNot == 0 || i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qsc z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qsc z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  rw [← eq]
  change (qsc z rest).length + nextRem > fuel - 1 + 1
  rw [q9g]
  have h1 := qdz a x ws
  have h2 := qdz b y (q16g a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 + nextRem > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
theorem qq3 {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ q16g keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [q16g, nd.mem_erase_iff, and_comm] using h
  · simpa [q16g] using h
theorem qj5 {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (q16g keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd
theorem qa {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : qgz mask goal (qm8 ws) (qkj ws.length)
      (qpn a b left right) out directed pairs = true) :
    qgi mask goal directed
      (out :: q16g right (ws.getD b 0) (q16g left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code, mem, verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code, mem, ?_⟩
  simp only [qaq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp, hn⟩, neg⟩, List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := qq3 (qj5 nd left (ws.getD a 0)) later
  have leftMem := qq3 nd rightMem.1
  obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (qpn a b left right).testBit (512 * i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512 * j)).testBit (512 * i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512 * j ≠ 512 * i by omega]
    simp [qpn, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := qkj ws.length
  let signal := qm8 ws
  have mark : marks.testBit (512 * i) = true := qo8 inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512 * i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, qny inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512 * i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ qpn a b left right)).testBit (512 * i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px, nx, pt, nt, Nat.testBit_and, Nat.testBit_xor, mark, omitted, p, n] at h ⊢
theorem qki {mask goal a b op keep out : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q1r1 mask goal) (viable : qsl mask goal child)
    (parent : state.2.2.1.Nodup) (eval : qd3 mask state a b op keep
      (state.2.2.1.getD a 0) (state.2.2.1.getD b 0) out = some child) (pairs : List Nat) :
    qgz mask goal (qm8 state.2.2.1) (qkj state.2.2.1.length)
      (qpn a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      ((if op == 2 then state.2.1 - 1 else state.2.1) == 0) pairs = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := qa parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := q1hx ws op keep x y
  let nextRem := if op == 2 then remNot - 1 else remNot
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qsc out bank, (out, x, y) :: history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h, h'] at eval
  have eq : (fuel - 1, nextRem, qsc out bank, (out, x, y) :: history) = child := by simpa [h, h'] using eval
  subst child
  obtain ⟨nd, k, cap, live⟩ := viable
  have same : (out :: bank).toFinset = (qsc out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, qe0]
  have openBank := qky (pairs := pairs) (directed := nextRem == 0) masked
    (show LiveWord mask goal k nextRem (out :: bank).toFinset by rwa [same])
    (fun h0 => beq_iff_eq.mp h0)
  exact Bool.noConfusion (closed.symm.trans openBank)
theorem qs2 {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {ref : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : q5f mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : qp3 mask (q12n a b op keep) state = some child)
    (masked : q1r1 mask goal) (viable : qsl mask goal child) (nd : state.2.2.1.Nodup)
    (openChild : q13d mask goal chart cut child = false) :
    ref (q12n a b op keep) child = true := by
  have narrow : qt7 state.2.2.1.length state.1 state.2.1 (q12n a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := qkc eval h
    obtain ⟨f, rn, w, path⟩ := child
    simp [q13d, tooMany] at openChild
  have openChild' : qi0 mask goal chart cut child = false := by
    rwa [q32]
  have fuelPos : 0 < state.1 := by
    obtain ⟨f, rn, w, h⟩ := state
    change 0 < f
    by_contra hf
    have hf0 : f = 0 := by omega
    simp [qp3, hf0] at eval
  obtain ⟨fuel, remNot, ws, history⟩ := state
  dsimp only at ha legal eval nd narrow fuelPos
  have notStale : ∀ {x y out : Nat},
      qd3 mask (fuel, remNot, ws, history) a b op keep x y out = some child →
      (out == 0 || out == mask || ws.contains out) = false := by
    intro x y out hd
    by_contra hst
    have hst' : (out == 0 || out == mask || ws.contains out) = true := by
      cases h : (out == 0 || out == mask || ws.contains out) <;> simp_all
    unfold qd3 at hd
    simp only [qd3] at *
    simp at hd
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hst'
    rcases hst' with (h | h) | h <;> simp_all
  have tbSmall : (0 : Nat).testBit 0 = false ∧ (0 : Nat).testBit 1 = false ∧
      (1 : Nat).testBit 0 = true ∧ (1 : Nat).testBit 1 = false ∧
      (2 : Nat).testBit 0 = false ∧ (2 : Nat).testBit 1 = true ∧
      (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
  simp only [q5f, qa2, qaq, qa7,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have body := checked.2
  cases remNot with
  | zero =>
    simp only [beq_self_eq_true, ite_true] at body
    rcases legal with ⟨_, _, hne, _⟩ | ⟨ab, hb, hop, hk⟩
    · exact False.elim (hne rfl)
    · have fields := q7i (mask := mask) (state := (fuel, 0, ws, history))
        (a := a) (b := b) (op := op) (keep := keep) (by omega) (by omega) hk
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qjp ws.length op keep ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := qad (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qjp ws.length op keep ≤ fuel - 1 + 1 := by
          simpa [qt7, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length > fuel then 1 else if ws.length == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qjp, hop2, Bool.false_or] at hfit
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
      have atA := qk9 body (i := a) (Nat.zero_le _) (by simpa using ha)
      have atB := qk9 atA (i := b) (by omega) (by omega)
      have atOp := qk9 atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qk9 atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qki (state := (fuel, 0, ws, history)) masked viable nd direct
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q8m, early, openChild', Bool.or_false] using atKeep
  | succ rem =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false] at body
    have atA := qk9 body (i := a) (Nat.zero_le _) (by simpa using ha)
    rcases Bool.and_eq_true_iff.mp atA with ⟨unary, binary⟩
    rcases legal with ⟨rfl, rfl, _, hk⟩ | ⟨ab, hb, hop, hk⟩
    · have fields := q7i (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := a) (op := 2) (keep := keep) (by omega) (by decide) (by omega)
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qjp ws.length 2 keep + rem ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := qad (a := a) (by omega : a < 64) (by decide : 2 < 3) (by omega : keep < 4)
        have h : qjp ws.length 2 keep + rem ≤ fuel - 1 + 1 := by
          simpa [qt7, ke, oe] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0 else if ws.length + (rem + 1 - 1) == fuel then 1 else 2) := by
        simp only [qjp, beq_self_eq_true, Bool.true_or, ite_true, Nat.sub_zero] at hfit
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
      have atKeep := qk9 unary (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qki (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q8m, early, openChild', Bool.or_false] using atKeep
    · have fields := q7i (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := b) (op := op) (keep := keep) (by omega) (by omega) hk
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qjp ws.length op keep + (rem + 1) ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := qad (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qjp ws.length op keep + (rem + 1) ≤ fuel - 1 + 1 := by
          simpa [qt7, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0
          else if ws.length + (rem + 1 - 1) == fuel then 1
          else if ws.length + (rem + 1 - 1) + 1 == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qjp, hop2, Bool.false_or] at hfit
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
      have atB := qk9 binary (i := b) (by omega) (by omega)
      have atOp := qk9 atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qk9 atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qki (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q8m, early, openChild', Bool.or_false] using atKeep
theorem qbs {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qp3 mask token state = some child)
    (masked : ∀ w ∈ state.2.2.1, q1r1 mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.2.1, q1r1 mask w := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := q16g (op == 2 || keep.testBit 1) y (q16g (keep.testBit 0) x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qsc z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qsc z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega, ?_⟩
  have read (i : Nat) : qfo mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : q1r1 mask z := by
    apply qta masked
    unfold z
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inl rfl⟩
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inr rfl⟩
    · exact Or.inl ⟨x, read _, rfl⟩
  intro w hw
  rcases qe0.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply qou (keep.testBit 0) x ws w
    exact qou (op == 2 || keep.testBit 1) y _ w other
def qrb (mask goal : Nat) (width : Nat)
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, q1mv mask goal select ∧
      ∀ w, q1r1 mask w → q1q6 m w = q1gq select w
def q1eq (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) :
    Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray
def qe {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& q192 width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q1q6 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q1q6 move mask = mask ∧ q1q6 move goal = goal
def qaa {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& q192 width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q1q6 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q1q6 move mask = mask ∧ q1q6 move goal = goal)
theorem qn {width : Nat} {mask goal : Nat}
    {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : qaa mask goal entry = true) : qe mask goal entry := by
  rcases entry with ⟨move, select, inverse⟩
  unfold qe
  exact of_decide_eq_true ok
theorem q98 {width : Nat} {mask goal : Nat}
    {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (qaa mask goal) = true) :
    qrb mask goal width (q1eq cert) := by
  intro i m get
  simp only [q1eq, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move, select, inverse⟩
    obtain ⟨left, right, bm, gm, basis, mm, mg⟩ :=
      qn (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, q8g left right bm gm basis mm mg⟩
theorem qwf {mask goal : Nat} {width count : Nat}
    {states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : q1r1 (q192 width) mask)
    (valid : qrb mask goal width moves)
    (masked : ∀ w ∈ state.2.2.1, q1r1 mask w)
    (ok : q1rl count states moves links parent token state = true)
    {k : Nat} (live : LiveWord mask goal k state.2.1 state.2.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧ saved.2.1 = state.2.1 ∧
      LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  unfold q1rl at ok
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
          have same : saved.2.2.1 = ql5 m state.2.2.1 := beq_iff_eq.mp last
          rw [same, qp6 (fun w hw => agree w (masked w hw))]
          exact qai auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
theorem qoa {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : q1r1 (q192 width) mask)
    (goalMask : q1r1 mask goal)
    (chartOK : ∀ c, chart = some c → q1pf mask goal c)
    (cutSound : ∀ s, qsl mask goal s → cut s = false)
    (autos : qrb mask goal width moves)
    (verified : q113 0 count (qkq mask goal chart cut count
      (q15m mask stock fuel remInit forest) moves links sample tags) = true) :
    ∀ cap i saved, i < count → q15m mask stock fuel remInit forest i = some saved →
      saved.1 = cap → ∀ k, k ≤ cap → ¬LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k kBound live
    rcases s with ⟨remaining, remNot, words, history⟩
    let s : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, remNot, words, history)
    let states := q15m mask stock fuel remInit forest
    change states i = some s at stateEq
    have checked := qk9 verified (Nat.zero_le i) (by simpa using iBound)
    change qkq mask goal chart cut count states moves links sample tags i = true at checked
    simp only [qkq, stateEq, q8m, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := qbb checked.1
    have ok := checked.2
    have viable : qsl mask goal s := ⟨nd, k, sFuel ▸ kBound, live⟩
    have scanned := ok
    simp only [q5f, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases qk7 wide viable with ⟨hr0, hit⟩ | ⟨child, possible, cv⟩
    · change remNot = 0 at hr0
      have hmem : words.contains goal = true := List.contains_iff_mem.mpr hit
      change (remNot != 0 || !words.contains goal) = true at absent
      rw [hr0, hmem] at absent
      simp at absent
    obtain ⟨a, b, op, keep, ha, legal, eval⟩ := possible
    have r := qs2 ok ha legal eval goalMask cv nd (qlx goalMask chartOK cv (cutSound _ cv))
    have ⟨less, cm⟩ := qbs eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, _, tail⟩ :=
      qwf maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' fits tail
theorem qnr {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1r1 (q192 width) mask)
    (goalMask : q1r1 mask goal)
    (chartOK : ∀ c, chart = some c → q1pf mask goal c)
    (autos : qrb mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1r1 mask w) (stockNd : stock.Nodup)
    (known : q1rq bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qhk mask goal chart (q8d goal bounds) witnesses
      (q1rl count (q15m mask stock fuel remInit forest) moves links 0)
      stock fuel remInit = true)
    (nodeCheck : q113 0 count (qkq mask goal chart (q8d goal bounds)
      count (q15m mask stock fuel remInit forest) moves links sample tags) = true)
    {k : Nat} {S : Finset Nat} (hk : k ≤ fuel) (sub : ∀ w ∈ S, w ∈ stock)
    (ess : ∀ entry ∈ witnesses, qn3 entry ∈ S)
    (live : LiveWord mask goal k remInit S) : False := by
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token, tokenBound, eq⟩ := qu6 stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := q128 stock fuel remInit token
  have eq' : state.2.2.1.toFinset = S := eq
  have v : qsl mask goal state := ⟨(qao stock token).nodup stockNd, k, hk, by rwa [eq']⟩
  have cutOpen (s : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (h : qsl mask goal s) :
      q8d goal bounds s = false := by
    rw [q21]
    exact q1h known submasks h
  have openRoot := qlx goalMask chartOK v (cutOpen _ v)
  have allowed : qcx witnesses state.2.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact ess entry mem
  have checked := qk9 rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!qcx witnesses state.2.2.1 || q13d mask goal chart (q8d goal bounds) state ||
    q1rl count (q15m mask stock fuel remInit forest) moves links 0 token state) = true at checked
  simp only [allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := qoa maskBounds goalMask chartOK cutOpen autos nodeCheck
  have still : LiveWord mask goal k remInit state.2.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.2.1, q1r1 mask w := by
    intro w hw
    exact stockMasked _ ((qao stock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, _, plan⟩ := qwf maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k hk plan
theorem ql3 {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1r1 (q192 width) mask)
    (goalMask : q1r1 mask goal) (proper : qrd mask goal)
    (chartOK : ∀ c, chart = some c → q1pf mask goal c)
    (autos : qrb mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1r1 mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (qbv mask goal stock) = true)
    (known : q1rq bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qhk mask goal chart (q8d goal bounds) witnesses
      (q1rl count (q15m mask stock fuel 0 forest) moves links 0)
      stock fuel 0 = true)
    (nodeCheck : q113 0 count (qkq mask goal chart (q8d goal bounds)
      count (q15m mask stock fuel 0 forest) moves links sample tags) = true) :
    q1rn 0 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q7c stockMasked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  exact qnr maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
    (by omega) sub (fun e he => q2 (List.all_eq_true.mp essential e he) sub live) live
theorem qs6 {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1r1 (q192 width) mask)
    (goalMask : q1r1 mask goal) (proper : qrd mask goal)
    (chartOK : ∀ c, chart = some c → q1pf mask goal c)
    (autos : qrb mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1r1 mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (qq9 mask goal stock) = true)
    (mono : q1rn 0 mask stock goal (fuel + 1))
    (known : q1rq bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qhk mask goal chart (q8d goal bounds) witnesses
      (q1rl count (q15m mask stock fuel 1 forest) moves links 0)
      stock fuel 1 = true)
    (nodeCheck : q113 0 count (qkq mask goal chart (q8d goal bounds)
      count (q15m mask stock fuel 1 forest) moves links sample tags) = true) :
    q1rn 1 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q7c stockMasked build hit proper
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · have pf : ¬qsr mask goal := by
      unfold qsr; rw [goalMask]; exact fun h => h.elim proper.1 proper.2
    have sm : mask &&& mask = mask := by simp
    obtain ⟨n, hn, built⟩ := qj7 live mask sm pf
    have starts : ∀ w ∈ qdj mask S, qfo mask stock w := by
      intro w hw
      simp only [qdj, qm6, Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [stockMasked _ (sub _ hx)]
        exact Or.inr (Or.inr (sub _ hx))
    obtain ⟨ys, len, built', out⟩ := qa4 built starts
    rw [goalMask] at out
    have lo := mono ys built' out
    omega
  · exact qnr maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
      (by omega) sub (fun e he => q2g (List.all_eq_true.mp essential e he) sub live) live
def qci (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := q1s7 index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let code := q1s7 data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid + 1) hi
      else none) trials) offset (offset + size)
def qac (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices
theorem qb {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, q1r1 mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
theorem q1f {ws : List Nat}
    (h : (ws.dedup.length == ws.length) = true) : ws.Nodup :=
  List.nodup_iff_length_dedup_eq.mpr (beq_iff_eq.mp h)
theorem q8n {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => qq6 oldMask old (rename w)) = true) :
    ∀ w ∈ new, qfo oldMask old (rename w) := by
  intro w hw
  exact q8j.mp (List.all_eq_true.mp h w hw)
def qrt {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def q1io {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [qrt bank g]
theorem qsk {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem qut {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem q1cm {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem qrk {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (qrt bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [qrt, PEqualNP.CircuitLowerBounds.GateOp.eval, qut, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qsk bank i.val k
  · simp only [qrt, PEqualNP.CircuitLowerBounds.GateOp.eval, q1cm, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qsk bank i.val k
  · simp only [qrt, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, qsk]
theorem qn1 {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl q1io bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (q1io bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [q1io, List.map_append, List.map_cons, List.map_nil,
        qrk bank i g (hfan g List.mem_cons_self).1]
    rw [ih (q1io bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
theorem q6 {mask w : Nat} {bank : List Nat}
    (av : qfo mask bank w) : qis mask bank w :=
  ⟨w, w, av, av, Or.inl (by simp)⟩
theorem q8t {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op = .and ∨ g.op = .or) (hlen : g.inputs.length ≤ 2) :
    qis (q192 rows) (bank.map BitVec.toNat) (qrt bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  have zeroAv : qfo (q192 rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : qfo (q192 rows) (bank.map BitVec.toNat) (q192 rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact q6 (by simpa [qrt, q192] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact q6 (by simpa [qrt] using qbk bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, qbk bank a, qbk bank b,
            Or.inl (by simp [qrt, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact q6 (by simpa [qrt] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact q6 (by simpa [qrt] using qbk bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, qbk bank a, qbk bank b,
            Or.inr (by simp [qrt, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
theorem qc9 {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate) (hop : g.op = .not) :
    qom (q192 rows) (bank.map BitVec.toNat) (qrt bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  subst hop
  have zeroAv : qfo (q192 rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  cases ins with
  | nil => exact ⟨0, zeroAv, by simpa [qrt] using q1rh (0 : BitVec rows)⟩
  | cons a _ => exact ⟨_, qbk bank a, by simpa [qrt] using q1rh (bank.getD a 0)⟩
theorem qpf {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate) (nb : Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2)
    (hnot : (gs.filter fun g => @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.not)
      (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb) :
    ∃ vs, vs.length = gs.length ∧ qmf (q192 rows) (bank.map BitVec.toNat) nb vs ∧
      ∀ v ∈ gs.foldl q1io bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  letI : DecidableEq PEqualNP.CircuitLowerBounds.GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
  induction gs generalizing bank nb with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := qrt bank g
    have hg := hfan g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, g'.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g'.inputs.length ≤ 2 := fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')
    have hop := hg.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have eq : (q1io bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [q1io, v]
    have swapSup : ∀ u ∈ bank.map BitVec.toNat ++ [v.toNat],
        qfo (q192 rows) (v.toNat :: bank.map BitVec.toNat) u := by
      intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    rcases hop with hAnd | hOr | hNot
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hAnd] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (q1io bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qmf (q192 rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        qhh swapSup build
      have gm := q8t bank g (Or.inl hAnd) hg.2
      refine ⟨v.toNat :: xs, by simp [len], ?_, ?_⟩
      · cases nb with
        | zero => exact ⟨gm, b'⟩
        | succ nb => exact Or.inl ⟨gm, b'⟩
      · intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hOr] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (q1io bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qmf (q192 rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        qhh swapSup build
      have gm := q8t bank g (Or.inr hOr) hg.2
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
        obtain ⟨xs, len, build, sub⟩ := ih (q1io bank g) nb hrest hnot'
        rw [eq] at build
        have b' : qmf (q192 rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
          qhh swapSup build
        have gn := qc9 bank g hNot
        refine ⟨v.toNat :: xs, by simp [len], Or.inr ⟨gn, b'⟩, ?_⟩
        intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
theorem qnp {nb m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : q1rn nb m1 b1 g1 min) : q1rn nb m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h
theorem qmd {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl q1io raw).getD C.output 0 = goal := by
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
  have hbits := qn1 raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← qsk]
theorem qgn {n m nb : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : q1rn nb (q192 (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.NotBracket.notCount C ≤ nb ∧ C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hnot, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := qpf raw C.gates nb hfan hnot
  let eb := C.gates.foldl q1io raw
  have same : eb.getD C.output 0 = goal := qmd raw goal A hRaw hGoal C hfan hrep
  have av : qfo (q192 (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega
theorem qd {nb mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : q1rn nb mask stock goal min) : q1rn nb mask raw goal min := by
  have hs : ∀ w ∈ raw, qfo mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  exact qlj bound hs
def q1sf : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
def q1sb : Nat := 0x70c9b8e1
def q1r9 : Nat := 0x28a28
abbrev q1ry : Nat := q1sb &&& q1r9
abbrev qj4 : List Nat := qac q1r9 q1sf [0, 1, 9, 11, 2]
def qme := qam qj4 [788995, 2577, 267793, 1056259, 531985]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1jc : q1rn 0 q1r9 qj4 q1ry 4 := by
  apply q8 (witnesses := qme)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q1r2 : Nat := 0x2b02b
abbrev q1rk : Nat := q1sb &&& q1r2
abbrev qlz : List Nat := qac q1r2 q1sf [0, 6, 7, 9, 11, 2]
def qoc := qam qlz [262145, 1051137, 2577, 1317377, 530961, 794129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1n1 : q1rn 0 q1r2 qlz q1rk 5 := by
  apply q8 (witnesses := qoc)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q1r5 : Nat := 0x11440451
abbrev q1r4 : Nat := q1sb &&& q1r5
abbrev qls : List Nat := qac q1r5 q1sf [0, 1, 3, 6, 10, 4]
def qmi := qam qls [786436, 18, 265234, 535556, 1059858, 1325060]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1pn : q1rn 0 q1r5 qls q1r4 5 := by
  apply q8 (witnesses := qmi)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q1rf : Nat := 0x269a6
abbrev q1rp : Nat := q1sb &&& q1rf
abbrev qle : List Nat := qac q1rf q1sf [0, 1, 7, 8, 11, 2]
def q1rz : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1lk : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 5, 11, 13, 7, 7, 7, 7, 7, 7, 7, 7, 1, 2, 8, 14, 17, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def q1bn : (Nat × Nat) := (0x0, 0)
def qo0 := qam qle [1051137, 2577, 265729, 527880, 1317377]
def q1pw : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q1rb : (Nat → Nat × Nat) := fun _ => (0,0)
def q1r7 := qij q1rf 0 (qn8 qle 0x0 0x0 0) 4 q1rb
def q1fh := q15m q1rf qle 4 0 q1rb
def qse : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1lw := q1eq qse
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1lu : qrb q1rf q1rp 36 q1lw := q98 (by decide +kernel)
def q1mo := qkq q1rf q1rp q1lk (q8d q1rp q1rz) 0 q1fh q1lw q1pw q1bn q1r7
def q190 (token : Nat) : Bool :=
  let s := q128 qle 4 0 token
  !qcx qo0 s.2.2.1 || q13d q1rf q1rp q1lk (q8d q1rp q1rz) s ||
  q1rl 0 q1fh q1lw q1pw 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qih : q113 0 64 q190 = true := by decide +kernel
theorem q1hl : qhk q1rf q1rp q1lk (q8d q1rp q1rz) qo0 (q1rl 0 q1fh q1lw q1pw 0) qle 4 0 = true := qih
theorem q18k : q113 0 0 q1mo = true := rfl
theorem q1j0 : q1rq q1rz := show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1gp : q1rn 0 q1rf qle q1rp 5 := by
  apply ql3 _ _ _ _ q1lu _ _ _ q1j0 _ q1hl q18k
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1rj : Nat := 0x29a69
abbrev q1rs : Nat := q1sb &&& q1rj
abbrev qjv : List Nat := qac q1rj q1sf [0, 1, 6, 9, 11, 2]
def qna := qam qjv [524291, 1051139, 2577, 267793, 1318403, 794129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ky : q1rn 0 q1rj qjv q1rs 5 := by
  apply q8 (witnesses := qna)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q1s0 : Nat := 0x2aaaa
abbrev q1ra : Nat := q1sb &&& q1s0
abbrev qii : List Nat := qac q1s0 q1sf [0, 1, 7, 9, 11, 2]
def q1qy : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1pe : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 5, 11, 13, 15, 7, 7, 7, 7, 7, 7, 7, 1, 3, 9, 17, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def q1g5 : (Nat × Nat) := (0x220f0483c220d00834220b0482c12070181c0207088140205, 11)
def qne := qam qii [1051137, 2577, 265729, 527881, 1317377, 794129]
def q1hg : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0xec03100a4601 0xa3284028201c493429345c4093283028101c003f 7 3 12 3 1 3
def q1rc : (Nat → Nat × Nat) := fun i => qqm 3 15 0x3100c9a40283268807081f8 i
def q1ru := qij q1s0 11 (qn8 qii 0x3c0063c006703e003 0x2a15424702151808d 11) 6 q1rc
def q173 := q15m q1s0 qii 6 0 q1rc
def qqf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d65544d245014e2cc34a0481c63c40c2240 6 i.val)
def qdo (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d65544d245014e2cc34a0481c63c40c2240 6 i.val)
def qow : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffff55dd, 0), (0x800, 2), (0x2, 8), (0x20, 10)], [(0x2000, 2), (0x200, 8), (0x8000, 10)])], qqf, qdo)]
def q1h0 := q1eq qow
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1gx : qrb q1s0 q1ra 36 q1h0 := q98 (by decide +kernel)
def q1k0 := qkq q1s0 q1ra q1pe (q8d q1ra q1qy) 6 q173 q1h0 q1hg q1g5 q1ru
def q12y (token : Nat) : Bool :=
  let s := q128 qii 6 0 token
  !qcx qne s.2.2.1 || q13d q1s0 q1ra q1pe (q8d q1ra q1qy) s ||
  q1rl 6 q173 q1h0 q1hg 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qks : q113 0 64 q12y = true := by decide +kernel
theorem q1qs : qhk q1s0 q1ra q1pe (q8d q1ra q1qy) qne (q1rl 6 q173 q1h0 q1hg 0) qii 6 0 = true := qks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q134 : q113 0 6 q1k0 = true := by decide +kernel
theorem q157 : q113 0 6 q1k0 = true := q134
theorem q1ko : q1rq q1qy := show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1mm : q1rn 0 q1s0 qii q1ra 7 := by
  apply ql3 _ _ _ _ q1gx _ _ _ q1ko _ q1qs q157
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1rw : Nat := 0x8e3023
abbrev q1rr : Nat := q1sb &&& q1rw
abbrev qk0 : List Nat := qac q1rw q1sf [0, 2, 6, 7, 11, 3]
def q1rv : (Nat × Nat × List Nat × Nat × Nat) := (0, q1rw, qk0, 7, q1rr)
def q1rd : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1q5 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 13, 5, 19, 23, 0, 0, 0, 0, 0, 0, 1, 17, 18, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def q15g : (Nat × Nat) := (0x905c22170904c021308834020d09030220c088140205090000200, 12)
def qnx := qam qk0 [524289, 18, 1051137, 268306, 793105, 1320449]
def q1ks : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0xcc8e1 0x60a199a1028dc812cd0414003f 5 2 11 2 2 2
def q1ri : (Nat → Nat × Nat) := fun i => qqm 3 9 0xa1d0a83f8 i
def q1r0 := qij q1rw 12 (qn8 qk0 0xf00c0c3c00330f000f 0xa22498145a22498145 12) 6 q1ri
def q17m := q15m q1rw qk0 6 0 q1ri
def qph (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6583165543514903ce4d72ca2481c60040c2045 6 i.val)
def qdn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6583165543514903ce4d72ca2481c60040c2045 6 i.val)
def qs8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6584d65545d20503ce1402ca2481c63440c244c 6 i.val)
def qcm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6584d65545d20503ce1402ca2481c63440c244c 6 i.val)
def qqk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6583565543110503ce0052ca2481c64c40c2497 6 i.val)
def qb3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6580165541414903ce5d32ca2481c63040c244d 6 i.val)
def qp9 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfff71cfde, 0), (0x20000, 1), (0x1, 5), (0x2000, 6), (0x1000, 11)], [(0x40000, 1), (0x20, 5), (0x80000, 6), (0x800000, 11)])], qph, qdn), ([([(0xfff75cfdc, 0), (0x80000, 4), (0x20, 8), (0x1, 12), (0x2, 16)], [(0x800000, 4), (0x2000, 8), (0x1000, 12), (0x20000, 16)])], qs8, qcm), ([([(0xfff71cfdc, 0), (0x20000, 1), (0x1020, 7), (0x2000, 10), (0x1, 13), (0x2, 16)], [(0x80000, 14), (0x40000, 17), (0x800000, 23)])], qqk, qb3)]
def q1qd := q1eq qp9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1pa : qrb q1rw q1rr 36 q1qd := q98 (by decide +kernel)
def q1nl := qkq q1rw q1rr q1q5 (q8d q1rr q1rd) 4 q17m q1qd q1ks q15g q1r0
def q19t (token : Nat) : Bool :=
  let s := q128 qk0 6 0 token
  !qcx qnx s.2.2.1 || q13d q1rw q1rr q1q5 (q8d q1rr q1rd) s ||
  q1rl 4 q17m q1qd q1ks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qlg : q113 0 64 q19t = true := by decide +kernel
theorem q1mp : qhk q1rw q1rr q1q5 (q8d q1rr q1rd) qnx (q1rl 4 q17m q1qd q1ks 0) qk0 6 0 = true := qlg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15o : q113 0 4 q1nl = true := by decide +kernel
theorem q160 : q113 0 4 q1nl = true := q15o
theorem q1h3 : q1rq q1rd := show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1n5 : q1rn 0 q1rw qk0 q1rr 7 := by
  apply ql3 _ _ _ _ q1pa _ _ _ q1h3 _ q1mp q160
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1s3 : Nat := 0xc71c40
abbrev q1s6 : Nat := q1sb &&& q1s3
abbrev qkt : List Nat := qac q1s3 q1sf [1, 2, 6, 10, 11, 3]
def q1r6 : (Nat × Nat × List Nat × Nat × Nat) := (0, q1s3, qkt, 7, q1s6)
def q1qz (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d551359244f38d40c2481c51032c2040286 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1i4 : q1rn 0 q1s3 qkt q1s6 7 := by
  apply q5 q1qz q1n5
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1rm : Nat := 0x130004d3
abbrev q1rg : Nat := q1sb &&& q1rm
abbrev qjr : List Nat := qac q1rm q1sf [0, 1, 6, 7, 10, 4]
def q1s8 : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1m8 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 7, 28, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 24, 25, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def q12w : (Nat × Nat) := (0x0, 0)
def qoq := qam qjr [524289, 24, 265240, 790026, 1325060, 1062936]
def q1k8 : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q1r8 : (Nat → Nat × Nat) := fun _ => (0,0)
def q1rt := qij q1rm 0 (qn8 qjr 0x0 0x0 0) 5 q1r8
def q16c := q15m q1rm qjr 5 0 q1r8
def qp4 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1pj := q1eq qp4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1mf : qrb q1rm q1rg 36 q1pj := q98 (by decide +kernel)
def q1m0 := qkq q1rm q1rg q1m8 (q8d q1rg q1s8) 0 q16c q1pj q1k8 q12w q1rt
def q1bm (token : Nat) : Bool :=
  let s := q128 qjr 5 0 token
  !qcx qoq s.2.2.1 || q13d q1rm q1rg q1m8 (q8d q1rg q1s8) s ||
  q1rl 0 q16c q1pj q1k8 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qkk : q113 0 64 q1bm = true := by decide +kernel
theorem q1o4 : qhk q1rm q1rg q1m8 (q8d q1rg q1s8) qoq (q1rl 0 q16c q1pj q1k8 0) qjr 5 0 = true := qkk
theorem q1by : q113 0 0 q1m0 = true := rfl
theorem q1m2 : q1rq q1s8 := show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1j7 : q1rn 0 q1rm qjr q1rg 6 := by
  apply ql3 _ _ _ _ q1mf _ _ _ q1m2 _ q1o4 q1by
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1rx : Nat := 0x134c04c0
abbrev q1ro : Nat := q1sb &&& q1rx
abbrev qiu : List Nat := qac q1rx q1sf [1, 3, 6, 7, 10, 4]
def q1s5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75b6975544503ce34c28b7095881c56444c3182601480 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1lc : q1rn 0 q1rx qiu q1ro 7 := by
  apply q5 q1s5 q1mm
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1hq : Nat := 0x23023023
abbrev q1jf : Nat := q1sb &&& q1hq
abbrev qgh : List Nat := qac q1hq q1sf [0, 2, 6, 7, 11, 4]
def q1mg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de71b6975955134903ce44b34a309148047006744643602 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q164 : q1rn 0 q1hq qgh q1jf 7 := by
  apply q5 q1mg q1mm
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1px : Nat := 0xc71000031
abbrev q1oq : Nat := q1sb &&& q1px
abbrev qfd : List Nat := qac q1px q1sf [0, 4, 6, 10, 11, 5]
def q1gm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8607db6995d65544d24503ce34c60b70a7490081071467838828c1 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19o : q1rn 0 q1px qfd q1oq 7 := by
  apply q5 q1gm q1mm
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1ph : Nat := 0x11451451
abbrev q1hu : Nat := q1sb &&& q1ph
abbrev qg8 : List Nat := qac q1ph q1sf [0, 1, 2, 3, 6, 10, 4]
def qix := qam qg8 [1048580, 18, 265234, 530450, 797700, 1322002, 1587204]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ai : q1rn 0 q1ph qg8 q1hu 6 := by
  apply q8 (witnesses := qix)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q1ki : Nat := 0x2baeb
abbrev q1oh : Nat := q1sb &&& q1ki
abbrev qh8 : List Nat := qac q1ki q1sf [0, 1, 6, 7, 9, 11, 2]
def qm4 := qam qh8 [524289, 1313281, 2577, 265729, 790025, 1579521, 1056273]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1dy : q1rn 0 q1ki qh8 q1oh 8 := by
  apply q1m (witnesses := qm4) (cut := q1s0)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qii) (by decide +kernel)
  · exact q1mm
  · decide +kernel
def q1oe : Nat := 0x2ebae
abbrev q1og : Nat := q1sb &&& q1oe
abbrev qe6 : List Nat := qac q1oe q1sf [0, 1, 7, 8, 9, 11, 2]
def qlq := qam qe6 [1313281, 2577, 265729, 527880, 1579521, 1056270]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1fu : q1rn 0 q1oe qe6 q1og 7 := by
  apply q1m (witnesses := qlq) (cut := q1s0)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qii) (by decide +kernel)
  · exact q1mm
  · decide +kernel
def q1lx : Nat := 0x33cf3
abbrev q1j5 : Nat := q1sb &&& q1lx
abbrev qen : List Nat := qac q1lx q1sf [0, 1, 6, 7, 10, 11, 2]
def q1of : (Nat × Nat × List Nat × Nat × Nat) := (0, q1lx, qen, 8, q1j5)
def q1p1 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d65544d244f40e34c2c92881c6143102040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1d5 : q1rn 0 q1lx qen q1j5 8 := by
  apply q5 q1p1 q1dy
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1my : Nat := 0x4d34d3
abbrev q1lj : Nat := q1sb &&& q1my
abbrev qgw : List Nat := qac q1my q1sf [0, 1, 2, 6, 7, 10, 3]
def q1nq : (Nat × Nat × List Nat × Nat × Nat) := (0, q1my, qgw, 8, q1lj)
def q1hp (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d55113ce48b00918c4c80451cd583102290 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15e : q1rn 0 q1my qgw q1lj 8 := by
  apply q5 q1hp q1dy
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1n6 : Nat := 0x8e38e3
abbrev q1jx : Nat := q1sb &&& q1n6
abbrev qib : List Nat := qac q1n6 q1sf [0, 1, 2, 6, 7, 11, 3]
def q1jp : (Nat × Nat × List Nat × Nat × Nat) := (0, q1n6, qib, 8, q1jx)
def qld := qam qib [786433, 18, 1313281, 265234, 530450, 1055249, 1582593]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1bk : q1rn 0 q1n6 qib q1jx 8 := by
  apply q1m (witnesses := qld) (cut := q1rw)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qk0) (by decide +kernel)
  · exact q1n5
  · decide +kernel
def q1m6 : Nat := 0x9e7027
abbrev q1i5 : Nat := q1sb &&& q1m6
abbrev qej : List Nat := qac q1m6 q1sf [0, 2, 6, 7, 8, 11, 3]
def qma := qam qej [524289, 18, 1313281, 268306, 793102, 1582593]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12r : q1rn 0 q1m6 qej q1i5 7 := by
  apply q1m (witnesses := qma) (cut := q1rw)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qk0) (by decide +kernel)
  · exact q1n5
  · decide +kernel
def q1qr : Nat := 0xaeb02b
abbrev q1ha : Nat := q1sb &&& q1qr
abbrev qff : List Nat := qac q1qr q1sf [0, 2, 6, 7, 9, 11, 3]
def qjq := qam qff [524289, 18, 1313281, 268306, 793105, 1056273, 1582593]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q170 : q1rn 0 q1qr qff q1ha 8 := by
  apply q1m (witnesses := qjq) (cut := q1rw)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qk0) (by decide +kernel)
  · exact q1n5
  · decide +kernel
def q1gw : Nat := 0xc71c71
abbrev q1od : Nat := q1sb &&& q1gw
abbrev qi2 : List Nat := qac q1gw q1sf [0, 1, 2, 6, 10, 11, 3]
def qjw := qam qi2 [786436, 18, 1313284, 265234, 530450, 1056785, 1584132]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17b : q1rn 0 q1gw qi2 q1od 8 := by
  apply q1m (witnesses := qjw) (cut := q1s3)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qkt) (by decide +kernel)
  · exact q1i4
  · decide +kernel
def q1l1 : Nat := 0xcb2cb2
abbrev q1i7 : Nat := q1sb &&& q1l1
abbrev qfp : List Nat := qac q1l1 q1sf [0, 1, 2, 7, 10, 11, 3]
def q1ke : (Nat × Nat × List Nat × Nat × Nat) := (0, q1l1, qfp, 8, q1i7)
def q1na (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da65855448f38c4491482d73460431d3402100296 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ec : q1rn 0 q1l1 qfp q1i7 8 := by
  apply q5 q1na q1dy
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1qt : Nat := 0xcc0cf3
abbrev q1k6 : Nat := q1sb &&& q1qt
abbrev qgm : List Nat := qac q1qt q1sf [0, 1, 6, 7, 10, 11, 3]
def q1ms : (Nat × Nat × List Nat × Nat × Nat) := (0, q1qt, qgm, 8, q1k6)
def q1i2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585544503ce48d58c4d71892881cb003102045 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ao : q1rn 0 q1qt qgm q1k6 8 := by
  apply q5 q1i2 q1dy
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1nn : Nat := 0xcf3033
abbrev q1j6 : Nat := q1sb &&& q1nn
abbrev qh1 : List Nat := qac q1nn q1sf [0, 2, 6, 7, 10, 11, 3]
def q1i6 : (Nat × Nat × List Nat × Nat × Nat) := (0, q1nn, qh1, 8, q1j6)
def q1h6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585c55543d148038b28c5842481d04c118308d 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q179 : q1rn 0 q1nn qh1 q1j6 8 := by
  apply q5 q1h6 q17b
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1gt : Nat := 0x130134d3
abbrev q1ip : Nat := q1sb &&& q1gt
abbrev qgl : List Nat := qac q1gt q1sf [0, 1, 2, 6, 7, 10, 4]
def qkg := qam qgl [786433, 24, 265240, 1052170, 530456, 1587204, 1325080]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14k : q1rn 0 q1gt qgl q1ip 7 := by
  apply q1m (witnesses := qkg) (cut := q1rm)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qjr) (by decide +kernel)
  · exact q1j7
  · decide +kernel
def q1i9 : Nat := 0x134c04d3
abbrev q1o5 : Nat := q1sb &&& q1i9
abbrev qed : List Nat := qac q1i9 q1sf [0, 1, 3, 6, 7, 10, 4]
def qjk := qam qed [786433, 18, 265234, 1052170, 534017, 1322002, 1587204]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1c3 : q1rn 0 q1i9 qed q1o5 8 := by
  apply q1m (witnesses := qjk) (cut := q1rx)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qiu) (by decide +kernel)
  · exact q1lc
  · decide +kernel
def q1lz : Nat := 0x8e3023023
abbrev q1n9 : Nat := q1sb &&& q1lz
abbrev qgv : List Nat := qac q1lz q1sf [0, 2, 4, 6, 7, 11, 5]
def qig := qam qgv [786433, 24, 1313281, 268312, 1055249, 539153, 1588248]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16s : q1rn 0 q1lz qgv q1n9 8 := by
  apply q1m (witnesses := qig) (cut := q1hq)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qgh) (by decide +kernel)
  · exact q164
  · decide +kernel
def q1p7 : Nat := 0xc71c40031
abbrev q1in : Nat := q1sb &&& q1p7
abbrev qf7 : List Nat := qac q1p7 q1sf [0, 3, 4, 6, 10, 11, 5]
def qj8 := qam qf7 [786436, 18, 1313284, 273412, 1059858, 538628, 1588242]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q188 : q1rn 0 q1p7 qf7 q1in 8 := by
  apply q1m (witnesses := qj8) (cut := q1px)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qfd) (by decide +kernel)
  · exact q19o
  · decide +kernel
def q1no : Nat := 0x2fbef
abbrev q1nb : Nat := q1sb &&& q1no
abbrev qi3 : List Nat := qac q1no q1sf [0, 1, 6, 7, 8, 9, 11, 2]
def qjz := qam qi3 [524289, 1575425, 2577, 265729, 790024, 1841665, 1318414]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ei : q1rn 0 q1no qi3 q1nb 8 := by
  apply q1m (witnesses := qjz) (cut := q1s0)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qii) (by decide +kernel)
  · exact q1mm
  · decide +kernel
def q1i0 : Nat := 0xbef02f
abbrev q1hy : Nat := q1sb &&& q1i0
abbrev qh7 : List Nat := qac q1i0 q1sf [0, 2, 6, 7, 8, 9, 11, 3]
def qm0 := qam qh7 [524289, 18, 1575425, 268306, 793102, 1318414, 1844737]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1df : q1rn 0 q1i0 qh7 q1hy 8 := by
  apply q1m (witnesses := qm0) (cut := q1rw)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qk0) (by decide +kernel)
  · exact q1n5
  · decide +kernel
def q1m4 : Nat := 0x134d34d3
abbrev q1hc : Nat := q1sb &&& q1m4
abbrev qg9 : List Nat := qac q1m4 q1sf [0, 1, 2, 3, 6, 7, 10, 4]
def qjt := qam qg9 [1048577, 18, 265234, 1314314, 530450, 796161, 1584146, 1849348]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1e5 : q1rn 0 q1m4 qg9 q1hc 9 := by
  apply q1m (witnesses := qjt) (cut := q1rx)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qiu) (by decide +kernel)
  · exact q1lc
  · decide +kernel
def q1l0 : Nat := 0x5d75d7
abbrev q1jd : Nat := q1sb &&& q1l0
abbrev qg6 : List Nat := qac q1l0 q1sf [0, 1, 2, 6, 7, 8, 10, 3]
def qik := qam qg6 [786433, 18, 265234, 1052168, 530450, 1581070, 1844737]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18u : q1rn 0 q1l0 qg6 q1jd 8 := by
  apply q1m (witnesses := qik) (cut := q1my)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qgw) (by decide +kernel)
  · exact q15e
  · decide +kernel
def q1nw : Nat := 0x9e79e7
abbrev q1ox : Nat := q1sb &&& q1nw
abbrev qep : List Nat := qac q1nw q1sf [0, 1, 2, 6, 7, 8, 11, 3]
def q1lr : List (Nat × Nat × List Nat × Nat × Nat) := [q1rv]
def q1cx : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 7, 13, 5, 11, 19, 23, 0, 0, 0, 1, 2, 8, 14, 17, 18, 20, 1, 1, 1, 1, 1], rfl⟩
def qwp : (Nat × Nat) := (0x905c22170904c021308834020d09030220c0882c100b0401c0207090181006088140205090000200, 18)
def qli := qam qep [786433, 18, 1575425, 265234, 1052168, 530450, 1844737]
def q182 : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x5caa54198800000081a983201 0x3764c9cd03694c99901434055900533610cd4333459909764149900733618cd42334e253b994dc65329642a19061640240d88035040d000df 9 4 12 4 2 4
def q1nj : (Nat → Nat × Nat) := fun i => qqm 4 14 0xd84351cd8b352cd8f353cd0f3420d04df0 i
def q1jj := qij q1nw 18 (qn8 qep 0xf0003030c00000f0c0030cc3c0000fc0000f 0xa20892608006405045a20892608006405045 18) 8 q1nj
def q11k := q15m q1nw qep 8 0 q1nj
def qmy (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da65831654e3514903d44d718a2481cb0040c2045 6 i.val)
def q92 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da65831654e3514903d44d718a2481cb0040c2045 6 i.val)
def qnf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6584d65545d20503c21401ca2482c63440ce44c 6 i.val)
def q99 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6584d65545d20503c21401ca2482c63440ce44c 6 i.val)
def qmv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da65835654e3110503c20051ca24818b4c40d4497 6 i.val)
def q9h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6580165421414903d45d318a2482c73040ce44d 6 i.val)
def qoi : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfff61879e, 0), (0x20000, 1), (0x41, 5), (0x6000, 6), (0x1000, 11)], [(0x40000, 1), (0x820, 5), (0x180000, 6), (0x800000, 11)])], qmy, q92), ([([(0xfff758758, 0), (0x80080, 4), (0x20, 8), (0x5, 12), (0x2, 16)], [(0x800800, 4), (0x2000, 8), (0x5000, 12), (0x20000, 16)])], qnf, q99), ([([(0xfff618718, 0), (0x20040, 1), (0x80, 4), (0x4000, 6), (0x1020, 7), (0x2000, 10), (0x4, 12), (0x1, 13), (0x2, 16)], [(0x800, 5), (0x80000, 14), (0x40000, 17), (0x100000, 18), (0x800000, 23)])], qmv, q9h)]
def q169 := q1eq qoi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ay : qrb q1nw q1ox 36 q169 := q98 (by decide +kernel)
def q1d6 := qkq q1nw q1ox q1cx (q8d q1ox q1lr) 10 q11k q169 q182 qwp q1jj
def qxo (token : Nat) : Bool :=
  let s := q128 qep 8 0 token
  !qcx qli s.2.2.1 || q13d q1nw q1ox q1cx (q8d q1ox q1lr) s ||
  q1rl 10 q11k q169 q182 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgp : q113 0 64 qxo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qc0 : q113 64 64 qxo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9x : q113 128 64 qxo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8e : q113 192 64 qxo = true := by decide +kernel
theorem q8y : q113 0 256 qxo = true := (@qa6 0 128 128 qxo (@qa6 0 64 64 qxo qgp qc0) (@qa6 128 64 64 qxo q9x q8e))
theorem q1cr : qhk q1nw q1ox q1cx (q8d q1ox q1lr) qli (q1rl 10 q11k q169 q182 0) qep 8 0 = true := q8y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwg : q113 0 10 q1d6 = true := by decide +kernel
theorem qzb : q113 0 10 q1d6 = true := qwg
theorem q15u : q1rq q1lr := qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q1n5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17h : q1rn 0 q1nw qep q1ox 9 := by
  apply ql3 _ _ _ _ q1ay _ _ _ q15u _ q1cr qzb
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1lr, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1ns : Nat := 0xcf3cf3
abbrev q1q8 : Nat := q1sb &&& q1ns
abbrev qgq : List Nat := qac q1ns q1sf [0, 1, 2, 6, 7, 10, 11, 3]
def q1nu : List (Nat × Nat × List Nat × Nat × Nat) := [q1of, q1nq, q1jp, q1ke, q1ms, q1i6, q1r6]
def q1cc : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 7, 13, 16, 5, 11, 19, 22, 23, 0, 1, 4, 10, 17, 18, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def qzo : (Nat × Nat) := (0x24170885c24160505824130084c221005040220d00834240c08830220b0502c14070201c0207090181406088140205090000200, 23)
def qkz := qam qgq [786433, 18, 1575425, 265234, 1052170, 530450, 1318929, 1844737]
def q143 : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x836400594a0041320d01 0x23328180a0301c219332334140d0202818d01564c14d0033404993023405e560764c84d004040040d000ff 8 3 12 4 2 3
def q1ov : (Nat → Nat × Nat) := fun i => qqm 4 15 0x64c8c982d019a0284016806d0081a08ff0 i
def q1ma := qij q1ns 23 (qn8 qgq 0xfc0001801830cc0000661c000306607e000003f800000f 0xa82044853020441c8022045a82044853020441880220c5 23) 9 q1ov
def q106 := q15m q1ns qgq 9 0 q1ov
def qn5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6583105543514963ce4d718a2481cb0040c2045 6 i.val)
def qab (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6583105543514963ce4d718a2481cb0040c2045 6 i.val)
def qn2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585c55542d14803ce18c4c12481cd5840c2290 6 i.val)
def q8v (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585c55542d14803ce18c4c12481cd5840c2290 6 i.val)
def qnj (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6583005541924453ce2d73412481d34040c2296 6 i.val)
def q8s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6583005541924453ce2d73412481d34040c2296 6 i.val)
def qo6 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfff30c79e, 0), (0x20000, 1), (0x41, 5), (0x12000, 6), (0x1000, 11)], [(0x40000, 1), (0x820, 5), (0x480000, 6), (0x800000, 11)])], qn5, qab), ([([(0xfffb0d39c, 0), (0x20000, 1), (0x40, 7), (0x800, 8), (0x2, 9), (0x1, 16), (0x20, 17)], [(0x40000, 1), (0x2000, 7), (0x80000, 8), (0x400, 9), (0x10000, 16), (0x400000, 17)])], qn2, q8v), ([([(0xfff36c39c, 0), (0x800, 2), (0x2, 9), (0x1020, 11), (0x40, 13), (0x1, 22)], [(0x2000, 2), (0x400, 9), (0x810000, 11), (0x80000, 13), (0x400000, 22)])], qnj, q8s)]
def q1ee := q1eq qo6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17r : qrb q1ns q1q8 36 q1ee := q98 (by decide +kernel)
def q13c := qkq q1ns q1q8 q1cc (q8d q1q8 q1nu) 9 q106 q1ee q143 qzo q1ma
def qu5 (token : Nat) : Bool :=
  let s := q128 qgq 9 0 token
  !qcx qkz s.2.2.1 || q13d q1ns q1q8 q1cc (q8d q1q8 q1nu) s ||
  q1rl 9 q106 q1ee q143 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qdv : q113 0 64 qu5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qdq : q113 64 64 qu5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa1 : q113 128 64 qu5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9k : q113 192 64 qu5 = true := by decide +kernel
theorem q9q : q113 0 256 qu5 = true := (@qa6 0 128 128 qu5 (@qa6 0 64 64 qu5 qdv qdq) (@qa6 128 64 64 qu5 qa1 q9k))
theorem q1e8 : qhk q1ns q1q8 q1cc (q8d q1q8 q1nu) qkz (q1rl 9 q106 q1ee q143 0) qgq 9 0 = true := q9q
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwi : q113 0 9 q13c = true := by decide +kernel
theorem qy6 : q113 0 9 q13c = true := qwi
theorem q17x : q1rq q1nu := qlv (qlv (qlv (qlv (qlv (qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q1i4) q179) q1ao) q1ec) q1bk) q15e) q1d5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1dk : q1rn 0 q1ns qgq q1q8 10 := by
  apply ql3 _ _ _ _ q17r _ _ _ q17x _ q1e8 qy6
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1nu, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1nc : Nat := 0xebaeba
abbrev q1ng : Nat := q1sb &&& q1nc
abbrev qfh : List Nat := qac q1nc q1sf [0, 1, 2, 7, 9, 10, 11, 3]
def qk3 := qam qfh [1575425, 2577, 265729, 790025, 530945, 1056273, 1318929, 1844737]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17i : q1rn 0 q1nc qfh q1ng 9 := by
  apply q1m (witnesses := qk3) (cut := q1s0)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qii) (by decide +kernel)
  · exact q1mm
  · decide +kernel
def q1kc : Nat := 0x279e7027
abbrev q1qv : Nat := q1sb &&& q1kc
abbrev qeq : List Nat := qac q1kc q1sf [0, 2, 3, 6, 7, 8, 11, 4]
def ql6 := qam qeq [786433, 18, 1575425, 268306, 1055246, 534017, 1849873]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q152 : q1rn 0 q1kc qeq q1qv 8 := by
  apply q1m (witnesses := ql6) (cut := q1rw)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qk0) (by decide +kernel)
  · exact q1n5
  · decide +kernel
def q1kg : Nat := 0x2baeb02b
abbrev q1hn : Nat := q1sb &&& q1kg
abbrev qi1 : List Nat := qac q1kg q1sf [0, 2, 3, 6, 7, 9, 11, 4]
def qlc := qam qi1 [786433, 18, 1575425, 268306, 1055249, 1318417, 534017, 1849873]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q131 : q1rn 0 q1kg qi1 q1hn 9 := by
  apply q1m (witnesses := qlc) (cut := q1rw)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qk0) (by decide +kernel)
  · exact q1n5
  · decide +kernel
def q1ji : Nat := 0x33cc0cf3
abbrev q1kj : Nat := q1sb &&& q1ji
abbrev qex : List Nat := qac q1ji q1sf [0, 1, 3, 6, 7, 10, 11, 4]
def qlo := qam qex [786433, 18, 1575425, 265234, 1052170, 534017, 1322002, 1849348]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1b2 : q1rn 0 q1ji qex q1kj 9 := by
  apply q1m (witnesses := qlo) (cut := q1rx)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qiu) (by decide +kernel)
  · exact q1lc
  · decide +kernel
def q1hr : Nat := 0x33cf3cc0
abbrev q1jz : Nat := q1sb &&& q1hr
abbrev qea : List Nat := qac q1hr q1sf [1, 2, 3, 6, 7, 10, 11, 4]
def q1qm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de6da5543ce40c2483512861441cb5920c24d771804065d 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19m : q1rn 0 q1hr qea q1jz 10 := by
  apply q5 q1qm q1dk
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1kv : Nat := 0xcf3cc0cc0
abbrev q1oo : Nat := q1sb &&& q1kv
abbrev qe1 : List Nat := qac q1kv q1sf [1, 3, 4, 6, 7, 10, 11, 5]
def qjj := qam qe1 [789514, 3090, 1052170, 1578506, 271897, 1322002, 538634, 1850386]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1cv : q1rn 0 q1kv qe1 q1oo 9 := by
  apply q1m (witnesses := qjj) (cut := q1rx)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qiu) (by decide +kernel)
  · exact q1lc
  · decide +kernel
def q1nv : Nat := 0xd75d40035
abbrev q1k1 : Nat := q1sb &&& q1nv
abbrev qh4 : List Nat := qac q1nv q1sf [0, 3, 4, 6, 8, 10, 11, 5]
def qk8 := qam qh4 [786434, 18, 1575426, 273412, 1322002, 538628, 1850386]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14m : q1rn 0 q1nv qh4 q1k1 8 := by
  apply q1m (witnesses := qk8) (cut := q1px)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qfd) (by decide +kernel)
  · exact q19o
  · decide +kernel
def q1jw : Nat := 0x279e79e7
abbrev q1gy : Nat := q1sb &&& q1jw
abbrev qhb : List Nat := qac q1jw q1sf [0, 1, 2, 3, 6, 7, 8, 11, 4]
def qim := qam qhb [1048577, 18, 1837569, 265234, 1314312, 530450, 796161, 2112017]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19z : q1rn 0 q1jw qhb q1gy 10 := by
  apply q1m (witnesses := qim) (cut := q1nw)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qep) (by decide +kernel)
  · exact q17h
  · decide +kernel
def q1lg : Nat := 0x2baebaeb
abbrev q1qh : Nat := q1sb &&& q1lg
abbrev qdw : List Nat := qac q1lg q1sf [0, 1, 2, 3, 6, 7, 9, 11, 4]
def qjy := qam qdw [1048577, 18, 1837569, 265234, 1314313, 530450, 1580561, 796161, 2112017]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1f9 : q1rn 0 q1lg qdw q1qh 10 := by
  apply q1m (witnesses := qjy) (cut := q1s0)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qii) (by decide +kernel)
  · exact q1mm
  · decide +kernel
def q1k9 : Nat := 0x33cf3cf3
abbrev q1jq : Nat := q1sb &&& q1k9
abbrev qhq : List Nat := qac q1k9 q1sf [0, 1, 2, 3, 6, 7, 10, 11, 4]
def ql2 := qam qhq [1048577, 18, 1837569, 265234, 1314314, 530450, 1581073, 796161, 2111492]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1fo : q1rn 0 q1k9 qhq q1jq 11 := by
  apply q1m (witnesses := ql2) (cut := q1ns)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qgq) (by decide +kernel)
  · exact q1dk
  · decide +kernel
def q1q9 : Nat := 0x37037df7
abbrev q1iy : Nat := q1sb &&& q1q9
abbrev qfc : List Nat := qac q1q9 q1sf [0, 1, 2, 6, 7, 8, 10, 11, 4]
def qk2 := qam qfc [786433, 24, 1837569, 265240, 1052168, 530456, 1581070, 2111492]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q138 : q1rn 0 q1q9 qfc q1iy 9 := by
  apply q1m (witnesses := qk2) (cut := q1hq)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qgh) (by decide +kernel)
  · exact q164
  · decide +kernel
def q1kx : Nat := 0x3b03befb
abbrev q1qf : Nat := q1sb &&& q1kx
abbrev qhx : List Nat := qac q1kx q1sf [0, 1, 2, 6, 7, 9, 10, 11, 4]
def qm3 := qam qhx [786433, 24, 1837569, 265240, 1052169, 530456, 1318417, 1581073, 2111492]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1a6 : q1rn 0 q1kx qhx q1qf 10 := by
  apply q1m (witnesses := qm3) (cut := q1s0)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qii) (by decide +kernel)
  · exact q1mm
  · decide +kernel
def q1kn : Nat := 0xcf3cf3cc0
abbrev q1m3 : Nat := q1sb &&& q1kn
abbrev qh3 : List Nat := qac q1kn q1sf [1, 2, 3, 4, 6, 7, 10, 11, 5]
def qjo := qam qh3 [1051658, 3090, 1314314, 1840650, 268306, 1581073, 534041, 800778, 2112530]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14t : q1rn 0 q1kn qh3 q1m3 11 := by
  apply q1m (witnesses := qjo) (cut := q1hr)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qea) (by decide +kernel)
  · exact q19m
  · decide +kernel
def q1ol : Nat := 0x37df7df7
abbrev q1ka : Nat := q1sb &&& q1ol
abbrev qhy : List Nat := qac q1ol q1sf [0, 1, 2, 3, 6, 7, 8, 10, 11, 4]
def qku := qam qhy [1048577, 18, 2099713, 265234, 1314312, 530450, 1843214, 796161, 2373636]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14s : q1rn 0 q1ol qhy q1ka 11 := by
  apply q1m (witnesses := qku) (cut := q1nw)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qep) (by decide +kernel)
  · exact q17h
  · decide +kernel
def q1iu : Nat := 0x3befbefb
abbrev q1lf : Nat := q1sb &&& q1iu
abbrev qev : List Nat := qac q1iu q1sf [0, 1, 2, 3, 6, 7, 9, 10, 11, 4]
def qju := qam qev [1048577, 18, 2099713, 265234, 1314313, 530450, 1580561, 1843217, 796161, 2373636]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1cj : q1rn 0 q1iu qev q1lf 12 := by
  apply q1m (witnesses := qju) (cut := q1ns)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qgq) (by decide +kernel)
  · exact q1dk
  · decide +kernel
def q1oj : Nat := 0xdf7df7dc0
abbrev q1o9 : Nat := q1sb &&& q1oj
abbrev qg5 : List Nat := qac q1oj q1sf [1, 2, 3, 4, 6, 7, 8, 10, 11, 5]
def qje := qam qg5 [1051656, 3090, 1314312, 2102792, 268306, 1843214, 534041, 800778, 2374674]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15i : q1rn 0 q1oj qg5 q1o9 11 := by
  apply q1m (witnesses := qje) (cut := q1hr)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qea) (by decide +kernel)
  · exact q19m
  · decide +kernel
def q1k3 : Nat := 0xefbefbec0
abbrev q1pg : Nat := q1sb &&& q1k3
abbrev qe4 : List Nat := qac q1k3 q1sf [1, 2, 3, 4, 6, 7, 9, 10, 11, 5]
def qlh := qam qe4 [1051657, 3090, 1314313, 2102793, 268306, 1580561, 1843217, 534041, 800778, 2374674]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q181 : q1rn 0 q1k3 qe4 q1pg 12 := by
  apply q1m (witnesses := qlh) (cut := q1hr)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qea) (by decide +kernel)
  · exact q19m
  · decide +kernel
def q1he : Nat := 0x3fffffff
abbrev q1mb : Nat := q1sb &&& q1he
abbrev qfl : List Nat := qac q1he q1sf [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 4]
def qkb := qam qfl [1048577, 18, 2361857, 265234, 1314312, 530450, 1842702, 2105358, 796161, 2635780]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1bp : q1rn 0 q1he qfl q1mb 12 := by
  apply q1m (witnesses := qkb) (cut := q1nw)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qep) (by decide +kernel)
  · exact q17h
  · decide +kernel
def q1n4 : Nat := 0xfffffffc0
abbrev q1ir : Nat := q1sb &&& q1n4
abbrev qh0 : List Nat := qac q1n4 q1sf [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]
def qkx := qam qh0 [1051656, 3090, 1314312, 2364936, 268306, 1842702, 2105358, 534041, 800778, 2636818]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18j : q1rn 0 q1n4 qh0 q1ir 12 := by
  apply q1m (witnesses := qkx) (cut := q1hr)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qea) (by decide +kernel)
  · exact q19m
  · decide +kernel
def q1om : Nat := 0xfffffffff
abbrev q1hv : Nat := q1sb &&& q1om
abbrev qh5 : List Nat := qac q1om q1sf [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]
def qj2 := qam qh5 [1310721, 18, 2624001, 265234, 1576456, 530450, 2104846, 2367502, 796161, 1062916, 2898962]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1f6 : q1rn 0 q1om qh5 q1hv 13 := by
  apply q1m (witnesses := qj2) (cut := q1nw)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qrd; decide +kernel
  · exact q8n (old := qep) (by decide +kernel)
  · exact q17h
  · decide +kernel
def q1qq : Nat := 0x28a28
abbrev q1hi : Nat := q1sb &&& q1qq
abbrev qei : List Nat := qac q1qq q1sf [0, 1, 9, 11, 2]
def q1mu : (Nat × Nat × List Nat × Nat × Nat) := (1, q1qq, qei, 4, q1hi)
def q1le : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1a2 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 11, 15, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3, 9, 17, 3, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def qxc : (Nat × Nat) := (0x883c120f0882c0605, 4)
def qk5 := qam qei []
def q16t : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x2 0x1c14 4 2 5 1 1 2
def q1gs : (Nat → Nat × Nat) := fun i => qqm 2 7 0x3050 i
def q1nx := qij q1qq 4 (qn8 qei 0xc3c21 0xaa541 4) 3 q1gs
def qub := q15m q1qq qei 3 1 q1gs
def qnk : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q154 := q1eq qnk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13a : qrb q1qq q1hi 36 q154 := q98 (by decide +kernel)
def q15j := qkq q1qq q1hi q1a2 (q8d q1hi q1le) 2 qub q154 q16t qxc q1nx
def qto (token : Nat) : Bool :=
  let s := q128 qei 3 1 token
  !qcx qk5 s.2.2.1 || q13d q1qq q1hi q1a2 (q8d q1hi q1le) s ||
  q1rl 2 qub q154 q16t 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qey : q113 0 32 qto = true := by decide +kernel
theorem q1ef : qhk q1qq q1hi q1a2 (q8d q1hi q1le) qk5 (q1rl 2 qub q154 q16t 0) qei 3 1 = true := qey
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qti : q113 0 2 q15j = true := by decide +kernel
theorem qxa : q113 0 2 q15j = true := qti
theorem q15c : q1rq q1le := show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15d : q1rn 1 q1qq qei q1hi 4 := by
  apply qs6 _ _ _ _ q13a _ _ _ (q96 (by decide) q1jc) q15c _ q1ef qxa
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1p6 : Nat := 0x2a02a
abbrev q1qa : Nat := q1sb &&& q1p6
abbrev qfn : List Nat := qac q1p6 q1sf [0, 7, 9, 11, 2]
def q1ju : (Nat × Nat × List Nat × Nat × Nat) := (1, q1p6, qfn, 4, q1qa)
def q1gl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d65544d245014e30b3ca0c9207346044080 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q158 : q1rn 1 q1p6 qfn q1qa 4 := by
  apply q5 q1gl q15d
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1os : Nat := 0x2b02b
abbrev q1gk : Nat := q1sb &&& q1os
abbrev qhc : List Nat := qac q1os q1sf [0, 6, 7, 9, 11, 2]
def q1l4 : List (Nat × Nat × List Nat × Nat × Nat) := [q1ju]
def q1dq : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 12, 13, 15, 0, 0, 0, 0, 0, 0, 0, 1, 3, 17, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def q11m : (Nat × Nat) := (0x0, 0)
def qlp := qam qhc []
def q14i : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q1m7 : (Nat → Nat × Nat) := fun _ => (0,0)
def q1jb := qij q1os 0 (qn8 qhc 0x0 0x0 0) 4 q1m7
def qtx := q15m q1os qhc 4 1 q1m7
def qnv : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q14z := q1eq qnv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q194 : qrb q1os q1gk 36 q14z := q98 (by decide +kernel)
def q1dc := qkq q1os q1gk q1dq (q8d q1gk q1l4) 0 qtx q14z q14i q11m q1jb
def qys (token : Nat) : Bool :=
  let s := q128 qhc 4 1 token
  !qcx qlp s.2.2.1 || q13d q1os q1gk q1dq (q8d q1gk q1l4) s ||
  q1rl 0 qtx q14z q14i 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qft : q113 0 64 qys = true := by decide +kernel
theorem q1a3 : qhk q1os q1gk q1dq (q8d q1gk q1l4) qlp (q1rl 0 qtx q14z q14i 0) qhc 4 1 = true := qft
theorem q11e : q113 0 0 q1dc = true := rfl
theorem q13u : q1rq q1l4 := qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14r : q1rn 1 q1os qhc q1gk 5 := by
  apply qs6 _ _ _ _ q194 _ _ _ (q96 (by decide) q1n1) q13u _ q1a3 q11e
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1l4, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1ll : Nat := 0x11440451
abbrev q1p5 : Nat := q1sb &&& q1ll
abbrev qf9 : List Nat := qac q1ll q1sf [0, 1, 3, 6, 10, 4]
def q1pp : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ll, qf9, 5, q1p5)
def q1h8 : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1fp : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 22, 28, 0, 0, 0, 0, 0, 0, 0, 0, 18, 4, 10, 24, 18, 18, 18, 18, 18, 18, 18, 18], rfl⟩
def q114 : (Nat × Nat) := (0x301c05070081c0c01814060c0000800, 7)
def qkv := qam qf9 []
def q1gb : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0xa40844 0x1a0509a6b1260b 6 3 6 2 1 3
def q1jy : (Nat → Nat × Nat) := fun i => qqm 3 8 0x83988158 i
def q1gz := qij q1ll 7 (qn8 qf9 0x38701e00603 0x25359401211 7) 4 q1jy
def q10g := q15m q1ll qf9 4 1 q1jy
def qog (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de7466da64a5c05544c44503ce34c2d82481dc1520c2056 6 i.val)
def q8u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de7466da64a5c05544c44503ce34c2d82481dc1520c2056 6 i.val)
def qod : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfeebbfbae, 0), (0x410, 14), (0x41, 22)], [(0x1040000, 14), (0x10400000, 22)])], qog, q8u)]
def q19g := q1eq qod
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q149 : qrb q1ll q1p5 36 q19g := q98 (by decide +kernel)
def q1av := qkq q1ll q1p5 q1fp (q8d q1p5 q1h8) 4 q10g q19g q1gb q114 q1gz
def q109 (token : Nat) : Bool :=
  let s := q128 qf9 4 1 token
  !qcx qkv s.2.2.1 || q13d q1ll q1p5 q1fp (q8d q1p5 q1h8) s ||
  q1rl 4 q10g q19g q1gb 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qee : q113 0 64 q109 = true := by decide +kernel
theorem q13v : qhk q1ll q1p5 q1fp (q8d q1p5 q1h8) qkv (q1rl 4 q10g q19g q1gb 0) qf9 4 1 = true := qee
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvm : q113 0 4 q1av = true := by decide +kernel
theorem qtn : q113 0 4 q1av = true := qvm
theorem q16y : q1rq q1h8 := show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14e : q1rn 1 q1ll qf9 q1p5 5 := by
  apply qs6 _ _ _ _ q149 _ _ _ (q96 (by decide) q1pn) q16y _ q13v qtn
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1mz : Nat := 0x451440011
abbrev q1pu : Nat := q1sb &&& q1mz
abbrev qfb : List Nat := qac q1mz q1sf [0, 3, 4, 6, 10, 5]
def q1h9 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1mz, qfb, 5, q1pu)
def q1ly (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e181f75b69c6575585164d14123ce34c2ca26220719e1440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1de : q1rn 1 q1mz qfb q1pu 5 := by
  apply q5 q1ly q14e
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1l7 : Nat := 0x451440440
abbrev q1mi : Nat := q1sb &&& q1l7
abbrev qek : List Nat := qac q1l7 q1sf [1, 3, 4, 6, 10, 5]
def q1hm : (Nat × Nat × List Nat × Nat × Nat) := (1, q1l7, qek, 5, q1mi)
def q1kt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e181f75b69c6575585164d14123ce34c2c92221c511e0ca081006 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1do : q1rn 1 q1l7 qek q1mi 5 := by
  apply q5 q1kt q14e
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1pl : Nat := 0x861840021
abbrev q1i1 : Nat := q1sb &&& q1pl
abbrev qg0 : List Nat := qac q1pl q1sf [0, 3, 4, 6, 11, 5]
def q1q1 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1pl, qg0, 5, q1i1)
def q1je (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8a181f71b6995955134503ce34c8cb74a5c52481c6103782601480 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16e : q1rn 1 q1pl qg0 q1i1 5 := by
  apply q5 q1je q14r
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1lo : Nat := 0x269a6
abbrev q1ih : Nat := q1sb &&& q1lo
abbrev qfk : List Nat := qac q1lo q1sf [0, 1, 7, 8, 11, 2]
def q1qe : (Nat × Nat × List Nat × Nat × Nat) := (1, q1lo, qfk, 5, q1ih)
def q1kl : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1dr : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 5, 11, 13, 7, 7, 7, 7, 7, 7, 7, 7, 1, 2, 8, 14, 17, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def qw7 : (Nat × Nat) := (0x88341c0d00834220b0081c0405, 6)
def qkf := qam qfk []
def q1cq : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x1 0x35 2 1 6 1 1 1
def q1k5 : (Nat → Nat × Nat) := fun i => qqm 1 7 0x6a i
def q1h4 := qij q1lo 6 (qn8 qfk 0xe0503a181 0xd2444a00b 6) 4 q1k5
def qv8 := q15m q1lo qfk 4 1 q1k5
def qoe : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q18m := q1eq qoe
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1a1 : qrb q1lo q1ih 36 q18m := q98 (by decide +kernel)
def q155 := qkq q1lo q1ih q1dr (q8d q1ih q1kl) 1 qv8 q18m q1cq qw7 q1h4
def q10l (token : Nat) : Bool :=
  let s := q128 qfk 4 1 token
  !qcx qkf s.2.2.1 || q13d q1lo q1ih q1dr (q8d q1ih q1kl) s ||
  q1rl 1 qv8 q18m q1cq 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgg : q113 0 64 q10l = true := by decide +kernel
theorem q1ez : qhk q1lo q1ih q1dr (q8d q1ih q1kl) qkf (q1rl 1 qv8 q18m q1cq 0) qfk 4 1 = true := qgg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtu : q113 0 1 q155 = true := by decide +kernel
theorem qun : q113 0 1 q155 = true := qtu
theorem q17w : q1rq q1kl := show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1fy : q1rn 1 q1lo qfk q1ih 5 := by
  apply qs6 _ _ _ _ q1a1 _ _ _ (q96 (by decide) q1gp) q17w _ q1ez qun
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1mh : Nat := 0x29a69
abbrev q1hd : Nat := q1sb &&& q1mh
abbrev qgs : List Nat := qac q1mh q1sf [0, 1, 6, 9, 11, 2]
def q1o3 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1mh, qgs, 5, q1hd)
def q1nh : List (Nat × Nat × List Nat × Nat × Nat) := [q1mu]
def q1bh : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 5, 11, 12, 15, 0, 0, 0, 0, 0, 0, 3, 9, 17, 3, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def qu9 : (Nat × Nat) := (0x220f0483c220c0882c0600, 5)
def qkh := qam qgs []
def q145 : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x19 0x71a038 3 1 10 1 1 1
def q1if : (Nat → Nat × Nat) := fun i => qqm 2 12 0xc690e0 i
def q1l3 := qij q1mh 5 (qn8 qgs 0x382c1441 0x2d648101 5) 4 q1if
def qyi := q15m q1mh qgs 4 1 q1if
def qok : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1fs := q1eq qok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19x : qrb q1mh q1hd 36 q1fs := q98 (by decide +kernel)
def q1b9 := qkq q1mh q1hd q1bh (q8d q1hd q1nh) 2 qyi q1fs q145 qu9 q1l3
def qzf (token : Nat) : Bool :=
  let s := q128 qgs 4 1 token
  !qcx qkh s.2.2.1 || q13d q1mh q1hd q1bh (q8d q1hd q1nh) s ||
  q1rl 2 qyi q1fs q145 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhw : q113 0 64 qzf = true := by decide +kernel
theorem q1f0 : qhk q1mh q1hd q1bh (q8d q1hd q1nh) qkh (q1rl 2 qyi q1fs q145 0) qgs 4 1 = true := qhw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzs : q113 0 2 q1b9 = true := by decide +kernel
theorem qyz : q113 0 2 q1b9 = true := qzs
theorem q1g2 : q1rq q1nh := qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q15d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1fd : q1rn 1 q1mh qgs q1hd 5 := by
  apply qs6 _ _ _ _ q19x _ _ _ (q96 (by decide) q1ky) q1g2 _ q1f0 qyz
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1nh, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1ht : Nat := 0x2aaaa
abbrev q1hb : Nat := q1sb &&& q1ht
abbrev qg7 : List Nat := qac q1ht q1sf [0, 1, 7, 9, 11, 2]
def q1l5 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ht, qg7, 6, q1hb)
def q1oz : List (Nat × Nat × List Nat × Nat × Nat) := [q1ju]
def q14l : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 5, 11, 13, 15, 7, 7, 7, 7, 7, 7, 7, 1, 3, 9, 17, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def q11f : (Nat × Nat) := (0x883c120f0183c220d00834220b0482c12070081c2205018140205, 12)
def qlu := qam qg7 []
def q18z : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0xb10000a10000009109 0x40205ca038e503a387260d881ac82e985a306c40b800f 8 4 10 4 1 4
def q1n7 : (Nat → Nat × Nat) := fun i => qqm 4 14 0x1080e40360ca1435006c0170c7040f0 i
def q1ob := qij q1ht 12 (qn8 qg7 0xf80067e00198078007 0x94494463208943028b 12) 5 q1n7
def qvs := q15m q1ht qg7 5 1 q1n7
def qon (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d65544d245014e2cc34a0481c63c40c2240 6 i.val)
def q9o (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d65544d245014e2cc34a0481c63c40c2240 6 i.val)
def qnm : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffff55dd, 0), (0x800, 2), (0x2, 8), (0x20, 10)], [(0x2000, 2), (0x200, 8), (0x8000, 10)])], qon, q9o)]
def q1af := q1eq qnm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18h : qrb q1ht q1hb 36 q1af := q98 (by decide +kernel)
def q186 := qkq q1ht q1hb q14l (q8d q1hb q1oz) 9 qvs q1af q18z q11f q1ob
def qz3 (token : Nat) : Bool :=
  let s := q128 qg7 5 1 token
  !qcx qlu s.2.2.1 || q13d q1ht q1hb q14l (q8d q1hb q1oz) s ||
  q1rl 9 qvs q1af q18z 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qew : q113 0 64 qz3 = true := by decide +kernel
theorem q1fc : qhk q1ht q1hb q14l (q8d q1hb q1oz) qlu (q1rl 9 qvs q1af q18z 0) qg7 5 1 = true := qew
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10q : q113 0 9 q186 = true := by decide +kernel
theorem qup : q113 0 9 q186 = true := q10q
theorem q1dd : q1rq q1oz := qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q175 : q1rn 1 q1ht qg7 q1hb 6 := by
  apply qs6 _ _ _ _ q18h _ _ _ (q96 (by decide) q1mm) q1dd _ q1fc qup
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1oz, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1n8 : Nat := 0x1c7007
abbrev q1mq : Nat := q1sb &&& q1n8
abbrev qi9 : List Nat := qac q1n8 q1sf [0, 2, 6, 7, 8, 3]
def q1km : (Nat × Nat × List Nat × Nat × Nat) := (1, q1n8, qi9, 5, q1mq)
def q1mk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d655140f48b2944c93081ce346005102043 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1da : q1rn 1 q1n8 qi9 q1mq 5 := by
  apply q5 q1mk q1fy
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1j9 : Nat := 0x4c04d3
abbrev q1go : Nat := q1sb &&& q1j9
abbrev qi4 : List Nat := qac q1j9 q1sf [0, 1, 6, 7, 10, 3]
def q1pd : (Nat × Nat × List Nat × Nat × Nat) := (1, q1j9, qi4, 6, q1go)
def q1qk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d551140f48e58d4cc18b2891c8005103042 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12x : q1rn 1 q1j9 qi4 q1go 6 := by
  apply q5 q1qk q175
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1pc : Nat := 0x555540
abbrev q1ql : Nat := q1sb &&& q1pc
abbrev qf6 : List Nat := qac q1pc q1sf [1, 2, 6, 8, 10, 3]
def q1ig : (Nat × Nat × List Nat × Nat × Nat) := (1, q1pc, qf6, 5, q1ql)
def q1lq (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d54d13cd48b25458730510e403182048280 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15z : q1rn 1 q1pc qf6 q1ql 5 := by
  apply q5 q1lq q1fy
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1jm : Nat := 0x8e3023
abbrev q1iw : Nat := q1sb &&& q1jm
abbrev qem : List Nat := qac q1jm q1sf [0, 2, 6, 7, 11, 3]
def q1nk : (Nat × Nat × List Nat × Nat × Nat) := (1, q1jm, qem, 6, q1iw)
def q1j3 : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1f1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 13, 5, 19, 23, 0, 0, 0, 0, 0, 0, 1, 17, 18, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def qx2 : (Nat × Nat) := (0x24170885c24130084c220d00834240c088300205090000200, 11)
def qji := qam qem []
def q17e : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0xb1920009 0x1820ac70414603a207310d981ad02e285a106d00b800f 8 4 10 2 3 4
def q1o2 : (Nat → Nat × Nat) := fun i => qqm 3 9 0x41d09b078 i
def q1lv := qij q1jm 11 (qn8 qem 0x3c06043c006c3c007 0x28924814b449240a5 11) 5 q1o2
def qur := q15m q1jm qem 5 1 q1o2
def qnz (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6583165543514903ce4d72ca2481c60040c2045 6 i.val)
def q9d (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6583165543514903ce4d72ca2481c60040c2045 6 i.val)
def qol (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6584d65545d20503ce1402ca2481c63440c244c 6 i.val)
def q9b (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6584d65545d20503ce1402ca2481c63440c244c 6 i.val)
def qob (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6583565543110503ce0052ca2481c64c40c2497 6 i.val)
def q93 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6580165541414903ce5d32ca2481c63040c244d 6 i.val)
def qop (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6584d65543414903ce3002ca2481c65c40c2445 6 i.val)
def qak (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6581565545d10503ce4cd2ca2481c60040c248c 6 i.val)
def qml (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6581565545d10503ce4cd2ca2481c60040c248c 6 i.val)
def q8w (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6584d65543414903ce3002ca2481c65c40c2445 6 i.val)
def qnt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6580165543120503ce3532ca2481c61440c2457 6 i.val)
def q90 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6580165543120503ce3532ca2481c61440c2457 6 i.val)
def qo1 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfff71cfde, 0), (0x20000, 1), (0x1, 5), (0x2000, 6), (0x1000, 11)], [(0x40000, 1), (0x20, 5), (0x80000, 6), (0x800000, 11)])], qnz, q9d), ([([(0xfff75cfdc, 0), (0x80000, 4), (0x20, 8), (0x1, 12), (0x2, 16)], [(0x800000, 4), (0x2000, 8), (0x1000, 12), (0x20000, 16)])], qol, q9b), ([([(0xfff71cfdc, 0), (0x20000, 1), (0x1020, 7), (0x2000, 10), (0x1, 13), (0x2, 16)], [(0x80000, 14), (0x40000, 17), (0x800000, 23)])], qob, q93), ([([(0xfff71cfdc, 0), (0x1000, 1), (0x80000, 4), (0x2000, 6), (0x1, 12), (0x2, 17)], [(0x40000, 1), (0x20, 5), (0x20000, 16), (0x800000, 18)])], qop, qak), ([([(0xfff71cfdc, 0), (0x20000, 1), (0x1, 5), (0x2, 16), (0x20, 18)], [(0x2000, 1), (0x800000, 4), (0x80000, 6), (0x1000, 12), (0x40000, 17)])], qml, q8w), ([([(0xfff75effc, 0), (0x1000, 7), (0x2, 16), (0x1, 23)], [(0x80000, 7), (0x20000, 16), (0x800000, 23)])], qnt, q90)]
def q1fi := q1eq qo1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1br : qrb q1jm q1iw 36 q1fi := q98 (by decide +kernel)
def q1eg := qkq q1jm q1iw q1f1 (q8d q1iw q1j3) 4 qur q1fi q17e qx2 q1lv
def qv6 (token : Nat) : Bool :=
  let s := q128 qem 5 1 token
  !qcx qji s.2.2.1 || q13d q1jm q1iw q1f1 (q8d q1iw q1j3) s ||
  q1rl 4 qur q1fi q17e 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qfi : q113 0 64 qv6 = true := by decide +kernel
theorem q168 : qhk q1jm q1iw q1f1 (q8d q1iw q1j3) qji (q1rl 4 qur q1fi q17e 0) qem 5 1 = true := qfi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10n : q113 0 4 q1eg = true := by decide +kernel
theorem qw8 : q113 0 4 q1eg = true := q10n
theorem q18o : q1rq q1j3 := show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14x : q1rn 1 q1jm qem q1iw 6 := by
  apply qs6 _ _ _ _ q1br _ _ _ (q96 (by decide) q1n5) q18o _ q168 qw8
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1il : Nat := 0x130004d3
abbrev q1j4 : Nat := q1sb &&& q1il
abbrev qfq : List Nat := qac q1il q1sf [0, 1, 6, 7, 10, 4]
def q1mw : (Nat × Nat × List Nat × Nat × Nat) := (1, q1il, qfq, 6, q1j4)
def q1jn : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1as : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 7, 28, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 24, 25, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def qwm : (Nat × Nat) := (0xc870301c05070081c0c81c14070081c3006050183000020000200, 12)
def qin := qam qfq []
def q15v : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0xd2c100b100a10000009109 0x1a714824c3a05703453a4726d89acae9da36c4b80f 8 4 6 4 1 4
def q1kb : (Nat → Nat × Nat) := fun i => qqm 4 10 0x10a3279041f60717506c170a04f0 i
def q1mn := qij q1il 12 (qn8 qfq 0xf00f000e001f0f8007 0xc9434a8a1414248123 12) 5 q1kb
def quh := q15m q1il qfq 5 1 q1kb
def qn7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da10a5d65544d24503ce34c2d82480061590c2047 6 i.val)
def q9y (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da10a5d65544d24503ce34c2d82480061590c2047 6 i.val)
def qoh : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffcfffb6e, 0), (0x1, 7), (0x400, 14), (0x10, 21)], [(0x80, 7), (0x1000000, 14), (0x2000000, 21)])], qn7, q9y)]
def q14f := q1eq qoh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16d : qrb q1il q1j4 36 q14f := q98 (by decide +kernel)
def q1ap := qkq q1il q1j4 q1as (q8d q1j4 q1jn) 11 quh q14f q15v qwm q1mn
def qvi (token : Nat) : Bool :=
  let s := q128 qfq 5 1 token
  !qcx qin s.2.2.1 || q13d q1il q1j4 q1as (q8d q1j4 q1jn) s ||
  q1rl 11 quh q14f q15v 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qeh : q113 0 64 qvi = true := by decide +kernel
theorem q199 : qhk q1il q1j4 q1as (q8d q1j4 q1jn) qin (q1rl 11 quh q14f q15v 0) qfq 5 1 = true := qeh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw2 : q113 0 11 q1ap = true := by decide +kernel
theorem q10m : q113 0 11 q1ap = true := qw2
theorem q1ga : q1rq q1jn := show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q156 : q1rn 1 q1il qfq q1j4 6 := by
  apply qs6 _ _ _ _ q16d _ _ _ (q96 (by decide) q1j7) q1ga _ q199 q10m
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1q2 : Nat := 0x134c0013
abbrev q1gj : Nat := q1sb &&& q1q2
abbrev qf4 : List Nat := qac q1q2 q1sf [0, 3, 6, 7, 10, 4]
def q1h7 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1q2, qf4, 6, q1gj)
def q1jl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de7406da6125d551140f38d30b2892041c67161410c2653 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16u : q1rn 1 q1q2 qf4 q1gj 6 := by
  apply q5 q1jl q156
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1pm : Nat := 0x134c04c0
abbrev q1mc : Nat := q1sb &&& q1pm
abbrev qe2 : List Nat := qac q1pm q1sf [1, 3, 6, 7, 10, 4]
def q1ou : (Nat × Nat × List Nat × Nat × Nat) := (1, q1pm, qe2, 6, q1mc)
def q1ii (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75b6975544503ce34c28b7095881c56444c3182601480 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1e7 : q1rn 1 q1pm qe2 q1mc 6 := by
  apply q5 q1ii q175
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1pr : Nat := 0x23023023
abbrev q1nm : Nat := q1sb &&& q1pr
abbrev qfg : List Nat := qac q1pr q1sf [0, 2, 6, 7, 11, 4]
def q1oy : (Nat × Nat × List Nat × Nat × Nat) := (1, q1pr, qfg, 6, q1nm)
def q1o7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de71b6975955134903ce44b34a309148047006744643602 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1gi : q1rn 1 q1pr qfg q1nm 6 := by
  apply q5 q1o7 q175
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1ic : Nat := 0x2aaaa000
abbrev q1ni : Nat := q1sb &&& q1ic
abbrev qgf : List Nat := qac q1ic q1sf [2, 3, 7, 9, 11, 4]
def q1pk : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ic, qgf, 6, q1ni)
def q1nf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de71a61651240e30b2894487475c63456444c33c26c1540 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q166 : q1rn 1 q1ic qgf q1ni 6 := by
  apply q5 q1nf q175
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1p9 : Nat := 0x31031031
abbrev q1qi : Nat := q1sb &&& q1p9
abbrev qeb : List Nat := qac q1p9 q1sf [0, 2, 6, 10, 11, 4]
def q1hh : (Nat × Nat × List Nat × Nat × Nat) := (1, q1p9, qeb, 6, q1qi)
def q1li (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de6da6575957544d271844f38d40c2ca2481c6143081100 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q146 : q1rn 1 q1p9 qeb q1qi 6 := by
  apply q5 q1li q14x
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1lb : Nat := 0x31c40031
abbrev q1kp : Nat := q1sb &&& q1lb
abbrev qg1 : List Nat := qac q1lb q1sf [0, 3, 6, 10, 11, 4]
def q1pq : (Nat × Nat × List Nat × Nat × Nat) := (1, q1lb, qg1, 5, q1kp)
def q1it (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de6da6555134503ce34c10b00a24570860719d583482057 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15f : q1rn 1 q1lb qg1 q1kp 5 := by
  apply q5 q1it q1fd
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1kf : Nat := 0x32032c80
abbrev q1j1 : Nat := q1sb &&& q1kf
abbrev qhv : List Nat := qac q1kf q1sf [1, 2, 7, 10, 11, 4]
def q1js : (Nat × Nat × List Nat × Nat × Nat) := (1, q1kf, qhv, 6, q1j1)
def q1hs (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de6da6175957544d271944f38c40d2481851032c2040287 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1fb : q1rn 1 q1kf qhv q1j1 6 := by
  apply q5 q1hs q14x
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1jk : Nat := 0x8e3023000
abbrev q1p0 : Nat := q1sb &&& q1jk
abbrev qhs : List Nat := qac q1jk q1sf [2, 4, 6, 7, 11, 5]
def q1nt : (Nat × Nat × List Nat × Nat × Nat) := (1, q1jk, qhs, 6, q1p0)
def q1pz (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8a181c6da5dd5956585134903ce2ca2481c615110334c0a30407de 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1e9 : q1rn 1 q1jk qhs q1p0 6 := by
  apply q5 q1pz q156
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1ld : Nat := 0x8e38c0000
abbrev q1iv : Nat := q1sb &&& q1ld
abbrev qh2 : List Nat := qac q1ld q1sf [3, 4, 6, 7, 11, 5]
def q1kr : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ld, qh2, 6, q1iv)
def q1pv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8a181c6da59e5547e34503ce34c2ca2481c61521034d709804065d 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q176 : q1rn 1 q1ld qh2 q1iv 6 := by
  apply q5 q1pv q156
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1qn : Nat := 0xc40c40031
abbrev q1nz : Nat := q1sb &&& q1qn
abbrev qho : List Nat := qac q1qn q1sf [0, 3, 6, 10, 11, 5]
def q1qg : (Nat × Nat × List Nat × Nat × Nat) := (1, q1qn, qho, 6, q1nz)
def q1jo (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8607dd71b6996155134503ce34c48b58a5c90081071467838828c1 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1bz : q1rn 1 q1qn qho q1nz 6 := by
  apply q5 q1jo q175
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1p8 : Nat := 0xc40c40c40
abbrev q1hk : Nat := q1sb &&& q1p8
abbrev qgt : List Nat := qac q1p8 q1sf [1, 3, 6, 10, 11, 5]
def q1gr : (Nat × Nat × List Nat × Nat × Nat) := (1, q1p8, qgt, 6, q1hk)
def q1mx (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8607dd71b6996155134503ce34c4895885c71852842c37828818c0 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1e4 : q1rn 1 q1p8 qgt q1hk 6 := by
  apply q5 q1mx q175
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1hj : Nat := 0xc71000031
abbrev q1md : Nat := q1sb &&& q1hj
abbrev qgy : List Nat := qac q1hj q1sf [0, 4, 6, 10, 11, 5]
def q1jt : (Nat × Nat × List Nat × Nat × Nat) := (1, q1hj, qgy, 6, q1md)
def q1p3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8607db6995d65544d24503ce34c60b70a7490081071467838828c1 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17o : q1rn 1 q1hj qgy q1md 6 := by
  apply q5 q1p3 q175
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1qw : Nat := 0x11451451
abbrev q1lm : Nat := q1sb &&& q1qw
abbrev qgx : List Nat := qac q1qw q1sf [0, 1, 2, 3, 6, 10, 4]
def q1kh : (Nat × Nat × List Nat × Nat × Nat) := (1, q1qw, qgx, 6, q1lm)
def q1n0 : List (Nat × Nat × List Nat × Nat × Nat) := [q1pp]
def q15r : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 16, 22, 28, 0, 0, 0, 0, 0, 0, 18, 4, 10, 24, 18, 18, 18, 18, 18, 18, 18, 18], rfl⟩
def qxq : (Nat × Nat) := (0x0, 0)
def qk4 := qam qgx []
def q1g9 : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q1o0 : (Nat → Nat × Nat) := fun _ => (0,0)
def q1mt := qij q1qw 0 (qn8 qgx 0x0 0x0 0) 5 q1o0
def quy := q15m q1qw qgx 5 1 q1o0
def qoo : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1c9 := q1eq qoo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15n : qrb q1qw q1lm 36 q1c9 := q98 (by decide +kernel)
def q1dh := qkq q1qw q1lm q15r (q8d q1lm q1n0) 0 quy q1c9 q1g9 qxq q1mt
def qye (token : Nat) : Bool :=
  let s := q128 qgx 5 1 token
  !qcx qk4 s.2.2.1 || q13d q1qw q1lm q15r (q8d q1lm q1n0) s ||
  q1rl 0 quy q1c9 q1g9 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qfw : q113 0 64 qye = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcn : q113 64 64 qye = true := by decide +kernel
theorem qaf : q113 0 128 qye = true := (@qa6 0 64 64 qye qfw qcn)
theorem q18r : qhk q1qw q1lm q15r (q8d q1lm q1n0) qk4 (q1rl 0 quy q1c9 q1g9 0) qgx 5 1 = true := qaf
theorem qxp : q113 0 0 q1dh = true := rfl
theorem q1fa : q1rq q1n0 := qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q14e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1c8 : q1rn 1 q1qw qgx q1lm 6 := by
  apply qs6 _ _ _ _ q15n _ _ _ (q96 (by decide) q1ai) q1fa _ q18r qxp
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1n0, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1gu : Nat := 0x451451440
abbrev q1pi : Nat := q1sb &&& q1gu
abbrev qhe : List Nat := qac q1gu q1sf [1, 2, 3, 4, 6, 10, 5]
def q1oi : (Nat × Nat × List Nat × Nat × Nat) := (1, q1gu, qhe, 6, q1pi)
def q1hw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e181f75b69c6575585164d13d239034b24c2221c511e0ca081006 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1b7 : q1rn 1 q1gu qhe q1pi 6 := by
  apply q5 q1hw q1c8
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1ik : Nat := 0x861861840
abbrev q1ho : Nat := q1sb &&& q1ik
abbrev qgr : List Nat := qac q1ik q1sf [1, 2, 3, 4, 6, 11, 5]
def q1p4 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ik, qgr, 6, q1ho)
def q1lp (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8a181f71b69d6565585174d03d238b34a2462231c511e0d108100c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14c : q1rn 1 q1ik qgr q1ho 6 := by
  apply q5 q1lp q1c8
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1jv : Nat := 0x2baeb
abbrev q1m9 : Nat := q1sb &&& q1jv
abbrev qfv : List Nat := qac q1jv q1sf [0, 1, 6, 7, 9, 11, 2]
def q1mj : (Nat × Nat × List Nat × Nat × Nat) := (1, q1jv, qfv, 7, q1m9)
def q1k7 : List (Nat × Nat × List Nat × Nat × Nat) := [q1l5, q1o3]
def q16h : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 7, 5, 11, 12, 13, 15, 0, 0, 0, 0, 1, 3, 9, 17, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def q120 : (Nat × Nat) := (0x220f0483c060f08834020d08830220b0481c0207048182205018000200, 13)
def qiq := qam qfv []
def q1fz : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x7a007169006100594a2c002104 0xd93260141807080387324298d180a88050a932499b20cd06050131c703dac1e840f2003b 8 3 12 4 1 3
def q1q4 : (Nat → Nat × Nat) := fun i => qqm 4 16 0x7b0932c028c07a0932333633343324702a431a502840283079031c103b0 i
def q1qp := qij q1jv 13 (qn8 qfv 0x7e00089c00198022c0f0007 0x4b12588c2a0888001050513 13) 6 q1q4
def q111 := q15m q1jv qfv 6 1 q1q4
def qmo : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1dn := q1eq qmo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q144 : qrb q1jv q1m9 36 q1dn := q98 (by decide +kernel)
def q19j := qkq q1jv q1m9 q16h (q8d q1m9 q1k7) 15 q111 q1dn q1fz q120 q1qp
def qva (token : Nat) : Bool :=
  let s := q128 qfv 6 1 token
  !qcx qiq s.2.2.1 || q13d q1jv q1m9 q16h (q8d q1m9 q1k7) s ||
  q1rl 15 q111 q1dn q1fz 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qht : q113 0 64 qva = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbx : q113 64 64 qva = true := by decide +kernel
theorem q91 : q113 0 128 qva = true := (@qa6 0 64 64 qva qht qbx)
theorem q16l : qhk q1jv q1m9 q16h (q8d q1m9 q1k7) qiq (q1rl 15 q111 q1dn q1fz 0) qfv 6 1 = true := q91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyp : q113 0 15 q19j = true := by decide +kernel
theorem q11x : q113 0 15 q19j = true := qyp
theorem q17k : q1rq q1k7 := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q1fd) q175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15t : q1rn 1 q1jv qfv q1m9 7 := by
  apply qs6 _ _ _ _ q144 _ _ _ (q96 (by decide) q1dy) q17k _ q16l q11x
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1k7, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1jr : Nat := 0x2ebae
abbrev q1q3 : Nat := q1sb &&& q1jr
abbrev qhj : List Nat := qac q1jr q1sf [0, 1, 7, 8, 9, 11, 2]
def q1n3 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1jr, qhj, 7, q1q3)
def q1ja : List (Nat × Nat × List Nat × Nat × Nat) := [q1l5, q1qe]
def q1c2 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 5, 11, 13, 15, 7, 7, 7, 7, 7, 7, 7, 1, 2, 8, 3, 9, 14, 17, 1, 1, 1, 1, 1], rfl⟩
def qvg : (Nat × Nat) := (0x883c1c0f0483c060f088341c0d00834220b0402c12070401c0207088140405, 14)
def qj1 := qam qhj []
def q16a : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0xc40022004 0x501c3936201c6077407610750037 6 3 12 3 1 3
def q1lh : (Nat → Nat × Nat) := fun i => qqm 3 15 0xee007283b0936403881d401b8 i
def q1h2 := qij q1jr 14 (qn8 qhj 0x3f80018fc00000039c01f0003 0x33428908c1044a408420e0485 14) 6 q1lh
def qvz := q15m q1jr qhj 6 1 q1lh
def qno : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1b5 := q1eq qno
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14y : qrb q1jr q1q3 36 q1b5 := q98 (by decide +kernel)
def q1c1 := qkq q1jr q1q3 q1c2 (q8d q1q3 q1ja) 7 qvz q1b5 q16a qvg q1h2
def q112 (token : Nat) : Bool :=
  let s := q128 qhj 6 1 token
  !qcx qj1 s.2.2.1 || q13d q1jr q1q3 q1c2 (q8d q1q3 q1ja) s ||
  q1rl 7 qvz q1b5 q16a 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhd : q113 0 64 q112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qc6 : q113 64 64 q112 = true := by decide +kernel
theorem qa5 : q113 0 128 q112 = true := (@qa6 0 64 64 q112 qhd qc6)
theorem q16q : qhk q1jr q1q3 q1c2 (q8d q1q3 q1ja) qj1 (q1rl 7 qvz q1b5 q16a 0) qhj 6 1 = true := qa5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11d : q113 0 7 q1c1 = true := by decide +kernel
theorem quj : q113 0 7 q1c1 = true := q11d
theorem q1cb : q1rq q1ja := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q1fy) q175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ci : q1rn 1 q1jr qhj q1q3 7 := by
  apply qs6 _ _ _ _ q14y _ _ _ (q96 (by decide) q1fu) q1cb _ q16q quj
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1ja, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1nr : Nat := 0x4d34d3
abbrev q1ps : Nat := q1sb &&& q1nr
abbrev qi6 : List Nat := qac q1nr q1sf [0, 1, 2, 6, 7, 10, 3]
def q1k2 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1nr, qi6, 7, q1ps)
def q1k4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d55113ce48b00918c4c80451cd583102290 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19s : q1rn 1 q1nr qi6 q1ps 7 := by
  apply q5 q1k4 q15t
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1ls : Nat := 0x5c05d7
abbrev q1np : Nat := q1sb &&& q1ls
abbrev qhi : List Nat := qac q1ls q1sf [0, 1, 6, 7, 8, 10, 3]
def q1q0 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ls, qhi, 7, q1np)
def q1qc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d54503ce48d5944cc18b2881c9005102043 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q189 : q1rn 1 q1ls qhi q1np 7 := by
  apply q5 q1qc q1ci
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1l2 : Nat := 0x9e7027
abbrev q1ln : Nat := q1sb &&& q1l2
abbrev qha : List Nat := qac q1l2 q1sf [0, 2, 6, 7, 8, 11, 3]
def q1gv : (Nat × Nat × List Nat × Nat × Nat) := (1, q1l2, qha, 7, q1ln)
def q1po : List (Nat × Nat × List Nat × Nat × Nat) := [q1nk]
def q19y : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 13, 5, 19, 23, 0, 0, 0, 0, 0, 0, 1, 2, 14, 17, 18, 20, 1, 1, 1, 1, 1, 1], rfl⟩
def q12c : (Nat × Nat) := (0xa05c24170885c28130904c0213088341c0d00834240c070300405090000400, 14)
def qj6 := qam qha []
def q141 : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x4 0x3be6e5b42f 6 3 7 1 2 3
def q1ny : (Nat → Nat × Nat) := fun i => qqm 2 9 0x378bc i
def q1ia := qij q1l2 14 (qn8 qha 0x3f00e0100001f8001b03e0007 0x3612220244d04812122320125 14) 6 q1ny
def qyb := q15m q1l2 qha 6 1 q1ny
def qof (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da65831654e3514903d44d72ca2481c60040c2045 6 i.val)
def q9s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da65831654e3514903d44d72ca2481c60040c2045 6 i.val)
def qnw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6580165421414903d45d32ca2481c63040ce44d 6 i.val)
def q8x (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da65835654e3110503c20052ca2481c64c40d4497 6 i.val)
def qmk : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfff618fde, 0), (0x20000, 1), (0x1, 5), (0x6000, 6), (0x1000, 11)], [(0x40000, 1), (0x20, 5), (0x180000, 6), (0x800000, 11)])], qof, q9s), ([([(0xfff618fd8, 0), (0x20, 14), (0x2, 17), (0x4, 18), (0x1, 23)], [(0x40000, 1), (0x100000, 6), (0x81000, 7), (0x800000, 10), (0x4000, 12), (0x2000, 13), (0x20000, 16)])], qnw, q8x)]
def q1cz := q1eq qmk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1b8 : qrb q1l2 q1ln 36 q1cz := q98 (by decide +kernel)
def q1be := qkq q1l2 q1ln q19y (q8d q1ln q1po) 2 qyb q1cz q141 q12c q1ia
def q11t (token : Nat) : Bool :=
  let s := q128 qha 6 1 token
  !qcx qj6 s.2.2.1 || q13d q1l2 q1ln q19y (q8d q1ln q1po) s ||
  q1rl 2 qyb q1cz q141 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qg2 : q113 0 64 q11t = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qde : q113 64 64 q11t = true := by decide +kernel
theorem q9u : q113 0 128 q11t = true := (@qa6 0 64 64 q11t qg2 qde)
theorem q183 : qhk q1l2 q1ln q19y (q8d q1ln q1po) qj6 (q1rl 2 qyb q1cz q141 0) qha 6 1 = true := q9u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxx : q113 0 2 q1be = true := by decide +kernel
theorem qyu : q113 0 2 q1be = true := qxx
theorem q19d : q1rq q1po := qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q14x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1aj : q1rn 1 q1l2 qha q1ln 7 := by
  apply qs6 _ _ _ _ q1b8 _ _ _ (q96 (by decide) q12r) q19d _ q183 qyu
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1po, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1h5 : Nat := 0xaeb02b
abbrev q1qj : Nat := q1sb &&& q1h5
abbrev qgc : List Nat := qac q1h5 q1sf [0, 2, 6, 7, 9, 11, 3]
def q1ku : (Nat × Nat × List Nat × Nat × Nat) := (1, q1h5, qgc, 7, q1qj)
def q1q7 : List (Nat × Nat × List Nat × Nat × Nat) := [q1nk]
def q1fj : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 13, 15, 5, 19, 23, 0, 0, 0, 0, 0, 1, 3, 17, 18, 21, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def qtl : (Nat × Nat) := (0x2a170905c22170a84c24130084c220f0183c220d00834240c088140605090000600, 15)
def qip := qam qgc []
def q195 : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x1a3 0x39441b90da02f 5 2 10 2 1 2
def q1jg : (Nat → Nat × Nat) := fun i => qqm 2 12 0x1b4ca10bc i
def q1iz := qij q1h5 15 (qn8 qgc 0x1f80380601801cc0004c0f8000f 0x1b0488a44885044090488a402a5 15) 6 q1jg
def qyo := q15m q1h5 qgc 6 1 q1jg
def qns (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6581560d40014503ce30d2ca2481c65c4542493 6 i.val)
def q9z (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6581560d40014503ce30d2ca2481c65c4542493 6 i.val)
def qmq : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfff53cfd4, 0), (0x1000, 1), (0x2, 17), (0x28, 18), (0x1, 19)], [(0x2000, 1), (0x40000, 17), (0xa00000, 18), (0x80000, 19)])], qns, q9z)]
def q18y := q1eq qmq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1a7 : qrb q1h5 q1qj 36 q18y := q98 (by decide +kernel)
def q130 := qkq q1h5 q1qj q1fj (q8d q1qj q1q7) 3 qyo q18y q195 qtl q1iz
def qv4 (token : Nat) : Bool :=
  let s := q128 qgc 6 1 token
  !qcx qip s.2.2.1 || q13d q1h5 q1qj q1fj (q8d q1qj q1q7) s ||
  q1rl 3 qyo q18y q195 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qf3 : q113 0 64 qv4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcq : q113 64 64 qv4 = true := by decide +kernel
theorem q9p : q113 0 128 qv4 = true := (@qa6 0 64 64 qv4 qf3 qcq)
theorem q1bx : qhk q1h5 q1qj q1fj (q8d q1qj q1q7) qip (q1rl 3 qyo q18y q195 0) qgc 6 1 = true := q9p
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxu : q113 0 3 q130 = true := by decide +kernel
theorem q103 : q113 0 3 q130 = true := qxu
theorem q1cf : q1rq q1q7 := qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q14x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q142 : q1rn 1 q1h5 qgc q1qj 7 := by
  apply qs6 _ _ _ _ q1a7 _ _ _ (q96 (by decide) q170) q1cf _ q1bx q103
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1q7, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1id : Nat := 0xbae02e
abbrev q1qu : Nat := q1sb &&& q1id
abbrev qh9 : List Nat := qac q1id q1sf [0, 2, 7, 8, 9, 11, 3]
def q1i3 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1id, qh9, 7, q1qu)
def q1ie (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da65859240c2ca4493ce3485c75544c61440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1fx : q1rn 1 q1id qh9 q1qu 7 := by
  apply q5 q1ie q1ci
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1qo : Nat := 0xcb2cb2
abbrev q1im : Nat := q1sb &&& q1qo
abbrev qes : List Nat := qac q1qo q1sf [0, 1, 2, 7, 10, 11, 3]
def q1i8 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1qo, qes, 7, q1im)
def q1pb (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da65855448f38c4491482d73460431d3402100296 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1e0 : q1rn 1 q1qo qes q1im 7 := by
  apply q5 q1pb q15t
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1j8 : Nat := 0xcc0cf3
abbrev q1m1 : Nat := q1sb &&& q1j8
abbrev qfs : List Nat := qac q1j8 q1sf [0, 1, 6, 7, 10, 11, 3]
def q1kz : (Nat × Nat × List Nat × Nat × Nat) := (1, q1j8, qfs, 7, q1m1)
def q1py (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585544503ce48d58c4d71892881cb003102045 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1bl : q1rn 1 q1j8 qfs q1m1 7 := by
  apply q5 q1py q15t
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1iq : Nat := 0xd75d40
abbrev q1kq : Nat := q1sb &&& q1iq
abbrev qdy : List Nat := qac q1iq q1sf [1, 2, 6, 8, 10, 11, 3]
def q1or : (Nat × Nat × List Nat × Nat × Nat) := (1, q1iq, qdy, 7, q1kq)
def q1ow (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d54d459244f34e40c2471440c22c1008286 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13f : q1rn 1 q1iq qdy q1kq 7 := by
  apply q5 q1ow q1aj
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1m5 : Nat := 0xe79e40
abbrev q1me : Nat := q1sb &&& q1m5
abbrev qer : List Nat := qac q1m5 q1sf [1, 2, 6, 9, 10, 11, 3]
def q1kk : (Nat × Nat × List Nat × Nat × Nat) := (1, q1m5, qer, 7, q1me)
def q1ot (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d455359244e3cd40c2071440c22c1240286 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1dv : q1rn 1 q1m5 qer q1me 7 := by
  apply q5 q1ot q142
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1is : Nat := 0xebae80
abbrev q1hz : Nat := q1sb &&& q1is
abbrev qgu : List Nat := qac q1is q1sf [1, 2, 7, 9, 10, 11, 3]
def q1jh : (Nat × Nat × List Nat × Nat × Nat) := (1, q1is, qgu, 7, q1hz)
def q1nd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da65851238c2064453c440d5c35425932c1240287 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1f3 : q1rn 1 q1is qgu q1hz 7 := by
  apply q5 q1nd q15t
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1gn : Nat := 0x130134d3
abbrev q1kw : Nat := q1sb &&& q1gn
abbrev qia : List Nat := qac q1gn q1sf [0, 1, 2, 6, 7, 10, 4]
def q1l8 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1gn, qia, 7, q1kw)
def q1ml : List (Nat × Nat × List Nat × Nat × Nat) := [q1mw]
def q18v : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 7, 13, 16, 28, 0, 0, 0, 0, 0, 1, 4, 10, 24, 25, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def qyc : (Nat × Nat) := (0xc870301c05070081c0504008100c834020d0c03014070081c1406020000200, 14)
def qly := qam qia []
def q1al : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0xe40310088004 0x6c710103c98b1c71ed47311ac05b 7 3 10 3 1 3
def q1op : (Nat → Nat × Nat) := fun i => qqm 4 14 0x1ec31c61cc0104c98b1c21ac05b0 i
def q1p2 := qij q1gn 14 (qn8 qia 0x3c00fc000d8009c3e00070003 0x30a03c5a0c94080000285054b 14) 6 q1op
def qxz := q15m q1gn qia 6 1 q1op
def qng : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1bs := q1eq qng
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1d9 : qrb q1gn q1kw 36 q1bs := q98 (by decide +kernel)
def q14h := qkq q1gn q1kw q18v (q8d q1kw q1ml) 8 qxz q1bs q1al qyc q1p2
def q12j (token : Nat) : Bool :=
  let s := q128 qia 6 1 token
  !qcx qly s.2.2.1 || q13d q1gn q1kw q18v (q8d q1kw q1ml) s ||
  q1rl 8 qxz q1bs q1al 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhn : q113 0 64 q12j = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qb2 : q113 64 64 q12j = true := by decide +kernel
theorem qa9 : q113 0 128 q12j = true := (@qa6 0 64 64 q12j qhn qb2)
theorem q18g : qhk q1gn q1kw q18v (q8d q1kw q1ml) qly (q1rl 8 qxz q1bs q1al 0) qia 6 1 = true := qa9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxj : q113 0 8 q14h = true := by decide +kernel
theorem qvv : q113 0 8 q14h = true := qxj
theorem q1bo : q1rq q1ml := qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19w : q1rn 1 q1gn qia q1kw 7 := by
  apply qs6 _ _ _ _ q1d9 _ _ _ (q96 (by decide) q14k) q1bo _ q18g qvv
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1ml, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1l6 : Nat := 0x134c04d3
abbrev q1qb : Nat := q1sb &&& q1l6
abbrev qhr : List Nat := qac q1l6 q1sf [0, 1, 3, 6, 7, 10, 4]
def q1l9 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1l6, qhr, 8, q1qb)
def q1mr : List (Nat × Nat × List Nat × Nat × Nat) := [q1pd, q1mw, q1h7, q1ou, q1pp]
def q1e3 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 7, 19, 22, 28, 0, 0, 0, 0, 0, 0, 18, 1, 4, 10, 24, 25, 18, 18, 18, 18, 18, 18], rfl⟩
def qvf : (Nat × Nat) := (0xc870301c05070081c0905814160205832130904c08130084c32070501c02070c81830060901814060c8003000090001400020000200, 24)
def qiw := qam qhr []
def q12s : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x8810000008618030007e10007c17440000007020000006c20000000006a10006815e55c10005a15620005410005214c34a14810004610004413c40000000000000003253010000002e1283014 0x2f3285f268c710183202e32858650a98d34ca06b63456650a40d13b1aa663448c688c0d0e8091d02842c54818a4f9951e3283803c658a0cb1a1a63530c52500a0a18e166402ac504c0d07b140d0281ec50358d08c9b109351cc6c300a8549b0993510c6c1d8d03315020340463c118a8181b01034640ff481fb683ead07bc40ef001dab83adb073500df141bb2836a506b440bf2c178d82e9705b2407e2c0dc28178001f 12 5 12 6 1 5
def q1pt : (Nat → Nat × Nat) := fun i => qqm 6 18 0x1fc0c40b9902e934bcca2e07b00ca2c328a58d2a034a41bc0635998d2606b018d230348c17c062a718a5c32a70ca1c02874079c05d018d58634658a5805b0190136284cc7140344c0fc0936324d4c6283d8d8c634340a8c037024d86935198d86634198a8602f018a8103604c7820340407c0 i
def q1lt := qij q1l6 24 (qn8 qhr 0xf00000fe000001fc000003ff0fe000001fc000003f 0xc11330364846813621488198088088240844126403 24) 7 q1pt
def qze := q15m q1l6 qhr 7 1 q1pt
def qmm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de7406da0445c65541ca4503ce34c2d22484d61580c265c 6 i.val)
def q9c (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de7406da0445c65541ca4503ce34c2d22484d61580c265c 6 i.val)
def qni : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfecb3fb2c, 0), (0x400, 8), (0x80, 12), (0x40, 16), (0x10, 20), (0x2, 24), (0x1, 28)], [(0x40000, 8), (0x80000, 12), (0x400000, 16), (0x1000000, 20), (0x2000000, 24), (0x10000000, 28)])], qmm, q9c)]
def q174 := q1eq qni
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1b3 : qrb q1l6 q1qb 36 q174 := q98 (by decide +kernel)
def q16b := qkq q1l6 q1qb q1e3 (q8d q1qb q1mr) 51 qze q174 q12s qvf q1lt
def qwh (token : Nat) : Bool :=
  let s := q128 qhr 7 1 token
  !qcx qiw s.2.2.1 || q13d q1l6 q1qb q1e3 (q8d q1qb q1mr) s ||
  q1rl 51 qze q174 q12s 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qf1 : q113 0 64 qwh = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbt : q113 64 64 qwh = true := by decide +kernel
theorem qal : q113 0 128 qwh = true := (@qa6 0 64 64 qwh qf1 qbt)
theorem q18f : qhk q1l6 q1qb q1e3 (q8d q1qb q1mr) qiw (q1rl 51 qze q174 q12s 0) qhr 7 1 = true := qal
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q104 : q113 0 16 q16b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp1 : q113 16 16 q16b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrz : q113 32 16 q16b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp7 : q113 48 3 q16b = true := by decide +kernel
theorem qn9 : q113 0 51 q16b = true := (@qa6 0 32 19 q16b (@qa6 0 16 16 q16b q104 qp1) (@qa6 32 16 3 q16b qrz qp7))
theorem qum : q113 0 51 q16b = true := qn9
theorem q19p : q1rq q1mr := qlv (qlv (qlv (qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q14e) q1e7) q16u) q156) q12x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ch : q1rn 1 q1l6 qhr q1qb 8 := by
  apply qs6 _ _ _ _ q1b3 _ _ _ (q96 (by decide) q1c3) q19p _ q18f qum
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1mr, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1oa : Nat := 0x134d3013
abbrev q1n2 : Nat := q1sb &&& q1oa
abbrev qe3 : List Nat := qac q1oa q1sf [0, 2, 3, 6, 7, 10, 4]
def q1o8 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1oa, qe3, 7, q1n2)
def q1ib (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de7406da0445d55113ce2cc2893502121c64d61580c265c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ey : q1rn 1 q1oa qe3 q1n2 7 := by
  apply q5 q1ib q19w
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1kd : Nat := 0x134d34c0
abbrev q1oc : Nat := q1sb &&& q1kd
abbrev qdx : List Nat := qac q1kd q1sf [1, 2, 3, 6, 7, 10, 4]
def q1ne : (Nat × Nat × List Nat × Nat × Nat) := (1, q1kd, qdx, 7, q1oc)
def q1on (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75b69755444f38b2482857045901c36424cd18160048c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1f7 : q1rn 1 q1kd qdx q1oc 7 := by
  apply q5 q1on q15t
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1g4 : Nat := 0x279e7000
abbrev q1cd : Nat := q1sb &&& q1g4
abbrev qcr : List Nat := qac q1g4 q1sf [2, 3, 6, 7, 8, 11, 4]
def q16v : (Nat × Nat × List Nat × Nat × Nat) := (1, q1g4, qcr, 7, q1cd)
def q1c0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de71b59540f2ca2481c644530e3445c34944c274161a640 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz1 : q1rn 1 q1g4 qcr q1cd 7 := by
  apply q5 q1c0 q1ci
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1gh : Nat := 0x33000cf3
abbrev q1f8 : Nat := q1sb &&& q1gh
abbrev qd1 : List Nat := qac q1gh q1sf [0, 1, 6, 7, 10, 11, 4]
def q13y : (Nat × Nat × List Nat × Nat × Nat) := (1, q1gh, qd1, 7, q1f8)
def q1ft (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de6dc69710a59551349141d3ce14b3583090062190c2047 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quk : q1rn 1 q1gh qd1 q1f8 7 := by
  apply q5 q1ft q19w
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q16z : Nat := 0x33cc0033
abbrev q18t : Nat := q1sb &&& q16z
abbrev qd2 : List Nat := qac q16z q1sf [0, 3, 6, 7, 10, 11, 4]
def q1c4 : (Nat × Nat × List Nat × Nat × Nat) := (1, q16z, qd2, 7, q18t)
def q1ew (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de6c069561251140f38d3052ca7572442077161810c2653 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx9 : q1rn 1 q16z qd2 q18t 7 := by
  apply q5 q1ew q19w
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1ek : Nat := 0x33cc0cc0
abbrev q1a0 : Nat := q1sb &&& q1ek
abbrev qca : List Nat := qac q1ek q1sf [1, 3, 6, 7, 10, 11, 4]
def q197 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ek, qca, 7, q1a0)
def q1fn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de6da5544503ce34c2482851841cb5834824d770160065d 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11b : q1rn 1 q1ek qca q1a0 7 := by
  apply q5 q1fn q15t
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1au : Nat := 0x35035d40
abbrev q1g1 : Nat := q1sb &&& q1au
abbrev qap : List Nat := qac q1au q1sf [1, 2, 6, 8, 10, 11, 4]
def q1ag : (Nat × Nat × List Nat × Nat × Nat) := (1, q1au, qap, 7, q1g1)
def q1bv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de6d95d655475349a71844f34e40c2471440c22c1008286 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qth : q1rn 1 q1au qap q1g1 7 := by
  apply q5 q1bv q1aj
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q15a : Nat := 0x36036d80
abbrev q19r : Nat := q1sb &&& q15a
abbrev qbc : List Nat := qac q15a q1sf [1, 2, 7, 8, 10, 11, 4]
def q1ed : (Nat × Nat × List Nat × Nat × Nat) := (1, q15a, qbc, 7, q19r)
def q18w (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de6d85d655475349a71944f30e40d2461440c22c1008287 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11l : q1rn 1 q15a qbc q19r 7 := by
  apply q5 q18w q1aj
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q16p : Nat := 0x39039e40
abbrev q17t : Nat := q1sb &&& q16p
abbrev qbj : List Nat := qac q16p q1sf [1, 2, 6, 9, 10, 11, 4]
def q139 : (Nat × Nat × List Nat × Nat × Nat) := (1, q16p, qbj, 7, q17t)
def q1cn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de6995d65547536d271844e3cd40c2071440c22c1240286 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwv : q1rn 1 q16p qbj q17t 7 := by
  apply q5 q1cn q142
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q13g : Nat := 0x4d34c04c0
abbrev q1a8 : Nat := q1sb &&& q13g
abbrev qbo : List Nat := qac q13g q1sf [1, 3, 4, 6, 7, 10, 5]
def q1d2 : (Nat × Nat × List Nat × Nat × Nat) := (1, q13g, qbo, 8, q1a8)
def q18a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e181d6da5dc55465845640f4d238d30b24814a1031c60a20407de 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw0 : q1rn 1 q13g qbo q1a8 8 := by
  apply q5 q18a q1ch
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q18i : Nat := 0x8e3023023
abbrev q1am : Nat := q1sb &&& q18i
abbrev qc8 : List Nat := qac q18i q1sf [0, 2, 4, 6, 7, 11, 5]
def q159 : List (Nat × Nat × List Nat × Nat × Nat) := [q1oy, q1nt]
def qug : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 13, 5, 29, 30, 0, 0, 0, 0, 0, 0, 24, 1, 25, 17, 31, 35, 24, 24, 24, 24, 24, 24], rfl⟩
def qrl : (Nat × Nat) := (0x0, 0)
def qfz := qam qc8 []
def qwc : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q15l : (Nat → Nat × Nat) := fun _ => (0,0)
def q16n := qij q18i 0 (qn8 qc8 0x0 0x0 0) 6 q15l
def qt9 := q15m q18i qc8 6 1 q15l
def qm1 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qv5 := q1eq qm1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtw : qrb q18i q1am 36 qv5 := q98 (by decide +kernel)
def quu := qkq q18i q1am qug (q8d q1am q159) 0 qt9 qv5 qwc qrl q16n
def qqr (token : Nat) : Bool :=
  let s := q128 qc8 6 1 token
  !qcx qfz s.2.2.1 || q13d q18i q1am qug (q8d q1am q159) s ||
  q1rl 0 qt9 qv5 qwc 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbg : q113 0 64 qqr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94 : q113 64 64 qqr = true := by decide +kernel
theorem q3v : q113 0 128 qqr = true := (@qa6 0 64 64 qqr qbg q94)
theorem qzq : qhk q18i q1am qug (q8d q1am q159) qfz (q1rl 0 qt9 qv5 qwc 0) qc8 6 1 = true := q3v
theorem qs5 : q113 0 0 quu = true := rfl
theorem q10f : q1rq q159 := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q1e9) q1gi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10t : q1rn 1 q18i qc8 q1am 7 := by
  apply qs6 _ _ _ _ qtw _ _ _ (q96 (by decide) q16s) q10f _ qzq qs5
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q159, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q18e : Nat := 0x8e38c08c0
abbrev q196 : Nat := q1sb &&& q18e
abbrev qcy : List Nat := qac q18e q1sf [1, 3, 4, 6, 7, 11, 5]
def q13h : (Nat × Nat × List Nat × Nat × Nat) := (1, q18e, qcy, 7, q196)
def q1ce (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8a181c6da59e5547e34503ce34c2862481cb1521034d709804065d 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvr : q1rn 1 q18e qcy q196 7 := by
  apply q5 q1ce q19w
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1el : Nat := 0xc71c40031
abbrev q1dp : Nat := q1sb &&& q1el
abbrev qb1 : List Nat := qac q1el q1sf [0, 3, 4, 6, 10, 11, 5]
def q1fk : (Nat × Nat × List Nat × Nat × Nat) := (1, q1el, qb1, 7, q1dp)
def q17n : List (Nat × Nat × List Nat × Nat × Nat) := [q1qg, q1jt, q1h9, q1q1, q1pq]
def qz2 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 22, 28, 5, 23, 29, 30, 0, 0, 0, 0, 0, 18, 24, 4, 34, 35, 18, 18, 18, 18, 18, 18, 18], rfl⟩
def qq4 : (Nat × Nat) := (0x11878441e0c078461d0c074301c020704416118140805090000800, 12)
def qhp := qam qb1 []
def qws : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x41000002b0084004 0x42832929d21c1293f91f10e9059 7 3 7 4 1 3
def q17a : (Nat → Nat × Nat) := fun i => qqm 4 11 0x288f20a50ea1c4e20a4b48590 i
def q17c := qij q1el 12 (qn8 qb1 0xe0018c070e031e001000f 0xd189084352c22c0002025 12) 6 q17a
def qqb := q15m q1el qb1 6 1 q17a
def qil : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q12a := q1eq qil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quw : qrb q1el q1dp 36 q12a := q98 (by decide +kernel)
def qzp := qkq q1el q1dp qz2 (q8d q1dp q17n) 9 qqb q12a qws qq4 q17c
def qrm (token : Nat) : Bool :=
  let s := q128 qb1 6 1 token
  !qcx qhp s.2.2.1 || q13d q1el q1dp qz2 (q8d q1dp q17n) s ||
  q1rl 9 qqb q12a qws 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qd6 : q113 0 64 qrm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa0 : q113 64 64 qrm = true := by decide +kernel
theorem q4e : q113 0 128 qrm = true := (@qa6 0 64 64 qrm qd6 qa0)
theorem q127 : qhk q1el q1dp qz2 (q8d q1dp q17n) qhp (q1rl 9 qqb q12a qws 0) qb1 6 1 = true := q4e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsm : q113 0 9 qzp = true := by decide +kernel
theorem qsu : q113 0 9 qzp = true := qsm
theorem qxl : q1rq q17n := qlv (qlv (qlv (qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q15f) q16e) q1de) q17o) q1bz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz4 : q1rn 1 q1el qb1 q1dp 7 := by
  apply qs6 _ _ _ _ quw _ _ _ (q96 (by decide) q188) qxl _ q127 qsu
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q17n, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q12o : Nat := 0xc71c40c40
abbrev q1ab : Nat := q1sb &&& q12o
abbrev qdt : List Nat := qac q12o q1sf [1, 3, 4, 6, 10, 11, 5]
def q14w : (Nat × Nat × List Nat × Nat × Nat) := (1, q12o, qdt, 7, q1ab)
def q13t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d65544d24503ce34c2481c51032ca081006 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxr : q1rn 1 q12o qdt q1ab 7 := by
  apply q5 q13t qz4
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q13b : Nat := 0xcf3000cc0
abbrev q1e2 : Nat := q1sb &&& q13b
abbrev qbd : List Nat := qac q13b q1sf [1, 4, 6, 7, 10, 11, 5]
def q1ae : (Nat × Nat × List Nat × Nat × Nat) := (1, q13b, qbd, 7, q1e2)
def q1di (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x66181b7c771a5d688a5544d245060f38d7863092051037420408cb 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz0 : q1rn 1 q13b qbd q1e2 7 := by
  apply q5 q1di q10t
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q16r : Nat := 0xd75000035
abbrev q187 : Nat := q1sb &&& q16r
abbrev qdc : List Nat := qac q16r q1sf [0, 4, 6, 8, 10, 11, 5]
def q1eh : (Nat × Nat × List Nat × Nat × Nat) := (1, q16r, qdc, 7, q187)
def q13p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x85f6d95d65544d24503ce34c2ca60971a7480071021467838a08c1 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv3 : q1rn 1 q16r qdc q187 7 := by
  apply q5 q13p q1ci
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q16j : Nat := 0x2fbef
abbrev q1e6 : Nat := q1sb &&& q16j
abbrev qav : List Nat := qac q16j q1sf [0, 1, 6, 7, 8, 9, 11, 2]
def q1fv : List (Nat × Nat × List Nat × Nat × Nat) := [q1mj, q1n3]
def q10c : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 7, 5, 11, 12, 13, 15, 0, 0, 0, 0, 1, 2, 8, 3, 9, 14, 17, 1, 1, 1, 1, 1], rfl⟩
def qqo : (Nat × Nat) := (0x0, 0)
def qh6 := qam qav []
def qz6 : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q17q : (Nat → Nat × Nat) := fun _ => (0,0)
def q19q := qij q16j 0 (qn8 qav 0x0 0x0 0) 7 q17q
def qsy := q15m q16j qav 7 1 q17q
def qjh : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q11p := q1eq qjh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q102 : qrb q16j q1e6 36 q11p := q98 (by decide +kernel)
def qwk := qkq q16j q1e6 q10c (q8d q1e6 q1fv) 0 qsy q11p qz6 qqo q19q
def qss (token : Nat) : Bool :=
  let s := q128 qav 7 1 token
  !qcx qh6 s.2.2.1 || q13d q16j q1e6 q10c (q8d q1e6 q1fv) s ||
  q1rl 0 qsy q11p qz6 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qct : q113 0 64 qss = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9v : q113 64 64 qss = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5r : q113 128 64 qss = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q74 : q113 192 64 qss = true := by decide +kernel
theorem q7u : q113 0 256 qss = true := (@qa6 0 128 128 qss (@qa6 0 64 64 qss qct q9v) (@qa6 128 64 64 qss q5r q74))
theorem qyk : qhk q16j q1e6 q10c (q8d q1e6 q1fv) qh6 (q1rl 0 qsy q11p qz6 0) qav 7 1 = true := q7u
theorem qr9 : q113 0 0 qwk = true := rfl
theorem q10i : q1rq q1fv := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q1ci) q15t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11j : q1rn 1 q16j qav q1e6 8 := by
  apply qs6 _ _ _ _ q102 _ _ _ (q96 (by decide) q1ei) q10i _ qyk qr9
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1fv, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1fm : Nat := 0x37df7
abbrev q16k : Nat := q1sb &&& q1fm
abbrev qcb : List Nat := qac q1fm q1sf [0, 1, 6, 7, 8, 10, 11, 2]
def q1ex : (Nat × Nat × List Nat × Nat × Nat) := (1, q1fm, qcb, 8, q16k)
def q17y (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75c6da6585d65544d244f40e34c2c92881c6143102040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyt : q1rn 1 q1fm qcb q16k 8 := by
  apply q5 q17y q11j
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1dm : Nat := 0xbef02f
abbrev q1bq : Nat := q1sb &&& q1dm
abbrev qb9 : List Nat := qac q1dm q1sf [0, 2, 6, 7, 8, 9, 11, 3]
def q12t : List (Nat × Nat × List Nat × Nat × Nat) := [q1gv, q1i3]
def q12f : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 13, 15, 5, 19, 23, 0, 0, 0, 0, 0, 1, 2, 14, 3, 17, 18, 20, 21, 1, 1, 1, 1], rfl⟩
def qsp : (Nat × Nat) := (0x0, 0)
def qeg := qam qb9 []
def q124 : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q1dz : (Nat → Nat × Nat) := fun _ => (0,0)
def q12q := qij q1dm 0 (qn8 qb9 0x0 0x0 0) 7 q1dz
def qrc := q15m q1dm qb9 7 1 q1dz
def qm7 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def quz := q1eq qm7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv7 : qrb q1dm q1bq 36 quz := q98 (by decide +kernel)
def qxg := qkq q1dm q1bq q12f (q8d q1bq q12t) 0 qrc quz q124 qsp q12q
def qpb (token : Nat) : Bool :=
  let s := q128 qb9 7 1 token
  !qcx qeg s.2.2.1 || q13d q1dm q1bq q12f (q8d q1bq q12t) s ||
  q1rl 0 qrc quz q124 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qc2 : q113 0 64 qpb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa8 : q113 64 64 qpb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3p : q113 128 64 qpb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5o : q113 192 64 qpb = true := by decide +kernel
theorem q38 : q113 0 256 qpb = true := (@qa6 0 128 128 qpb (@qa6 0 64 64 qpb qc2 qa8) (@qa6 128 64 64 qpb q3p q5o))
theorem qua : qhk q1dm q1bq q12f (q8d q1bq q12t) qeg (q1rl 0 qrc quz q124 0) qb9 7 1 = true := q38
theorem qpc : q113 0 0 qxg = true := rfl
theorem qz7 : q1rq q12t := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q1fx) q1aj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzh : q1rn 1 q1dm qb9 q1bq 8 := by
  apply qs6 _ _ _ _ qv7 _ _ _ (q96 (by decide) q1df) qz7 _ qua qpc
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q12t, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1ah : Nat := 0x134d34d3
abbrev q17u : Nat := q1sb &&& q1ah
abbrev qdk : List Nat := qac q1ah q1sf [0, 1, 2, 3, 6, 7, 10, 4]
def q17p : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ah, qdk, 9, q17u)
def q1dt : List (Nat × Nat × List Nat × Nat × Nat) := [q1l9, q1k2, q1l8, q1o8, q1ne]
def qw3 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 7, 13, 19, 16, 22, 28, 0, 0, 0, 18, 1, 4, 10, 24, 25, 18, 18, 18, 18, 18, 18], rfl⟩
def qsn : (Nat × Nat) := (0x321c0c070141c0207032160905814160205832130904c14130504008100c834020d0c030240c0901c14070081c1406008182400020000200, 25)
def qhm := qam qdk []
def qud : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x9440000232000000000080d4c000004c51200101000f134885000000000011004 0xc71032c4058cd13c4048cd11328d3d370f4cdd90b5640e58db863464cd983345cca95328500a90028358c0c336a4cd0a32520c6c932a1cca0e937ad8da66342cca86328124dc3935098d816343c3ee00eb1436c00bb 10 4 12 5 1 4
def q1gg : (Nat → Nat × Nat) := fun i => qqm 5 17 0xcda0669032a819a58ca200550c40899a44ca2205100fb049b998c1a66cc32a3192a8ca8e636832839941836c126e19350b1b058d021760 i
def q180 := qij q1ah 25 (qn8 qdk 0xf000007f8c0000399c000031f0fe000000fc000001f0000007 0xc88500199c14a2218528883840440c2000000088c0a022142b 25) 8 q1gg
def qqy := q15m q1ah qdk 8 1 q1gg
def qjx (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de7406da0445c65541ca44c3ce3502d22484d61580c265c 6 i.val)
def q6k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de7406da0445c65541ca44c3ce3502d22484d61580c265c 6 i.val)
def qkr : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfecb2eb2c, 0), (0x1000, 4), (0x400, 8), (0x80, 12), (0x40, 16), (0x10, 20), (0x2, 24), (0x1, 28)], [(0x10000, 4), (0x40000, 8), (0x80000, 12), (0x400000, 16), (0x1000000, 20), (0x2000000, 24), (0x10000000, 28)])], qjx, q6k)]
def q12l := q1eq qkr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyx : qrb q1ah q17u 36 q12l := q98 (by decide +kernel)
def qx3 := qkq q1ah q17u qw3 (q8d q17u q1dt) 26 qqy q12l qud qsn q180
def qpd (token : Nat) : Bool :=
  let s := q128 qdk 8 1 token
  !qcx qhm s.2.2.1 || q13d q1ah q17u qw3 (q8d q17u q1dt) s ||
  q1rl 26 qqy q12l qud 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbp : q113 0 64 qpd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qag : q113 64 64 qpd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q75 : q113 128 64 qpd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7p : q113 192 64 qpd = true := by decide +kernel
theorem q33 : q113 0 256 qpd = true := (@qa6 0 128 128 qpd (@qa6 0 64 64 qpd qbp qag) (@qa6 128 64 64 qpd q75 q7p))
theorem q11y : qhk q1ah q17u qw3 (q8d q17u q1dt) qhm (q1rl 26 qqy q12l qud 0) qdk 8 1 = true := q33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs1 : q113 0 16 qx3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnl : q113 16 10 qx3 = true := by decide +kernel
theorem qie : q113 0 26 qx3 = true := (@qa6 0 16 10 qx3 qs1 qnl)
theorem qr7 : q113 0 26 qx3 = true := qie
theorem qzt : q1rq q1dt := qlv (qlv (qlv (qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q1f7) q1ey) q19w) q19s) q1ch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu0 : q1rn 1 q1ah qdk q17u 9 := by
  apply qs6 _ _ _ _ qyx _ _ _ (q96 (by decide) q1e5) qzt _ q11y qr7
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1dt, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1bt : Nat := 0x37037037
abbrev q19h : Nat := q1sb &&& q1bt
abbrev qbw : List Nat := qac q1bt q1sf [0, 2, 6, 7, 8, 10, 11, 4]
def q1aa : (Nat × Nat × List Nat × Nat × Nat) := (1, q1bt, qbw, 8, q19h)
def q1cg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de6d759551375265a71844f34e40c2ca2481c6143042100 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu7 : q1rn 1 q1bt qbw q19h 8 := by
  apply q5 q1cg qzh
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q13s : Nat := 0x4d34d34c0
abbrev q1at : Nat := q1sb &&& q13s
abbrev qdm : List Nat := qac q13s q1sf [1, 2, 3, 4, 6, 7, 10, 5]
def q18q : (Nat × Nat × List Nat × Nat × Nat) := (1, q13s, qdm, 9, q1at)
def q1b6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e181d6da5dc5546584563ce4d22d024834c14a1031c60a20407de 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzm : q1rn 1 q13s qdm q1at 9 := by
  apply q5 q1b6 qu0
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q16o : Nat := 0x8e38e38c0
abbrev q1g6 : Nat := q1sb &&& q16o
abbrev qcl : List Nat := qac q16o q1sf [1, 2, 3, 4, 6, 7, 11, 5]
def q1co : (Nat × Nat × List Nat × Nat × Nat) := (1, q16o, qcl, 9, q1g6)
def q1g0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8a181c6da59d5546584173ce4d228b2481c615110334c0a30407de 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvx : q1rn 1 q16o qcl q1g6 9 := by
  apply q5 q1g0 qu0
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1b0 : Nat := 0x5d75d7
abbrev q1cw : Nat := q1sb &&& q1b0
abbrev qdg : List Nat := qac q1b0 q1sf [0, 1, 2, 6, 7, 8, 10, 3]
def q1er : List (Nat × Nat × List Nat × Nat × Nat) := [q1k2, q1q0, q1km, q1ig]
def qu8 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 7, 13, 16, 19, 22, 0, 0, 0, 0, 1, 2, 8, 14, 4, 10, 18, 20, 1, 1, 1, 1], rfl⟩
def qrr : (Nat × Nat) := (0x28160905814160205828130904c1c1005040081000834240c05030080c0083014070401c0207090181406040182400010000200, 23)
def qg4 := qam qdg []
def q126 : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x301 0x26423c7a4c7840f00db 6 3 11 3 1 3
def q1cy : (Nat → Nat × Nat) := fun i => qqm 3 14 0x3211c7a58f103c46d8 i
def q1et := qij q1b0 23 (qn8 qdg 0xfc0001e70000000000621c0003c7e07f800000fc000007 0xcc204863344228045002241442048040000844cc086643 23) 7 q1cy
def qq1 := q15m q1b0 qdg 7 1 q1cy
def ql4 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qvb := q1eq ql4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwe : qrb q1b0 q1cw 36 qvb := q98 (by decide +kernel)
def qx8 := qkq q1b0 q1cw qu8 (q8d q1cw q1er) 5 qq1 qvb q126 qrr q1et
def qqp (token : Nat) : Bool :=
  let s := q128 qdg 7 1 token
  !qcx qg4 s.2.2.1 || q13d q1b0 q1cw qu8 (q8d q1cw q1er) s ||
  q1rl 5 qq1 qvb q126 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qco : q113 0 64 qqp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8f : q113 64 64 qqp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7h : q113 128 64 qqp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6v : q113 192 64 qqp = true := by decide +kernel
theorem q6u : q113 0 256 qqp = true := (@qa6 0 128 128 qqp (@qa6 0 64 64 qqp qco q8f) (@qa6 128 64 64 qqp q7h q6v))
theorem qwq : qhk q1b0 q1cw qu8 (q8d q1cw q1er) qg4 (q1rl 5 qq1 qvb q126 0) qdg 7 1 = true := q6u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qry : q113 0 5 qx8 = true := by decide +kernel
theorem qpo : q113 0 5 qx8 = true := qry
theorem q117 : q1rq q1er := qlv (qlv (qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q15z) q1da) q189) q19s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qte : q1rn 1 q1b0 qdg q1cw 8 := by
  apply qs6 _ _ _ _ qwe _ _ _ (q96 (by decide) q18u) q117 _ qwq qpo
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1er, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def q198 : Nat := 0xebaeba
abbrev q1bd : Nat := q1sb &&& q198
abbrev qbn : List Nat := qac q198 q1sf [0, 1, 2, 7, 9, 10, 11, 3]
def q177 : (Nat × Nat × List Nat × Nat × Nat) := (1, q198, qbn, 8, q1bd)
def q18p : List (Nat × Nat × List Nat × Nat × Nat) := [q1i8, q1jh]
def qzn : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 13, 15, 16, 5, 11, 19, 22, 23, 7, 7, 7, 1, 3, 9, 4, 10, 17, 21, 1, 1, 1, 1, 1], rfl⟩
def qsf : (Nat × Nat) := (0xa85c22170a8581416020582a130084c22100504008100883c220d00834120b0501c12070081c2205, 18)
def qe7 := qam qbn []
def q115 : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x19 0x4a0ee 3 1 8 1 1 1
def q167 : (Nat → Nat × Nat) := fun i => qqm 2 10 0x287b8 i
def q1gf := qij q198 18 (qn8 qbn 0xfe003001139c000080061b807e0000780001 0xa400104c118c2290140208904c1108702922 18) 7 q167
def qt8 := q15m q198 qbn 7 1 q167
def qjb : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qvt := q1eq qjb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10x : qrb q198 q1bd 36 qvt := q98 (by decide +kernel)
def qve := qkq q198 q1bd qzn (q8d q1bd q18p) 2 qt8 qvt q115 qsf q1gf
def qq5 (token : Nat) : Bool :=
  let s := q128 qbn 7 1 token
  !qcx qe7 s.2.2.1 || q13d q198 q1bd qzn (q8d q1bd q18p) s ||
  q1rl 2 qt8 qvt q115 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qdb : q113 0 64 qq5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8z : q113 64 64 qq5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4p : q113 128 64 qq5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q39 : q113 192 64 qq5 = true := by decide +kernel
theorem q7v : q113 0 256 qq5 = true := (@qa6 0 128 128 qq5 (@qa6 0 64 64 qq5 qdb q8z) (@qa6 128 64 64 qq5 q4p q39))
theorem qxw : qhk q198 q1bd qzn (q8d q1bd q18p) qe7 (q1rl 2 qt8 qvt q115 0) qbn 7 1 = true := q7v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsa : q113 0 2 qve = true := by decide +kernel
theorem qpz : q113 0 2 qve = true := qsa
theorem q10o : q1rq q18p := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q1f3) q1e0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyy : q1rn 1 q198 qbn q1bd 8 := by
  apply qs6 _ _ _ _ q10x _ _ _ (q96 (by decide) q17i) q10o _ qxw qpz
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q18p, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1ax : Nat := 0x175d75c0
abbrev q1d1 : Nat := q1sb &&& q1ax
abbrev qc3 : List Nat := qac q1ax q1sf [1, 2, 3, 6, 7, 8, 10, 4]
def q1bi : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ax, qc3, 8, q1d1)
def q185 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de75b5d544f2c62481ca14c10e3500d20944d605801a65c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12b : q1rn 1 q1ax qc3 q1d1 8 := by
  apply q5 q185 qte
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q171 : Nat := 0x279e7027
abbrev q1ca : Nat := q1sb &&& q171
abbrev qbq : List Nat := qac q171 q1sf [0, 2, 3, 6, 7, 8, 11, 4]
def q14a : (Nat × Nat × List Nat × Nat × Nat) := (1, q171, qbq, 8, q1ca)
def q15y : List (Nat × Nat × List Nat × Nat × Nat) := [q1gv, q16v]
def qzy : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 13, 19, 5, 23, 29, 0, 0, 0, 0, 0, 18, 1, 2, 14, 20, 17, 24, 25, 26, 18, 18, 18], rfl⟩
def qsx : (Nat × Nat) := (0x0, 0)
def qeo := qam qbq []
def qtz : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q1f4 : (Nat → Nat × Nat) := fun _ => (0,0)
def q19n := qij q171 0 (qn8 qbq 0x0 0x0 0) 7 q1f4
def qr1 := q15m q171 qbq 7 1 q1f4
def qjm : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def quc := q1eq qjm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzi : qrb q171 q1ca 36 quc := q98 (by decide +kernel)
def qyv := qkq q171 q1ca qzy (q8d q1ca q15y) 0 qr1 quc qtz qsx q19n
def qqg (token : Nat) : Bool :=
  let s := q128 qbq 7 1 token
  !qcx qeo s.2.2.1 || q13d q171 q1ca qzy (q8d q1ca q15y) s ||
  q1rl 0 qr1 quc qtz 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qck : q113 0 64 qqg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8r : q113 64 64 qqg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5l : q113 128 64 qqg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4d : q113 192 64 qqg = true := by decide +kernel
theorem q4s : q113 0 256 qqg = true := (@qa6 0 128 128 qqg (@qa6 0 64 64 qqg qck q8r) (@qa6 128 64 64 qqg q5l q4d))
theorem qya : qhk q171 q1ca qzy (q8d q1ca q15y) qeo (q1rl 0 qr1 quc qtz 0) qbq 7 1 = true := q4s
theorem qsv : q113 0 0 qyv = true := rfl
theorem q101 : q1rq q15y := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) qz1) q1aj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxb : q1rn 1 q171 qbq q1ca 8 := by
  apply qs6 _ _ _ _ qzi _ _ _ (q96 (by decide) q152) q101 _ qya qsv
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q15y, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q148 : Nat := 0x279e79c0
abbrev q178 : Nat := q1sb &&& q148
abbrev qd8 : List Nat := qac q148 q1sf [1, 2, 3, 6, 7, 8, 11, 4]
def q1a5 : (Nat × Nat × List Nat × Nat × Nat) := (1, q148, qd8, 8, q178)
def q1fw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de71b59540f28c24e3511461081cb0d20944d705801a65d 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11z : q1rn 1 q148 qd8 q178 8 := by
  apply q5 q1fw qte
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q16f : Nat := 0x2b02baeb
abbrev q14b : Nat := q1sb &&& q16f
abbrev qcs : List Nat := qac q16f q1sf [0, 1, 2, 6, 7, 9, 11, 4]
def q172 : (Nat × Nat × List Nat × Nat × Nat) := (1, q16f, qcs, 8, q14b)
def q19l (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de71a5d65542c725319244d3d030e1410ca0087596c4602 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11c : q1rn 1 q16f qcs q14b 8 := by
  apply q5 q19l qyy
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q17d : Nat := 0x2baeb02b
abbrev q1ac : Nat := q1sb &&& q17d
abbrev qbl : List Nat := qac q17d q1sf [0, 2, 3, 6, 7, 9, 11, 4]
def q15h : (Nat × Nat × List Nat × Nat × Nat) := (1, q17d, qbl, 8, q1ac)
def q1du : List (Nat × Nat × List Nat × Nat × Nat) := [q1ku, q1pk]
def q10z : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 13, 19, 15, 5, 23, 29, 0, 0, 0, 0, 18, 1, 3, 21, 17, 24, 25, 27, 18, 18, 18, 18], rfl⟩
def qs9 : (Nat × Nat) := (0xd874321d0c074221d0905c22170185c32130a84c24130084c360f0183c320d088303000018000200, 18)
def qhg := qam qbl []
def qu4 : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x61 0x16342100077 4 2 11 2 1 2
def q1a4 : (Nat → Nat × Nat) := fun i => qqm 2 13 0x63442021dc i
def q13e := qij q17d 18 (qn8 qbl 0xf0003f8000018007900003c3f80001e00007 0xe115050088298904912841023001402008a3 18) 7 q1a4
def qre := q15m q17d qbl 7 1 q1a4
def qko : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qy7 := q1eq qko
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10d : qrb q17d q1ac 36 qy7 := q98 (by decide +kernel)
def qwz := qkq q17d q1ac q10z (q8d q1ac q1du) 3 qre qy7 qu4 qs9 q13e
def qsd (token : Nat) : Bool :=
  let s := q128 qbl 7 1 token
  !qcx qhg s.2.2.1 || q13d q17d q1ac q10z (q8d q1ac q1du) s ||
  q1rl 3 qre qy7 qu4 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qaz : q113 0 64 qsd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8p : q113 64 64 qsd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4m : q113 128 64 qsd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67 : q113 192 64 qsd = true := by decide +kernel
theorem q5m : q113 0 256 qsd = true := (@qa6 0 128 128 qsd (@qa6 0 64 64 qsd qaz q8p) (@qa6 128 64 64 qsd q4m q67))
theorem q116 : qhk q17d q1ac q10z (q8d q1ac q1du) qhg (q1rl 3 qre qy7 qu4 0) qbl 7 1 = true := q5m
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qru : q113 0 3 qwz = true := by decide +kernel
theorem qt0 : q113 0 3 qwz = true := qru
theorem qtp : q1rq q1du := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q166) q142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q125 : q1rn 1 q17d qbl q1ac 8 := by
  apply qs6 _ _ _ _ q10d _ _ _ (q96 (by decide) q131) qtp _ q116 qt0
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1du, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1c7 : Nat := 0x2baebac0
abbrev q1gd : Nat := q1sb &&& q1c7
abbrev qda : List Nat := qac q1c7 q1sf [1, 2, 3, 6, 7, 9, 11, 4]
def q19i : (Nat × Nat × List Nat × Nat × Nat) := (1, q1c7, qda, 8, q1gd)
def q1ds (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de71a59440e35364a1c84577452c43126031823d56c1240 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11n : q1rn 1 q1c7 qda q1gd 8 := by
  apply q5 q1ds qyy
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1bg : Nat := 0x33cc0cf3
abbrev q15k : Nat := q1sb &&& q1bg
abbrev qc7 : List Nat := qac q1bg q1sf [0, 1, 3, 6, 7, 10, 11, 4]
def q1ad : (Nat × Nat × List Nat × Nat × Nat) := (1, q1bg, qc7, 9, q15k)
def q17z : List (Nat × Nat × List Nat × Nat × Nat) := [q1l9, q1kz, q13y, q1c4, q197, q1pp]
def q119 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 7, 19, 22, 5, 11, 23, 28, 29, 0, 0, 18, 1, 4, 10, 24, 25, 18, 18, 18, 18, 18, 18], rfl⟩
def qpi : (Nat × Nat) := (0x321d0c074321c0c070241c05070081c0905c32160c05824160505808160c84c24130504c08130084c140b0c81c24070501c02070c81830060901814060081808050081432000c0002400020000200, 35)
def qi7 := qam qc7 []
def qyq : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0xe4400dc8000000000000d0e8c9c6430000088a0200000001d3001c10000000000610f938400000d100000000b215805 0x2ee205ec40466687f100f19a1d328b9e99831370ca6e2640c8c69958a929a1243344465084109001b1c0281c650518a481950d32826c5030ca093140b328298804d900931a10c401d26a364d0619a8b3293588267100c49b179352cc82558d48b148f32a146500c0d010150394004680231043ca0866420ac80118a8081b1b0bf8017d242f4485d8003f 10 4 12 6 1 4
def q14j : (Nat → Nat × Nat) := fun i => qqm 6 18 0x34270cd1c3348cca1c042700d9cc4074cd1d328740a1c0bf03104ac402a4d8a93529904a6352b1012640498d126292b101032a2a4d4b9342ccd4b3292cca0a0bb031041941059081640058a8194008d002036040fc0 i
def q1aq := qij q1bg 35 (qn8 qc7 0xfe0000001820040180fbe000000003ef000000001f3e03ff800000000ffc000000007f 0xf0c411830000000000186690a15042298b1596208c18124410810104490800104610e3 35) 8 q14j
def qt3 := q15m q1bg qc7 8 1 q14j
def qll (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de1406da0442c65541ca4503ce34c5d22484d67580c265c 6 i.val)
def q3c (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de1406da0442c65541ca4503ce34c5d22484d67580c265c 6 i.val)
def ql9 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfcc33f30c, 0), (0x400, 8), (0x880, 12), (0x40, 16), (0x10, 20), (0x22, 24), (0x1, 28)], [(0x40000, 8), (0x880000, 12), (0x400000, 16), (0x1000000, 20), (0x22000000, 24), (0x10000000, 28)])], qll, q3c)]
def qul := q1eq ql9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12m : qrb q1bg q15k 36 qul := q98 (by decide +kernel)
def qvd := qkq q1bg q15k q119 (q8d q15k q17z) 38 qt3 qul qyq qpi q1aq
def qoz (token : Nat) : Bool :=
  let s := q128 qc7 8 1 token
  !qcx qi7 s.2.2.1 || q13d q1bg q15k q119 (q8d q15k q17z) s ||
  q1rl 38 qt3 qul qyq 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qd5 : q113 0 64 qoz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8q : q113 64 64 qoz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64 : q113 128 64 qoz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q60 : q113 192 64 qoz = true := by decide +kernel
theorem q3t : q113 0 256 qoz = true := (@qa6 0 128 128 qoz (@qa6 0 64 64 qoz qd5 q8q) (@qa6 128 64 64 qoz q64 q60))
theorem qza : qhk q1bg q15k q119 (q8d q15k q17z) qi7 (q1rl 38 qt3 qul qyq 0) qc7 8 1 = true := q3t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt4 : q113 0 16 qvd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn4 : q113 16 16 qvd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmg : q113 32 6 qvd = true := by decide +kernel
theorem qmc : q113 0 38 qvd = true := (@qa6 0 16 22 qvd qt4 (@qa6 16 16 6 qvd qn4 qmg))
theorem qpv : q113 0 38 qvd = true := qmc
theorem q12h : q1rq q17z := qlv (qlv (qlv (qlv (qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q14e) q11b) qx9) quk) q1bl) q1ch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvn : q1rn 1 q1bg qc7 q15k 9 := by
  apply qs6 _ _ _ _ q12m _ _ _ (q96 (by decide) q1b2) q12h _ qza qpv
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q17z, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q14q : Nat := 0x3a03aeba
abbrev q18s : Nat := q1sb &&& q14q
abbrev qbz : List Nat := qac q14q q1sf [0, 1, 2, 7, 9, 10, 11, 4]
def q15b : (Nat × Nat × List Nat × Nat × Nat) := (1, q14q, qbz, 8, q18s)
def q1fg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de3da0d86c941711670a45515474b4d238c206342040647 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxm : q1rn 1 q14q qbz q18s 8 := by
  apply q5 q1fg q125
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q14v : Nat := 0xcf3cc0cc0
abbrev q137 : Nat := q1sb &&& q14v
abbrev qcd : List Nat := qac q14v q1sf [1, 3, 4, 6, 7, 10, 11, 5]
def q1bu : (Nat × Nat × List Nat × Nat × Nat) := (1, q14v, qcd, 9, q137)
def q132 : List (Nat × Nat × List Nat × Nat × Nat) := [q1d2, q197, q13h, q14w, q1ae, q1kr, q1gr, q1hm]
def q129 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 19, 22, 28, 11, 23, 29, 30, 6, 6, 6, 18, 24, 25, 10, 31, 34, 35, 18, 18, 18, 18, 18], rfl⟩
def qs0 : (Nat × Nat) := (0x11878441e0f878301e09078141e11874321d0c074441c0c870301c050702417110583e160c85824160505844130f84c32130904c14131182c140b0f81c32070901c14070c8183006090181406, 34)
def qe8 := qam qcd []
def q10r : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x238c5288304c00401000000000007c4f44003c1000e4d848005c400168800546a08002530008c800212000001009f100070cba80028600098800000484720d10002c8000a10002442a005 0x58068c98d148142801c65280ac0a1380e2601c59880accd1419428634532809ccd1301a34f4c67898c590183152f3405c668b4ca9501a250284726c858a50e2022c4040c527c0a0e3141602838c6868cd0c18e1a31d2603860ca09014150282863258ca49814120123ac6a6d8a4c99a1731e220503e4d86b148a31e1b2802a50074a00c6351666824c78349a0694008050118d01314879410b26a0c0a80814240bf3c17c402f4405d8003f 11 4 12 6 1 4
def q14n : (Nat → Nat × Nat) := fun i => qqm 6 18 0x3d325c4c965032640958aa534094cd2532a97102b334ac0d25940998d28334980d26028942fc09368f101fc40858a5f0287c2f80635458d1c62944c75a33444ca1831e44ca5202854c654028480492028442f409363e5009940358d4933426500a31e242ec0941065006935058d0402a058a42028040fc0 i
def q13o := qij q14v 34 (qn8 qcd 0xfc00000000e100300007be000000007cf0fc000003c0fe000000007ff000000003ff 0xe24318a0208000200444a31444848630c818944209846c2104c08044208810208511 34) 8 q14n
def qq8 := q15m q14v qcd 8 1 q14n
def qjl : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qts := q1eq qjl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzg : qrb q14v q137 36 qts := q98 (by decide +kernel)
def qtv := qkq q14v q137 q129 (q8d q137 q132) 53 qq8 qts q10r qs0 q13o
def qri (token : Nat) : Bool :=
  let s := q128 qcd 8 1 token
  !qcx qe8 s.2.2.1 || q13d q14v q137 q129 (q8d q137 q132) s ||
  q1rl 53 qq8 qts q10r 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qaw : q113 0 64 qri = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8o : q113 64 64 qri = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6p : q113 128 64 qri = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3s : q113 192 64 qri = true := by decide +kernel
theorem q4c : q113 0 256 qri = true := (@qa6 0 128 128 qri (@qa6 0 64 64 qri qaw q8o) (@qa6 128 64 64 qri q6p q3s))
theorem q11r : qhk q14v q137 q129 (q8d q137 q132) qe8 (q1rl 53 qq8 qts q10r 0) qcd 8 1 = true := q4c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqd : q113 0 16 qtv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn0 : q113 16 16 qtv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo5 : q113 32 16 qtv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo4 : q113 48 5 qtv = true := by decide +kernel
theorem qlk : q113 0 53 qtv = true := (@qa6 0 32 21 qtv (@qa6 0 16 16 qtv qqd qn0) (@qa6 32 16 5 qtv qo5 qo4))
theorem qqu : q113 0 53 qtv = true := qlk
theorem quq : q1rq q132 := qlv (qlv (qlv (qlv (qlv (qlv (qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q1do) q1e4) q176) qz0) qxr) qvr) q11b) qw0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10e : q1rn 1 q14v qcd q137 9 := by
  apply qs6 _ _ _ _ qzg _ _ _ (q96 (by decide) q1cv) quq _ q11r qqu
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q132, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q184 : Nat := 0xcf3cf3000
abbrev q1ak : Nat := q1sb &&& q184
abbrev qdp : List Nat := qac q184 q1sf [2, 3, 4, 6, 7, 10, 11, 5]
def q17g : (Nat × Nat × List Nat × Nat × Nat) := (1, q184, qdp, 9, q1ak)
def q1dw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8a38607de71d6da6585975544d23ce2ca2484111c634c1440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12d : q1rn 1 q184 qdp q1ak 9 := by
  apply q5 q1dw q10e
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q19a : Nat := 0xd40d75d40
abbrev q17j : Nat := q1sb &&& q19a
abbrev qba : List Nat := qac q19a q1sf [1, 2, 3, 6, 8, 10, 11, 5]
def q1fr : (Nat × Nat × List Nat × Nat × Nat) := (1, q19a, qba, 8, q17j)
def q1ea (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x85f75c6da7996208a33154ce41148f3545972471440c218100828b 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx4 : q1rn 1 q19a qba q17j 8 := by
  apply q5 q1ea qxb
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1bc : Nat := 0xd75d40035
abbrev q13q : Nat := q1sb &&& q1bc
abbrev qas : List Nat := qac q1bc q1sf [0, 3, 4, 6, 8, 10, 11, 5]
def q1bf : List (Nat × Nat × List Nat × Nat × Nat) := [q1fk, q1eh, q1h9, q1q1]
def q12k : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 22, 28, 5, 23, 29, 30, 0, 0, 0, 0, 0, 18, 24, 2, 20, 26, 4, 32, 34, 35, 18, 18, 18], rfl⟩
def qtd : (Nat × Nat) := (0x11878441e10078301e09078461d0d074441c0d070081c1185c44160a0580816118140805010143000090000400, 20)
def qfr := qam qas []
def qvc : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x2c3510048c0000004080000713440000002c85202 0x1131c398a0e6280c0d480280d900a33c20ca07032080703636080d0f936358d8c62a2d8a49037180d85035100a8101d403b400e9 9 4 12 5 1 4
def q17v : (Nat → Nat × Nat) := fun i => qqm 5 17 0xc7221da09360b14398d82c541629099e280dc26507032381b040d420541636101a0807421d20 i
def q1f5 := qij q1bc 20 (qn8 qas 0xf80000623801dc000000f800707c00003c00003f 0xe532084220415502288918006128040808200459 20) 7 q17v
def qql := q15m q1bc qas 7 1 q17v
def qiz : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q11h := q1eq qiz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwj : qrb q1bc q13q 36 q11h := q98 (by decide +kernel)
def q11a := qkq q1bc q13q q12k (q8d q13q q1bf) 18 qql q11h qvc qtd q1f5
def qqq (token : Nat) : Bool :=
  let s := q128 qas 7 1 token
  !qcx qfr s.2.2.1 || q13d q1bc q13q q12k (q8d q13q q1bf) s ||
  q1rl 18 qql q11h qvc 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qdu : q113 0 64 qqq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9f : q113 64 64 qqq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5p : q113 128 64 qqq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5x : q113 192 64 qqq = true := by decide +kernel
theorem q3k : q113 0 256 qqq = true := (@qa6 0 128 128 qqq (@qa6 0 64 64 qqq qdu q9f) (@qa6 128 64 64 qqq q5p q5x))
theorem qww : qhk q1bc q13q q12k (q8d q13q q1bf) qfr (q1rl 18 qql q11h qvc 0) qas 7 1 = true := q3k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsj : q113 0 16 q11a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmt : q113 16 2 q11a = true := by decide +kernel
theorem qkp : q113 0 18 q11a = true := (@qa6 0 16 2 q11a qsj qmt)
theorem qp0 : q113 0 18 q11a = true := qkp
theorem qx1 : q1rq q1bf := qlv (qlv (qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q16e) q1de) qv3) qz4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qux : q1rn 1 q1bc qas q13q 8 := by
  apply qs6 _ _ _ _ qwj _ _ _ (q96 (by decide) q14m) qx1 _ qww qp0
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1bf, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def q1e1 : Nat := 0xe79e40e40
abbrev q1f2 : Nat := q1sb &&& q1e1
abbrev qau : List Nat := qac q1e1 q1sf [1, 3, 4, 6, 9, 10, 11, 5]
def q16w : (Nat × Nat × List Nat × Nat × Nat) := (1, q1e1, qau, 8, q1f2)
def q18c (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28217de75c69b6585d65154d24503ce34c2071440c22ca049006 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11g : q1rn 1 q1e1 qau q1f2 8 := by
  apply q5 q18c qux
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1eu : Nat := 0xe80ebae80
abbrev q133 : Nat := q1sb &&& q1eu
abbrev qbu : List Nat := qac q1eu q1sf [1, 2, 3, 7, 9, 10, 11, 5]
def q1b1 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1eu, qbu, 8, q133)
def q18x (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x81e75c6da65851238c20b1a35d114711f4cd0ca0a259004902154f 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11s : q1rn 1 q1eu qbu q133 8 := by
  apply q5 q18x qte
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1b4 : Nat := 0x279e79e7
abbrev q1em : Nat := q1sb &&& q1b4
abbrev qd0 : List Nat := qac q1b4 q1sf [0, 1, 2, 3, 6, 7, 8, 11, 4]
def q13r : (Nat × Nat × List Nat × Nat × Nat) := (1, q1b4, qd0, 9, q1em)
def q15x : List (Nat × Nat × List Nat × Nat × Nat) := [q14a, q1a5]
def qy0 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 7, 13, 19, 5, 11, 23, 29, 0, 0, 18, 1, 2, 8, 14, 20, 17, 24, 25, 26, 18, 18], rfl⟩
def qpm : (Nat × Nat) := (0x0, 0)
def qez := qam qd0 []
def qw9 : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q1db : (Nat → Nat × Nat) := fun _ => (0,0)
def q1d3 := qij q1b4 0 (qn8 qd0 0x0 0x0 0) 8 q1db
def qpw := q15m q1b4 qd0 8 1 q1db
def qkd : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qx6 := q1eq qkd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10p : qrb q1b4 q1em 36 qx6 := q98 (by decide +kernel)
def qv1 := qkq q1b4 q1em qy0 (q8d q1em q15x) 0 qpw qx6 qw9 qpm q1d3
def qp8 (token : Nat) : Bool :=
  let s := q128 qd0 8 1 token
  !qcx qez s.2.2.1 || q13d q1b4 q1em qy0 (q8d q1em q15x) s ||
  q1rl 0 qpw qx6 qw9 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qdh : q113 0 64 qp8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9n : q113 64 64 qp8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5a : q113 128 64 qp8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q34 : q113 192 64 qp8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3a : q113 256 64 qp8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83 : q113 320 64 qp8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50 : q113 384 64 qp8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3y : q113 448 64 qp8 = true := by decide +kernel
theorem q4n : q113 0 512 qp8 = true := (@qa6 0 256 256 qp8 (@qa6 0 128 128 qp8 (@qa6 0 64 64 qp8 qdh q9n) (@qa6 128 64 64 qp8 q5a q34)) (@qa6 256 128 128 qp8 (@qa6 256 64 64 qp8 q3a q83) (@qa6 384 64 64 qp8 q50 q3y)))
theorem qtk : qhk q1b4 q1em qy0 (q8d q1em q15x) qez (q1rl 0 qpw qx6 qw9 0) qd0 8 1 = true := q4n
theorem qqw : q113 0 0 qv1 = true := rfl
theorem qvk : q1rq q15x := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q11z) qxb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12g : q1rn 1 q1b4 qd0 q1em 9 := by
  apply qs6 _ _ _ _ q10p _ _ _ (q96 (by decide) q19z) qvk _ qtk qqw
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q15x, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q14u : Nat := 0x2baebaeb
abbrev q16m : Nat := q1sb &&& q14u
abbrev qbr : List Nat := qac q14u q1sf [0, 1, 2, 3, 6, 7, 9, 11, 4]
def q1en : (Nat × Nat × List Nat × Nat × Nat) := (1, q14u, qbr, 9, q16m)
def q19v : List (Nat × Nat × List Nat × Nat × Nat) := [q15h, q19i]
def qzj : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 7, 13, 19, 15, 5, 11, 23, 29, 0, 18, 1, 3, 9, 21, 17, 24, 25, 27, 18, 18, 18], rfl⟩
def qr8 : (Nat × Nat) := (0x0, 0)
def qge := qam qbr []
def qxt : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q1ba : (Nat → Nat × Nat) := fun _ => (0,0)
def q1fe := qij q14u 0 (qn8 qbr 0x0 0x0 0) 8 q1ba
def qqs := q15m q14u qbr 8 1 q1ba
def qla : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qx0 := q1eq qla
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzl : qrb q14u q16m 36 qx0 := q98 (by decide +kernel)
def qwx := qkq q14u q16m qzj (q8d q16m q19v) 0 qqs qx0 qxt qr8 q1fe
def qov (token : Nat) : Bool :=
  let s := q128 qbr 8 1 token
  !qcx qge s.2.2.1 || q13d q14u q16m qzj (q8d q16m q19v) s ||
  q1rl 0 qqs qx0 qxt 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qd7 : q113 0 64 qov = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qae : q113 64 64 qov = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6i : q113 128 64 qov = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65 : q113 192 64 qov = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3e : q113 256 64 qov = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4k : q113 320 64 qov = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7m : q113 384 64 qov = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q70 : q113 448 64 qov = true := by decide +kernel
theorem q6s : q113 0 512 qov = true := (@qa6 0 256 256 qov (@qa6 0 128 128 qov (@qa6 0 64 64 qov qd7 qae) (@qa6 128 64 64 qov q6i q65)) (@qa6 256 128 128 qov (@qa6 256 64 64 qov q3e q4k) (@qa6 384 64 64 qov q7m q70)))
theorem qx5 : qhk q14u q16m qzj (q8d q16m q19v) qge (q1rl 0 qqs qx0 qxt 0) qbr 8 1 = true := q6s
theorem qsg : q113 0 0 qwx = true := rfl
theorem q12i : q1rq q19v := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q11n) q125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzw : q1rn 1 q14u qbr q16m 9 := by
  apply qs6 _ _ _ _ qzl _ _ _ (q96 (by decide) q1f9) q12i _ qx5 qsg
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q19v, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1dg : Nat := 0x33cf3cf3
abbrev q1ck : Nat := q1sb &&& q1dg
abbrev qcc : List Nat := qac q1dg q1sf [0, 1, 2, 3, 6, 7, 10, 11, 4]
def q165 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1dg, qcc, 10, q1ck)
def q1g7 : List (Nat × Nat × List Nat × Nat × Nat) := [q17p, q1ad, q1nk, q1hh, q1js]
def qxf : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 7, 13, 19, 16, 22, 5, 11, 23, 28, 18, 1, 4, 10, 17, 24, 25, 18, 18, 18, 18, 18], rfl⟩
def qsi : (Nat × Nat) := (0x321d0c074221d0c870301c05070081c0905c22170c85814160205832130904c141308840141002040320d00834300c09030220b0502c24070501c0207008180805008140200, 31)
def qhu := qam qcc []
def qzz : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0xc1b2009400826400000052003b0e01 0x12c40a6202ccd3326bb62a598ea404ab88090349e20318a54668801e2c9a918a8d8803334119447d32ec81d634699a1cca02050017b 8 3 12 4 1 3
def q13m : (Nat → Nat × Nat) := fun i => qqm 4 16 0x3341629831db3348034901e83281c402935462a433423282028117b0 i
def q1c5 := qij q1dg 31 (qn8 qcc 0x7f000000e180030c3ce380000038c380000060901fe00000003f80000000fc00000007 0x6c241400208102000c6582924120c0da48206400104048041020400108a0500108281f 31) 9 q13m
def qpt := q15m q1dg qcc 9 1 q13m
def qm9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de1406da0442c65541ca44c3ce3505d22484d67580c265c 6 i.val)
def q3l (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de1406da0442c65541ca44c3ce3505d22484d67580c265c 6 i.val)
def qj0 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfcc32e30c, 0), (0x1000, 4), (0x400, 8), (0x880, 12), (0x40, 16), (0x10, 20), (0x22, 24), (0x1, 28)], [(0x10000, 4), (0x40000, 8), (0x880000, 12), (0x400000, 16), (0x1000000, 20), (0x22000000, 24), (0x10000000, 28)])], qm9, q3l)]
def qui := q1eq qj0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q108 : qrb q1dg q1ck 36 qui := q98 (by decide +kernel)
def qu2 := qkq q1dg q1ck qxf (q8d q1ck q1g7) 14 qpt qui qzz qsi q1c5
def qq0 (token : Nat) : Bool :=
  let s := q128 qcc 9 1 token
  !qcx qhu s.2.2.1 || q13d q1dg q1ck qxf (q8d q1ck q1g7) s ||
  q1rl 14 qpt qui qzz 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qb8 : q113 0 64 qq0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8h : q113 64 64 qq0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q53 : q113 128 64 qq0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3r : q113 192 64 qq0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3h : q113 256 64 qq0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4l : q113 320 64 qq0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q51 : q113 384 64 qq0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7a : q113 448 64 qq0 = true := by decide +kernel
theorem q79 : q113 0 512 qq0 = true := (@qa6 0 256 256 qq0 (@qa6 0 128 128 qq0 (@qa6 0 64 64 qq0 qb8 q8h) (@qa6 128 64 64 qq0 q53 q3r)) (@qa6 256 128 128 qq0 (@qa6 256 64 64 qq0 q3h q4l) (@qa6 384 64 64 qq0 q51 q7a)))
theorem que : qhk q1dg q1ck qxf (q8d q1ck q1g7) qhu (q1rl 14 qpt qui qzz 0) qcc 9 1 = true := q79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtc : q113 0 14 qu2 = true := by decide +kernel
theorem qq2 : q113 0 14 qu2 = true := qtc
theorem qy4 : q1rq q1g7 := qlv (qlv (qlv (qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q1fb) q146) q14x) qvn) qu0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10h : q1rn 1 q1dg qcc q1ck 10 := by
  apply qs6 _ _ _ _ q108 _ _ _ (q96 (by decide) q1fo) qy4 _ que qq2
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1g7, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1d7 : Nat := 0x36db6db6
abbrev q147 : Nat := q1sb &&& q1d7
abbrev qc4 : List Nat := qac q1d7 q1sf [0, 1, 2, 3, 7, 8, 10, 11, 4]
def q1dl : (Nat × Nat × List Nat × Nat × Nat) := (1, q1d7, qc4, 9, q147)
def q16i (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de15b60210175549a71944f30e40d5c91945932c3008287 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzu : q1rn 1 q1d7 qc4 q147 9 := by
  apply q5 q16i q12g
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1bb : Nat := 0x37037df7
abbrev q1fl : Nat := q1sb &&& q1bb
abbrev qdi : List Nat := qac q1bb q1sf [0, 1, 2, 6, 7, 8, 10, 11, 4]
def q191 : List (Nat × Nat × List Nat × Nat × Nat) := [q1ex, q1aa]
def qvu : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 7, 13, 16, 5, 11, 28, 29, 0, 0, 1, 2, 8, 14, 4, 10, 17, 24, 25, 26, 1, 1], rfl⟩
def qsb : (Nat × Nat) := (0x0, 0)
def qgj := qam qdi []
def qwd : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q1cl : (Nat → Nat × Nat) := fun _ => (0,0)
def q151 := qij q1bb 0 (qn8 qdi 0x0 0x0 0) 8 q1cl
def qpj := q15m q1bb qdi 8 1 q1cl
def qm5 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qtr := q1eq qm5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q122 : qrb q1bb q1fl 36 qtr := q98 (by decide +kernel)
def qwy := qkq q1bb q1fl qvu (q8d q1fl q191) 0 qpj qtr qwd qsb q151
def qrw (token : Nat) : Bool :=
  let s := q128 qdi 8 1 token
  !qcx qgj s.2.2.1 || q13d q1bb q1fl qvu (q8d q1fl q191) s ||
  q1rl 0 qpj qtr qwd 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qax : q113 0 64 qrw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8k : q113 64 64 qrw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6d : q113 128 64 qrw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7n : q113 192 64 qrw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q80 : q113 256 64 qrw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q86 : q113 320 64 qrw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3j : q113 384 64 qrw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3m : q113 448 64 qrw = true := by decide +kernel
theorem q55 : q113 0 512 qrw = true := (@qa6 0 256 256 qrw (@qa6 0 128 128 qrw (@qa6 0 64 64 qrw qax q8k) (@qa6 128 64 64 qrw q6d q7n)) (@qa6 256 128 128 qrw (@qa6 256 64 64 qrw q80 q86) (@qa6 384 64 64 qrw q3j q3m)))
theorem qyr : qhk q1bb q1fl qvu (q8d q1fl q191) qgj (q1rl 0 qpj qtr qwd 0) qdi 8 1 = true := q55
theorem qqx : q113 0 0 qwy = true := rfl
theorem qy5 : q1rq q191 := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) qu7) qyt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu3 : q1rn 1 q1bb qdi q1fl 9 := by
  apply qs6 _ _ _ _ q122 _ _ _ (q96 (by decide) q138) qy5 _ qyr qqx
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q191, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1an : Nat := 0x37df7037
abbrev q17l : Nat := q1sb &&& q1an
abbrev qbh : List Nat := qac q1an q1sf [0, 2, 3, 6, 7, 8, 10, 11, 4]
def q1gc : (Nat × Nat × List Nat × Nat × Nat) := (1, q1an, qbh, 9, q17l)
def q162 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de1406c204454f2ca24844c1ce3505d21944d67580da65c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwo : q1rn 1 q1an qbh q17l 9 := by
  apply q5 q162 qu3
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1d8 : Nat := 0x3aebaeba
abbrev q1c6 : Nat := q1sb &&& q1d8
abbrev qds : List Nat := qac q1d8 q1sf [0, 1, 2, 3, 7, 9, 10, 11, 4]
def q1cu : (Nat × Nat × List Nat × Nat × Nat) := (1, q1d8, qds, 9, q1c6)
def q1ge (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de15a0d81017546d271944e3cc40d5c85465932c2240287 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvo : q1rn 1 q1d8 qds q1c6 9 := by
  apply q5 q1ge qzw
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1a9 : Nat := 0x3b03befb
abbrev q14p : Nat := q1sb &&& q1a9
abbrev qcu : List Nat := qac q1a9 q1sf [0, 1, 2, 6, 7, 9, 10, 11, 4]
def q17s : List (Nat × Nat × List Nat × Nat × Nat) := [q172, q15b]
def qvj : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 7, 13, 15, 16, 5, 11, 28, 29, 0, 1, 3, 9, 4, 10, 17, 24, 25, 27, 1, 1, 1], rfl⟩
def qp5 : (Nat × Nat) := (0x0, 0)
def qga := qam qcu []
def qwt : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q13x : (Nat → Nat × Nat) := fun _ => (0,0)
def q19u := qij q1a9 0 (qn8 qcu 0x0 0x0 0) 8 q13x
def qoy := q15m q1a9 qcu 8 1 q13x
def qid : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def quv := q1eq qid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwu : qrb q1a9 q14p 36 quv := q98 (by decide +kernel)
def q11o := qkq q1a9 q14p qvj (q8d q14p q17s) 0 qoy quv qwt qp5 q19u
def qrg (token : Nat) : Bool :=
  let s := q128 qcu 8 1 token
  !qcx qga s.2.2.1 || q13d q1a9 q14p qvj (q8d q14p q17s) s ||
  q1rl 0 qoy quv qwt 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qb7 : q113 0 64 qrg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9j : q113 64 64 qrg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7s : q113 128 64 qrg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3n : q113 192 64 qrg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7f : q113 256 64 qrg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5z : q113 320 64 qrg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4t : q113 384 64 qrg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4f : q113 448 64 qrg = true := by decide +kernel
theorem q5s : q113 0 512 qrg = true := (@qa6 0 256 256 qrg (@qa6 0 128 128 qrg (@qa6 0 64 64 qrg qb7 q9j) (@qa6 128 64 64 qrg q7s q3n)) (@qa6 256 128 128 qrg (@qa6 256 64 64 qrg q7f q5z) (@qa6 384 64 64 qrg q4t q4f)))
theorem q12e : qhk q1a9 q14p qvj (q8d q14p q17s) qga (q1rl 0 qoy quv qwt 0) qcu 8 1 = true := q5s
theorem qpx : q113 0 0 q11o = true := rfl
theorem q10y : q1rq q17s := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) qxm) q11c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qym : q1rn 1 q1a9 qcu q14p 9 := by
  apply qs6 _ _ _ _ qwu _ _ _ (q96 (by decide) q1a6) q10y _ q12e qpx
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q17s, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q19e : Nat := 0x3befb03b
abbrev q193 : Nat := q1sb &&& q19e
abbrev qcp : List Nat := qac q19e q1sf [0, 2, 3, 6, 7, 9, 10, 11, 4]
def q13n : (Nat × Nat × List Nat × Nat × Nat) := (1, q19e, qcp, 9, q193)
def q13j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de1400da04450e2ca24844c3c73505d25464d67586c265c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtm : q1rn 1 q19e qcp q193 9 := by
  apply q5 q13j qym
  · decide +kernel
  · decide +kernel
  · exact q8n (by decide +kernel)
def q1g8 : Nat := 0xcf3cf3cc0
abbrev q1ff : Nat := q1sb &&& q1g8
abbrev qby : List Nat := qac q1g8 q1sf [1, 2, 3, 4, 6, 7, 10, 11, 5]
def q19c : (Nat × Nat × List Nat × Nat × Nat) := (1, q1g8, qby, 10, q1ff)
def q18n : List (Nat × Nat × List Nat × Nat × Nat) := [q18q, q1co]
def qw6 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 12, 7, 13, 19, 16, 22, 28, 11, 23, 29, 30, 18, 24, 25, 10, 17, 31, 34, 35, 18, 18, 18, 18], rfl⟩
def qra : (Nat × Nat) := (0x0, 0)
def qf0 := qam qby []
def qzc : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q19b : (Nat → Nat × Nat) := fun _ => (0,0)
def q12z := qij q1g8 0 (qn8 qby 0x0 0x0 0) 9 q19b
def qqc := q15m q1g8 qby 9 1 q19b
def qjd : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q10k := q1eq qjd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyn : qrb q1g8 q1ff 36 q10k := q98 (by decide +kernel)
def qyd := qkq q1g8 q1ff qw6 (q8d q1ff q18n) 0 qqc q10k qzc qra q12z
def qrp (token : Nat) : Bool :=
  let s := q128 qby 9 1 token
  !qcx qf0 s.2.2.1 || q13d q1g8 q1ff qw6 (q8d q1ff q18n) s ||
  q1rl 0 qqc q10k qzc 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qb6 : q113 0 64 qrp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9r : q113 64 64 qrp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5i : q113 128 64 qrp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8a : q113 192 64 qrp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4q : q113 256 64 qrp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q76 : q113 320 64 qrp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4y : q113 384 64 qrp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3u : q113 448 64 qrp = true := by decide +kernel
theorem q7b : q113 0 512 qrp = true := (@qa6 0 256 256 qrp (@qa6 0 128 128 qrp (@qa6 0 64 64 qrp qb6 q9r) (@qa6 128 64 64 qrp q5i q8a)) (@qa6 256 128 128 qrp (@qa6 256 64 64 qrp q4q q76) (@qa6 384 64 64 qrp q4y q3u)))
theorem qw5 : qhk q1g8 q1ff qw6 (q8d q1ff q18n) qf0 (q1rl 0 qqc q10k qzc 0) qby 9 1 = true := q7b
theorem qs3 : q113 0 0 qyd = true := rfl
theorem qz8 : q1rq q18n := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) qvx) qzm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvq : q1rn 1 q1g8 qby q1ff 10 := by
  apply qs6 _ _ _ _ qyn _ _ _ (q96 (by decide) q14t) qz8 _ qw5 qs3
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q18n, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q153 : Nat := 0x37df7df7
abbrev q19f : Nat := q1sb &&& q153
abbrev qbi : List Nat := qac q153 q1sf [0, 1, 2, 3, 6, 7, 8, 10, 11, 4]
def q15w : (Nat × Nat × List Nat × Nat × Nat) := (1, q153, qbi, 11, q19f)
def q1g3 : List (Nat × Nat × List Nat × Nat × Nat) := [q165, q17p, q1ad, q13r, q1dl, q1gc, q1or, q1ag]
def qwl : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 7, 13, 19, 16, 22, 5, 11, 23, 28, 18, 1, 2, 8, 14, 20, 4, 10, 17, 24, 25, 26], rfl⟩
def qrh : (Nat × Nat) := (0xd074321d0c074221d0d070321c0c070141c02070021c0a05c22170a05814160205832130c04c28130904c0213088401c100504008100c8341c0d00834300c090301c0c0882c100b0c81c10070201c02070c01824060401822050101432000c0002400010000200, 46)
def qfy := qam qbi []
def qyl : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x1369480226f474b840000692ed620054a68ce0000164a249001046406 0xab162e958d18a1434038100a03454d02b94cbd931531cb31631958598a1434c40d00f34041930f31c4a561162838d30b3402cc70c62828d329f64b719339345d961334c3413090401a5385958080d026280e4d0104020efe03be90ef473bb10edc01bf 9 3 12 5 1 3
def q1az : (Nat → Nat × Nat) := fun i => qqm 5 17 0x6584b1450c72a699434c4cac398a1cc98f31c79a6381312c50a31c59a628101277e03bb04a71a560a76e09340b1408100237e0 i
def q15q := qij q153 46 (qn8 qbi 0xffc000000003c0c0000c0600fce0f000000000000000000001f0e0f0000000007039f003ff000000000003ff000000000003fe000000000007f 0xee01809088604040200804001860300200220a111150a2444110a090448802806030c0028600804104040311804001040201420003084480c23 46) 10 q1az
def qqa := q15m q153 qbi 10 1 q1az
def ql1 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de1406c20442c65481ca44c3ce3505d22544d67580da65c 6 i.val)
def q7d (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de1406c20442c65481ca44c3ce3505d22544d67580da65c 6 i.val)
def ql8 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfc822e208, 0), (0x1000, 4), (0x400, 8), (0x980, 12), (0x40, 16), (0x10, 20), (0x26, 24), (0x1, 28)], [(0x10000, 4), (0x40000, 8), (0x980000, 12), (0x400000, 16), (0x1000000, 20), (0x26000000, 24), (0x10000000, 28)])], ql1, q7d)]
def q10s := q1eq ql8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyf : qrb q153 q19f 36 q10s := q98 (by decide +kernel)
def q107 := qkq q153 q19f qwl (q8d q19f q1g3) 24 qqa q10s qyl qrh q15q
def qrf (token : Nat) : Bool :=
  let s := q128 qbi 10 1 token
  !qcx qfy s.2.2.1 || q13d q153 q19f qwl (q8d q19f q1g3) s ||
  q1rl 24 qqa q10s qyl 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbf : q113 0 64 qrf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qan : q113 64 64 qrf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q88 : q113 128 64 qrf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q62 : q113 192 64 qrf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7y : q113 256 64 qrf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41 : q113 320 64 qrf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5b : q113 384 64 qrf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q59 : q113 448 64 qrf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4h : q113 512 64 qrf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7l : q113 576 64 qrf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q43 : q113 640 64 qrf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5u : q113 704 64 qrf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3x : q113 768 64 qrf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q87 : q113 832 64 qrf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6w : q113 896 64 qrf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7o : q113 960 64 qrf = true := by decide +kernel
theorem q3q : q113 0 1024 qrf = true := (@qa6 0 512 512 qrf (@qa6 0 256 256 qrf (@qa6 0 128 128 qrf (@qa6 0 64 64 qrf qbf qan) (@qa6 128 64 64 qrf q88 q62)) (@qa6 256 128 128 qrf (@qa6 256 64 64 qrf q7y q41) (@qa6 384 64 64 qrf q5b q59))) (@qa6 512 256 256 qrf (@qa6 512 128 128 qrf (@qa6 512 64 64 qrf q4h q7l) (@qa6 640 64 64 qrf q43 q5u)) (@qa6 768 128 128 qrf (@qa6 768 64 64 qrf q3x q87) (@qa6 896 64 64 qrf q6w q7o))))
theorem qtg : qhk q153 q19f qwl (q8d q19f q1g3) qfy (q1rl 24 qqa q10s qyl 0) qbi 10 1 = true := q3q
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq7 : q113 0 16 q107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmx : q113 16 8 q107 = true := by decide +kernel
theorem qlf : q113 0 24 q107 = true := (@qa6 0 16 8 q107 qq7 qmx)
theorem qrs : q113 0 24 q107 = true := qlf
theorem qxk : q1rq q1g3 := qlv (qlv (qlv (qlv (qlv (qlv (qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) qth) q13f) qwo) qzu) q12g) qvn) qu0) q10h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10u : q1rn 1 q153 qbi q19f 11 := by
  apply qs6 _ _ _ _ qyf _ _ _ (q96 (by decide) q14s) qxk _ qtg qrs
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1g3, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q150 : Nat := 0x3befbefb
abbrev q1bj : Nat := q1sb &&& q150
abbrev qd9 : List Nat := qac q150 q1sf [0, 1, 2, 3, 6, 7, 9, 10, 11, 4]
def q135 : (Nat × Nat × List Nat × Nat × Nat) := (1, q150, qd9, 11, q1bj)
def q1eb : List (Nat × Nat × List Nat × Nat × Nat) := [q165, q17p, q1ad, q1en, q1cu, q13n, q177, q1kk, q139, q1kh]
def qu1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 7, 13, 19, 15, 16, 22, 5, 11, 23, 18, 1, 3, 9, 21, 4, 10, 17, 24, 25, 27, 18], rfl⟩
def qt5 : (Nat × Nat) := (0xd874321d0c074221d0d870321c0c070141c02070021c0a85c22170a85824160505808160c84c30130a84c24130084c221005040081000840220f0c834300d02034020d0c830300c09030220b0482c32070501c12070201c02070c01824060501812060881406050c8003000090000800018000200, 52)
def qeu := qam qd9 []
def qvy : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x824f8de8800782001ba800000001a1800000c894c800502001310004a200120a043e2000e900038264cb1942226000808001e2000708a400024431806 0x1998a131a02534042080780d139942731cbf8b18a5614314263344a6508e5611314213283ec5078ca2efb260c64c9269a59315320296344869880130e820166342ec98558a0bb15156283389a624d8b3261463622c50458d0798e0f31c2526a418a871951a95826c80358d0232002034132681d8d02b14099340f268164d85621089420cc84118a013140b93406c9804100e1dfc03be9877a6ceec61db801bf 11 4 12 6 1 4
def q14o : (Nat → Nat × Nat) := fun i => qqm 6 18 0x1901d634758a2531c9ccd2532894d31d958858a2132884131d62878ca1e04074efc03bb02560dc4d524d9462a5d9314628558d94640364d4e634458a8e31c3cca8e63434edc09340710849342650849341d9084936158a0464c058a02040046fc0 i
def q13k := qij q150 52 (qn8 qd9 0xffc0000000000f0300000600c00fcf07800000000000040000000000f83c1f0000000000380f3f003ff80000000000007ff80000000000007ff0000000000000ff 0xee00c033108301010044040080018303080a2048828200024142444088a6110212204501180c18002c3000804081010044040080010202002c30000c1098c03047 52) 10 q14o
def qpl := q15m q150 qd9 10 1 q14o
def ql0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de1400da0442c62541ca44c3ce3505d25484d67586c265c 6 i.val)
def q6t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8e28607de1400da0442c62541ca44c3ce3505d25484d67586c265c 6 i.val)
def qm2 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfc412e104, 0), (0x1000, 4), (0x400, 8), (0xa80, 12), (0x40, 16), (0x10, 20), (0x2a, 24), (0x1, 28)], [(0x10000, 4), (0x40000, 8), (0xa80000, 12), (0x400000, 16), (0x1000000, 20), (0x2a000000, 24), (0x10000000, 28)])], ql0, q6t)]
def qy2 := q1eq qm2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxd : qrb q150 q1bj 36 qy2 := q98 (by decide +kernel)
def qzd := qkq q150 q1bj qu1 (q8d q1bj q1eb) 43 qpl qy2 qvy qt5 q13k
def qps (token : Nat) : Bool :=
  let s := q128 qd9 10 1 token
  !qcx qeu s.2.2.1 || q13d q150 q1bj qu1 (q8d q1bj q1eb) s ||
  q1rl 43 qpl qy2 qvy 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qce : q113 0 64 qps = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa3 : q113 64 64 qps = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q47 : q113 128 64 qps = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6l : q113 192 64 qps = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3w : q113 256 64 qps = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q31 : q113 320 64 qps = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5v : q113 384 64 qps = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63 : q113 448 64 qps = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q78 : q113 512 64 qps = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5c : q113 576 64 qps = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q44 : q113 640 64 qps = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5y : q113 704 64 qps = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40 : q113 768 64 qps = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q82 : q113 832 64 qps = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3d : q113 896 64 qps = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4w : q113 960 64 qps = true := by decide +kernel
theorem q5g : q113 0 1024 qps = true := (@qa6 0 512 512 qps (@qa6 0 256 256 qps (@qa6 0 128 128 qps (@qa6 0 64 64 qps qce qa3) (@qa6 128 64 64 qps q47 q6l)) (@qa6 256 128 128 qps (@qa6 256 64 64 qps q3w q31) (@qa6 384 64 64 qps q5v q63))) (@qa6 512 256 256 qps (@qa6 512 128 128 qps (@qa6 512 64 64 qps q78 q5c) (@qa6 640 64 64 qps q44 q5y)) (@qa6 768 128 128 qps (@qa6 768 64 64 qps q40 q82) (@qa6 896 64 64 qps q3d q4w))))
theorem q123 : qhk q150 q1bj qu1 (q8d q1bj q1eb) qeu (q1rl 43 qpl qy2 qvy 0) qd9 10 1 = true := q5g
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqh : q113 0 16 qzd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo7 : q113 16 16 qzd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnd : q113 32 11 qzd = true := by decide +kernel
theorem qiv : q113 0 43 qzd = true := (@qa6 0 16 27 qzd qqh (@qa6 16 16 11 qzd qo7 qnd))
theorem qpp : q113 0 43 qzd = true := qiv
theorem q11v : q1rq q1eb := qlv (qlv (qlv (qlv (qlv (qlv (qlv (qlv (qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q1c8) qwv) q1dv) qyy) qtm) qvo) qzw) qvn) qu0) q10h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyj : q1rn 1 q150 qd9 q1bj 11 := by
  apply qs6 _ _ _ _ qxd _ _ _ (q96 (by decide) q1cj) q11v _ q123 qpp
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1eb, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1dx : Nat := 0xdf7df7dc0
abbrev q1aw : Nat := q1sb &&& q1dx
abbrev qar : List Nat := qac q1dx q1sf [1, 2, 3, 4, 6, 7, 8, 10, 11, 5]
def q1d4 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1dx, qar, 11, q1aw)
def q13l : List (Nat × Nat × List Nat × Nat × Nat) := [q18q, q1co, q1bu, q17g, q1bi, q1fr, q1ag, q1ed, q1oi, q1p4]
def q100 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 12, 7, 13, 19, 16, 22, 28, 11, 23, 29, 30, 18, 24, 25, 8, 14, 20, 26, 10, 17, 31, 32, 34], rfl⟩
def qt1 : (Nat × Nat) := (0x461e11078401e0f878321e0c078241e05078461d0f874341d0c874301d08874441c0f870341c0c870301c0507046170a05c24170885c44160a0582416050583e130c84c30130a04c2413118404410088401c1005040460d0f834320d07034300c09030220c07030460b1102c220b0402c44070f81c32070c01c10070c0182406050181006, 59)
def qec := qam qar []
def qxs : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0xa029f19d20009940000009459319219110000000008e38a48280008110007f20007c30007b10007a17557410007317127016b56a16460006135895625245024b54920004630004154013d33c13930003810003620003513142982812710002430000002220002111c51a219100000017200016112406c006 0x12d268926344831a630d3118081972584b7ac628d311408193258497ac24316310698880404302021010104080863284218e20807118c688a628441942001333aac89d2644d7b2262501292688e634bf1ac1f8130f64b07694c3949a5ca530e52806e6283731a1a98a6e929a749413849a9b18a8d0c5062628314a6193160c0c50549342e62c163100a5281463589219a510d32b18b058c4ca11ac488cd084098220342a4a6500d32406515294d294a09398a67c6991e32a8818f0f81003c0541001e9e1a60f01009d2804a6289d1ac0e813270698380402531a4d8d621c6383604c0700e1124d080c684494c1a0264700a080c823c31d1902046807a18024300401e31a0e0c705c0982c0401c1940a81321402030011181940b00405803834629191940b8074540224694d2149a8f98d0746523631d140264600aa10024206340e026081930340981601c0e31a068cd02c66824958114a0079900300b01402806026018040140980c6340500e0198d0212800e3280402c010042b58b25ac4d2b62094250098c6a48629931ac448cda0463c2604c0901b008078f877f783be3c1de998eecbc76e001bf 12 4 13 7 1 4
def q1eo : (Nat → Nat × Nat) := fun i => qqm 7 20 0x9323f7b23f4a03f7ac4b49a3f7ac4862c4831a3f31a4031440194401944118e4100e41026400263f1df8092c3d1de804a63b4a0b44a03949ab431a3731534314b5314341dd8062c304a631314301db8062c2e626816262c620814a62a4a0a94a0014a02731a8131a25314814a6944a62249a94320a031a1431a1e194941941c18e9431495194151941800e9500e160089502614026014ac0a4a00a326103200a31a0d19a0d02c0a19a0b0140a01b014a0021940231a0500e0502c0231a030080200f010df80 i
def q1d0 := qij q1dx 59 (qn8 qar 0x3fc000000000000007e07800001e000003f0f07c000000000000000000000000003e0f00f87f800000001e00f00fff000000000000001fff000000000000001fff000000000000001fff 0x3c30c22218c0cc04042048029054004102109024012044041088210888446145003006006003041111401802c0c38e00600a00d004000cc3002001000100400613200008008080200213 59) 10 q1eo
def qqi := q15m q1dx qar 10 1 q1eo
def qka (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8a38607de71d6da6585975544d228b3c81c641124e34c1440c2040 6 i.val)
def q7q (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1s7 0x8a38607de71d6da6585975544d228b3c81c641124e34c1440c2040 6 i.val)
def qlb : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0x3cf3c823f, 0), (0x410400000, 1), (0x800, 5), (0x1c0, 6), (0x400, 7)], [(0x820800000, 1), (0x10000, 5), (0x7000, 6), (0x20000, 7)])], qka, q7q)]
def qzr := q1eq qlb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvh : qrb q1dx q1aw 36 qzr := q98 (by decide +kernel)
def qtj := qkq q1dx q1aw q100 (q8d q1aw q13l) 79 qqi qzr qxs qt1 q1d0
def qs4 (token : Nat) : Bool :=
  let s := q128 qar 10 1 token
  !qcx qec s.2.2.1 || q13d q1dx q1aw q100 (q8d q1aw q13l) s ||
  q1rl 79 qqi qzr qxs 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcj : q113 0 64 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9e : q113 64 64 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q85 : q113 128 64 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7e : q113 192 64 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7t : q113 256 64 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7j : q113 320 64 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5h : q113 384 64 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5w : q113 448 64 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5e : q113 512 64 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4a : q113 576 64 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q54 : q113 640 64 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4z : q113 704 64 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6m : q113 768 64 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8b : q113 832 64 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q77 : q113 896 64 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6c : q113 960 64 qs4 = true := by decide +kernel
theorem q6z : q113 0 1024 qs4 = true := (@qa6 0 512 512 qs4 (@qa6 0 256 256 qs4 (@qa6 0 128 128 qs4 (@qa6 0 64 64 qs4 qcj q9e) (@qa6 128 64 64 qs4 q85 q7e)) (@qa6 256 128 128 qs4 (@qa6 256 64 64 qs4 q7t q7j) (@qa6 384 64 64 qs4 q5h q5w))) (@qa6 512 256 256 qs4 (@qa6 512 128 128 qs4 (@qa6 512 64 64 qs4 q5e q4a) (@qa6 640 64 64 qs4 q54 q4z)) (@qa6 768 128 128 qs4 (@qa6 768 64 64 qs4 q6m q8b) (@qa6 896 64 64 qs4 q77 q6c))))
theorem qzx : qhk q1dx q1aw q100 (q8d q1aw q13l) qec (q1rl 79 qqi qzr qxs 0) qar 10 1 = true := q6z
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr2 : q113 0 16 qtj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmz : q113 16 16 qtj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmu : q113 32 16 qtj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnn : q113 48 16 qtj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmp : q113 64 15 qtj = true := by decide +kernel
theorem qif : q113 0 79 qtj = true := (@qa6 0 32 47 qtj (@qa6 0 16 16 qtj qr2 qmz) (@qa6 32 16 31 qtj qmu (@qa6 48 16 15 qtj qnn qmp)))
theorem qpu : q113 0 79 qtj = true := qif
theorem qw1 : q1rq q13l := qlv (qlv (qlv (qlv (qlv (qlv (qlv (qlv (qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q14c) q1b7) q11l) qth) qx4) q12b) q12d) q10e) qvx) qzm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qty : q1rn 1 q1dx qar q1aw 11 := by
  apply qs6 _ _ _ _ qvh _ _ _ (q96 (by decide) q15i) qw1 _ qzx qpu
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q13l, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q14g : Nat := 0xefbefbec0
abbrev q1es : Nat := q1sb &&& q14g
abbrev qdl : List Nat := qac q14g q1sf [1, 2, 3, 4, 6, 7, 9, 10, 11, 5]
def q15s : (Nat × Nat × List Nat × Nat × Nat) := (1, q14g, qdl, 11, q1es)
def q19k : List (Nat × Nat × List Nat × Nat × Nat) := [q19c, q18q, q17g, q19i, q16w, q1b1, q139, q1oi]
def q105 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 12, 7, 13, 19, 15, 16, 22, 28, 11, 23, 29, 18, 24, 25, 9, 21, 27, 10, 17, 31, 33, 34, 35], rfl⟩
def qsq : (Nat × Nat) := (0x461e11078421e0f878321e0c078241e08878461d0f874361d0c874221d110703e1c0d870321c0c070141c1185c30170a85c24170885c44160a8582416050583e130c84c30130a84c2413110403e100884014101083c220f0483c440d0f834320d0c034320c0c030240c08830460b1102c220b0502c120b1101c3e070c81c14070481c44060c0182406050181206, 63)
def qgo := qam qdl []
def quf : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0xf54f23f02ee2ed1000e94e72000000e16df2000000de1000dd1d94d81000d62d33000000d03000000cf1000ce1000c95bfabe1000bd1000bc1000000ba2b64b33b21000b11af2ae1ad1ab2000aa1000000a91a54000a239e49d19949810009719439310009030008e20008c28938810008710008610008510000008417d77677247116e36d10006a36910006816715f85e15a45825355210005115010004d34a30004913fa3d23b23a13823350000003120002e30002b32a12730002612330002210002111e319518117100016100015111406b006 0x1109344298d10234c3d0d010e9344218d0ec3344198d0ea334400d00e60403f8d011125843bd60fc340390100fa3403c8cd10b258423d6106c583e0d00f0334388100fe6283e8ca0fef4c3ebd31032584018d0fc6283e0ca0f23283cbd30e00343d4960f0328378100ecf583ab160dc0403800a0e001c3998d0e4628388ca0de0343700a11956445c99114f6444a5010c9344118d0f634c3b8d00e8334368130d20283318a4ca628333130ca63434b130d064d3398d4c862935bd60d40343180a0c0c40303100c2f4e2fb138bd2582b0cd0b46282b8c70b46282b98a8b69362c98d8b03362b0c70b86282a8d00a833428a5049e9352418a88c6282724d0a2c5826a50096934218d009c9402725309ec5826a53094934200cd09694c2525007e34024316078340232530743342118a07c3281d8c70806282118a0806401f18a07662a2224d8866412098d87e6291e8cd87831e1d0c70a4c582825349894124a4d48e62a2298a0723401b3d3068c4c18a50050334138cd06cf5819b1004c3341824d068f5819b1005e93418250060c4c0b010062f4d17a5085c9361618a43c31e0c81082a04003807828040162500546280e8cd02604c0e0ca0240401518d0443340d8c702204c0300704ec4013b13048934122500200401080a0383280781000a0101098d050f4d1331084a94111a4d43a329110c74300420701004002a0200481a0400180403831c060100160340e0ca0140400f25003a6340d8ca01204c010040326340c00a02c62a0a0c741a0120a18d02431c0600a01601c090ca01e0280500401601c0818a41801d078044160100580701a634060ca01401c0a98d026329088c741c028048048060100280a00a01c0198d00e940030ca0080340100406f2591abd3864c4e16a500566351498a43e3340d0c782e04e0401300201e360efcc43be2e8ef4a63bb1c0edc001bf 12 4 13 8 1 4
def q18d : (Nat → Nat × Nat) := fun i => qqm 8 21 0x15646d93236bd91b5280db258877ac43a4d1b64b106f588362c4198d1b64b0f86347c7a63f98a1f1e98fa3287c1a636c961e1e98f2328781a036bd61d58b0ea3346d31a3718a1b8650dc01c7001a3700a1b8098da3bf007ac3180d18d898c864d6431ab2313194c68ca62964014318ef801e9cbec40606272fc9617877a006285449b2b18a168c6cac336563152b8c7158680a8334541dd803160e58b0a294d3962c26a531392989a941394a62525012926a72c58483151ca53118c50729363a3209d18a108c6c74640403149d18a0f866c7431e3a3151d8c70e8680723b70092c80bd60d9e9c02f583362019b13805e9a5cc4c304a11724d8b9280029402c31a8098d0a8c5202f4d2062613b10881282409402449a900c7480c684202a2019a00a5006cc68363281c1940d8c7804c6830028180270098a858c681263414194848ca04863a126290f0088780a024c68143280a00e058070280241204c014a0010ca0080380a0340231a0180400803c021bf00 i
def q12u := qij q14g 63 (qn8 qdl 0x3fc0000000000000007c0f8000007c000007e0f078000000000000000e0000000000003e03c01f07f8000000007801f00ffe0000000000000003fff0000000000000001fffc0000000000000007fff 0x3c3184221930318840c408800900d00040042090488054a4404208820a001084614a003081a00c003002511400b000c0c31c806003c011004000cc3000400100420040048048000000100804800c63 63) 10 q18d
def qt2 := q15m q14g qdl 10 1 q18d
def qke : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qtq := q1eq qke
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxi : qrb q14g q1es 36 qtq := q98 (by decide +kernel)
def qy3 := qkq q14g q1es q105 (q8d q1es q19k) 141 qt2 qtq quf qsq q12u
def qrx (token : Nat) : Bool :=
  let s := q128 qdl 10 1 token
  !qcx qgo s.2.2.1 || q13d q14g q1es q105 (q8d q1es q19k) s ||
  q1rl 141 qt2 qtq quf 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcw : q113 0 64 qrx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9i : q113 64 64 qrx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5n : q113 128 64 qrx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q36 : q113 192 64 qrx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2z : q113 256 64 qrx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q71 : q113 320 64 qrx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q45 : q113 384 64 qrx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6h : q113 448 64 qrx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6q : q113 512 64 qrx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q49 : q113 576 64 qrx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4j : q113 640 64 qrx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q48 : q113 704 64 qrx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q61 : q113 768 64 qrx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46 : q113 832 64 qrx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7g : q113 896 64 qrx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5j : q113 960 64 qrx = true := by decide +kernel
theorem q6b : q113 0 1024 qrx = true := (@qa6 0 512 512 qrx (@qa6 0 256 256 qrx (@qa6 0 128 128 qrx (@qa6 0 64 64 qrx qcw q9i) (@qa6 128 64 64 qrx q5n q36)) (@qa6 256 128 128 qrx (@qa6 256 64 64 qrx q2z q71) (@qa6 384 64 64 qrx q45 q6h))) (@qa6 512 256 256 qrx (@qa6 512 128 128 qrx (@qa6 512 64 64 qrx q6q q49) (@qa6 640 64 64 qrx q4j q48)) (@qa6 768 128 128 qrx (@qa6 768 64 64 qrx q61 q46) (@qa6 896 64 64 qrx q7g q5j))))
theorem qwa : qhk q14g q1es q105 (q8d q1es q19k) qgo (q1rl 141 qt2 qtq quf 0) qdl 10 1 = true := q6b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr4 : q113 0 16 qy3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qos : q113 16 16 qy3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmn : q113 32 16 qy3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnc : q113 48 16 qy3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmr : q113 64 16 qy3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo9 : q113 80 16 qy3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmj : q113 96 16 qy3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmb : q113 112 16 qy3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qkw : q113 128 13 qy3 = true := by decide +kernel
theorem qjs : q113 0 141 qy3 = true := (@qa6 0 64 77 qy3 (@qa6 0 32 32 qy3 (@qa6 0 16 16 qy3 qr4 qos) (@qa6 32 16 16 qy3 qmn qnc)) (@qa6 64 32 45 qy3 (@qa6 64 16 16 qy3 qmr qo9) (@qa6 96 16 29 qy3 qmj (@qa6 112 16 13 qy3 qmb qkw))))
theorem qro : q113 0 141 qy3 = true := qjs
theorem qtt : q1rq q19k := qlv (qlv (qlv (qlv (qlv (qlv (qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) q1b7) qwv) q11s) q11g) q11n) q12d) qzm) qvq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtf : q1rn 1 q14g qdl q1es 11 := by
  apply qs6 _ _ _ _ qxi _ _ _ (q96 (by decide) q181) qtt _ qwa qro
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q19k, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1dj : Nat := 0x3fffffff
abbrev q1fq : Nat := q1sb &&& q1dj
abbrev qch : List Nat := qac q1dj q1sf [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 4]
def q1ar : (Nat × Nat × List Nat × Nat × Nat) := (1, q1dj, qch, 12, q1fq)
def q13i : List (Nat × Nat × List Nat × Nat × Nat) := [q15w, q135]
def q11q : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 7, 13, 19, 15, 16, 22, 5, 11, 23, 18, 1, 2, 8, 14, 20, 3, 9, 21, 4, 10, 17], rfl⟩
def qpk : (Nat × Nat) := (0x0, 0)
def qe5 := qam qch []
def qz5 : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q1bw : (Nat → Nat × Nat) := fun _ => (0,0)
def q136 := qij q1dj 0 (qn8 qch 0x0 0x0 0) 11 q1bw
def qpq := q15m q1dj qch 11 1 q1bw
def qiy : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qwn := q1eq qiy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyg : qrb q1dj q1fq 36 qwn := q98 (by decide +kernel)
def qxe := qkq q1dj q1fq q11q (q8d q1fq q13i) 0 qpq qwn qz5 qpk q136
def qpa (token : Nat) : Bool :=
  let s := q128 qch 11 1 token
  !qcx qe5 s.2.2.1 || q13d q1dj q1fq q11q (q8d q1fq q13i) s ||
  q1rl 0 qpq qwn qz5 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcf : q113 0 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9m : q113 64 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4i : q113 128 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5k : q113 192 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4g : q113 256 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84 : q113 320 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7x : q113 384 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8c : q113 448 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3g : q113 512 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58 : q113 576 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7z : q113 640 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52 : q113 704 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3o : q113 768 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4b : q113 832 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5d : q113 896 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5t : q113 960 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2p : q113 1024 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1p : q113 1088 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1w : q113 1152 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1g : q113 1216 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo : q113 1280 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1z : q113 1344 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr : q113 1408 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1d : q113 1472 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2y : q113 1536 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20 : q113 1600 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2j : q113 1664 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx : q113 1728 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1o : q113 1792 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt : q113 1856 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11 : q113 1920 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qm : q113 1984 64 qpa = true := by decide +kernel
theorem q89 : q113 0 2048 qpa = true := (@qa6 0 1024 1024 qpa (@qa6 0 512 512 qpa (@qa6 0 256 256 qpa (@qa6 0 128 128 qpa (@qa6 0 64 64 qpa qcf q9m) (@qa6 128 64 64 qpa q4i q5k)) (@qa6 256 128 128 qpa (@qa6 256 64 64 qpa q4g q84) (@qa6 384 64 64 qpa q7x q8c))) (@qa6 512 256 256 qpa (@qa6 512 128 128 qpa (@qa6 512 64 64 qpa q3g q58) (@qa6 640 64 64 qpa q7z q52)) (@qa6 768 128 128 qpa (@qa6 768 64 64 qpa q3o q4b) (@qa6 896 64 64 qpa q5d q5t)))) (@qa6 1024 512 512 qpa (@qa6 1024 256 256 qpa (@qa6 1024 128 128 qpa (@qa6 1024 64 64 qpa q2p q1p) (@qa6 1152 64 64 qpa q1w q1g)) (@qa6 1280 128 128 qpa (@qa6 1280 64 64 qpa qo q1z) (@qa6 1408 64 64 qpa qr q1d))) (@qa6 1536 256 256 qpa (@qa6 1536 128 128 qpa (@qa6 1536 64 64 qpa q2y q20) (@qa6 1664 64 64 qpa q2j qx)) (@qa6 1792 128 128 qpa (@qa6 1792 64 64 qpa q1o qt) (@qa6 1920 64 64 qpa q11 qm)))))
theorem qv9 : qhk q1dj q1fq q11q (q8d q1fq q13i) qe5 (q1rl 0 qpq qwn qz5 0) qch 11 1 = true := q89
theorem qr0 : q113 0 0 qxe = true := rfl
theorem qyh : q1rq q13i := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) qyj) q10u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxh : q1rn 1 q1dj qch q1fq 12 := by
  apply qs6 _ _ _ _ qyg _ _ _ (q96 (by decide) q1bp) qyh _ qv9 qr0
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q13i, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q140 : Nat := 0xfffffffc0
abbrev q14d : Nat := q1sb &&& q140
abbrev qd4 : List Nat := qac q140 q1sf [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]
def q18b : (Nat × Nat × List Nat × Nat × Nat) := (1, q140, qd4, 12, q14d)
def q1cs : List (Nat × Nat × List Nat × Nat × Nat) := [q1d4, q15s]
def q10a : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 12, 7, 13, 19, 15, 16, 22, 28, 11, 23, 29, 18, 24, 25, 8, 14, 20, 26, 9, 21, 27, 10, 17], rfl⟩
def qt6 : (Nat × Nat) := (0x0, 0)
def qef := qam qd4 []
def qxy : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q161 : (Nat → Nat × Nat) := fun _ => (0,0)
def q1ep := qij q140 0 (qn8 qd4 0x0 0x0 0) 11 q161
def qso := q15m q140 qd4 11 1 q161
def qkm : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qvl := q1eq qkm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11w : qrb q140 q14d 36 qvl := q98 (by decide +kernel)
def qzk := qkq q140 q14d q10a (q8d q14d q1cs) 0 qso qvl qxy qt6 q1ep
def qqz (token : Nat) : Bool :=
  let s := q128 qd4 11 1 token
  !qcx qef s.2.2.1 || q13d q140 q14d q10a (q8d q14d q1cs) s ||
  q1rl 0 qso qvl qxy 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcv : q113 0 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9w : q113 64 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3z : q113 128 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30 : q113 192 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4o : q113 256 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3b : q113 320 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6g : q113 384 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q37 : q113 448 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6n : q113 512 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q56 : q113 576 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6f : q113 640 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q42 : q113 704 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q72 : q113 768 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4u : q113 832 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4r : q113 896 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6x : q113 960 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1j : q113 1024 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2k : q113 1088 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2r : q113 1152 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw : q113 1216 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2w : q113 1280 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2u : q113 1344 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs : q113 1408 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2i : q113 1472 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10 : q113 1536 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13 : q113 1600 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28 : q113 1664 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2v : q113 1728 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1c : q113 1792 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1n : q113 1856 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27 : q113 1920 64 qqz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1q : q113 1984 64 qqz = true := by decide +kernel
theorem q6j : q113 0 2048 qqz = true := (@qa6 0 1024 1024 qqz (@qa6 0 512 512 qqz (@qa6 0 256 256 qqz (@qa6 0 128 128 qqz (@qa6 0 64 64 qqz qcv q9w) (@qa6 128 64 64 qqz q3z q30)) (@qa6 256 128 128 qqz (@qa6 256 64 64 qqz q4o q3b) (@qa6 384 64 64 qqz q6g q37))) (@qa6 512 256 256 qqz (@qa6 512 128 128 qqz (@qa6 512 64 64 qqz q6n q56) (@qa6 640 64 64 qqz q6f q42)) (@qa6 768 128 128 qqz (@qa6 768 64 64 qqz q72 q4u) (@qa6 896 64 64 qqz q4r q6x)))) (@qa6 1024 512 512 qqz (@qa6 1024 256 256 qqz (@qa6 1024 128 128 qqz (@qa6 1024 64 64 qqz q1j q2k) (@qa6 1152 64 64 qqz q2r qw)) (@qa6 1280 128 128 qqz (@qa6 1280 64 64 qqz q2w q2u) (@qa6 1408 64 64 qqz qs q2i))) (@qa6 1536 256 256 qqz (@qa6 1536 128 128 qqz (@qa6 1536 64 64 qqz q10 q13) (@qa6 1664 64 64 qqz q28 q2v)) (@qa6 1792 128 128 qqz (@qa6 1792 64 64 qqz q1c q1n) (@qa6 1920 64 64 qqz q27 q1q)))))
theorem qy9 : qhk q140 q14d q10a (q8d q14d q1cs) qef (q1rl 0 qso qvl qxy 0) qd4 11 1 = true := q6j
theorem qpr : q113 0 0 qzk = true := rfl
theorem qv0 : q1rq q1cs := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) qtf) qty
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy8 : q1rn 1 q140 qd4 q14d 12 := by
  apply qs6 _ _ _ _ q11w _ _ _ (q96 (by decide) q18j) qv0 _ qy9 qpr
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1cs, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q163 : Nat := 0xfffffffff
abbrev q12p : Nat := q1sb &&& q163
abbrev qdr : List Nat := qac q163 q1sf [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]
def q1ev : List (Nat × Nat × List Nat × Nat × Nat) := [q1ar, q18b]
def q118 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 7, 13, 19, 15, 16, 22, 28, 5, 11, 18, 24, 1, 25, 2, 8, 14, 20, 26, 3, 9, 21], rfl⟩
def qpe : (Nat × Nat) := (0x0, 0)
def qfm := qam qdr []
def q121 : (Nat → Nat → Option (Nat × Nat)) :=
  qci 0x0 0x0 2 1 1 1 1 1
def q12v : (Nat → Nat × Nat) := fun _ => (0,0)
def q1ct := qij q163 0 (qn8 qdr 0x0 0x0 0) 12 q12v
def qr3 := q15m q163 qdr 12 1 q12v
def qit : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qvp := q1eq qit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quo : qrb q163 q12p 36 qvp := q98 (by decide +kernel)
def q11i := qkq q163 q12p q118 (q8d q12p q1ev) 0 qr3 qvp q121 qpe q1ct
def qox (token : Nat) : Bool :=
  let s := q128 qdr 12 1 token
  !qcx qfm s.2.2.1 || q13d q163 q12p q118 (q8d q12p q1ev) s ||
  q1rl 0 qr3 qvp q121 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qb4 : q113 0 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qaj : q113 64 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5q : q113 128 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4x : q113 192 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q68 : q113 256 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q81 : q113 320 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3f : q113 384 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q57 : q113 448 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6a : q113 512 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4v : q113 576 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q66 : q113 640 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6e : q113 704 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3i : q113 768 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35 : q113 832 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6y : q113 896 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6r : q113 960 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy : q113 1024 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2f : q113 1088 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1i : q113 1152 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qj : q113 1216 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv : q113 1280 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qi : q113 1344 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24 : q113 1408 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1s : q113 1472 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qh : q113 1536 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1t : q113 1600 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16 : q113 1664 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17 : q113 1728 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2s : q113 1792 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19 : q113 1856 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1v : q113 1920 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2o : q113 1984 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q22 : q113 2048 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1u : q113 2112 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qf : q113 2176 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq : q113 2240 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2c : q113 2304 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu : q113 2368 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2l : q113 2432 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2m : q113 2496 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23 : q113 2560 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2a : q113 2624 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql : q113 2688 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26 : q113 2752 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1e : q113 2816 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18 : q113 2880 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2q : q113 2944 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2d : q113 3008 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2b : q113 3072 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1x : q113 3136 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qk : q113 3200 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2h : q113 3264 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz : q113 3328 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2t : q113 3392 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1b : q113 3456 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12 : q113 3520 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1r : q113 3584 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14 : q113 3648 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qg : q113 3712 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1k : q113 3776 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29 : q113 3840 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp : q113 3904 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2e : q113 3968 64 qox = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2n : q113 4032 64 qox = true := by decide +kernel
theorem q7r : q113 0 4096 qox = true := (@qa6 0 2048 2048 qox (@qa6 0 1024 1024 qox (@qa6 0 512 512 qox (@qa6 0 256 256 qox (@qa6 0 128 128 qox (@qa6 0 64 64 qox qb4 qaj) (@qa6 128 64 64 qox q5q q4x)) (@qa6 256 128 128 qox (@qa6 256 64 64 qox q68 q81) (@qa6 384 64 64 qox q3f q57))) (@qa6 512 256 256 qox (@qa6 512 128 128 qox (@qa6 512 64 64 qox q6a q4v) (@qa6 640 64 64 qox q66 q6e)) (@qa6 768 128 128 qox (@qa6 768 64 64 qox q3i q35) (@qa6 896 64 64 qox q6y q6r)))) (@qa6 1024 512 512 qox (@qa6 1024 256 256 qox (@qa6 1024 128 128 qox (@qa6 1024 64 64 qox qy q2f) (@qa6 1152 64 64 qox q1i qj)) (@qa6 1280 128 128 qox (@qa6 1280 64 64 qox qv qi) (@qa6 1408 64 64 qox q24 q1s))) (@qa6 1536 256 256 qox (@qa6 1536 128 128 qox (@qa6 1536 64 64 qox qh q1t) (@qa6 1664 64 64 qox q16 q17)) (@qa6 1792 128 128 qox (@qa6 1792 64 64 qox q2s q19) (@qa6 1920 64 64 qox q1v q2o))))) (@qa6 2048 1024 1024 qox (@qa6 2048 512 512 qox (@qa6 2048 256 256 qox (@qa6 2048 128 128 qox (@qa6 2048 64 64 qox q22 q1u) (@qa6 2176 64 64 qox qf qq)) (@qa6 2304 128 128 qox (@qa6 2304 64 64 qox q2c qu) (@qa6 2432 64 64 qox q2l q2m))) (@qa6 2560 256 256 qox (@qa6 2560 128 128 qox (@qa6 2560 64 64 qox q23 q2a) (@qa6 2688 64 64 qox ql q26)) (@qa6 2816 128 128 qox (@qa6 2816 64 64 qox q1e q18) (@qa6 2944 64 64 qox q2q q2d)))) (@qa6 3072 512 512 qox (@qa6 3072 256 256 qox (@qa6 3072 128 128 qox (@qa6 3072 64 64 qox q2b q1x) (@qa6 3200 64 64 qox qk q2h)) (@qa6 3328 128 128 qox (@qa6 3328 64 64 qox qz q2t) (@qa6 3456 64 64 qox q1b q12))) (@qa6 3584 256 256 qox (@qa6 3584 128 128 qox (@qa6 3584 64 64 qox q1r q14) (@qa6 3712 64 64 qox qg q1k)) (@qa6 3840 128 128 qox (@qa6 3840 64 64 qox q29 qp) (@qa6 3968 64 64 qox q2e q2n))))))
theorem qus : qhk q163 q12p q118 (q8d q12p q1ev) qfm (q1rl 0 qr3 qvp q121 0) qdr 12 1 = true := q7r
theorem qp2 : q113 0 0 q11i = true := rfl
theorem qz9 : q1rq q1ev := qlv (qlv (show q1rq [] from fun _ h => False.elim (List.not_mem_nil h)) qy8) qxh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwb : q1rn 1 q163 qdr q12p 13 := by
  apply qs6 _ _ _ _ quo _ _ _ (q96 (by decide) q1f6) qz9 _ qus qp2
  · unfold q1r1; decide +kernel
  · unfold q1r1; decide +kernel
  · unfold qrd; decide +kernel
  · exact qio (by decide +kernel)
  · exact qb (by decide +kernel)
  · exact q1f (by decide +kernel)
  · decide +kernel
  · simp only [q1ev, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def qc5 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 6]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [17, 18]⟩, ⟨.and, [15, 19]⟩, ⟨.or, [8, 20]⟩, ⟨.or, [15, 17]⟩, ⟨.not, [21]⟩, ⟨.and, [22, 23]⟩], 24⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsz : PEqualNP.MetaComplexity.FanInTwo qc5 := by
  intro g hg
  simp only [qc5, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7w : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 qc5 := by
  have h : ∀ j : Fin qc5.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt qc5 j.val).inputs, i < 12 + j.val := by
    decide
  intro j hj
  exact h ⟨j, hj⟩
end PEqualNP.Outside.V_meta_124688__k13_aux
open PEqualNP.Outside.V_meta_124688__k13_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124688__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1892268257 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1892268257 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  constructor
  · refine ⟨qc5, qsz, q7w, by decide, by decide, ?_⟩
    decide +kernel
  · intro C hfan _ hnot hrep
    by_contra hlt
    have hle : C.size ≤ 12 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
    let raw : List (BitVec (6 * 6)) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
    let target : BitVec (6 * 6) := 0x70c9b8e1
    let stock : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820, 0xfc0000000]
    have checked : q1rn 1 (q192 (6 * 6)) stock target.toNat 13 :=
      qnp (by decide +kernel) (by decide +kernel) (by decide +kernel) qwb
    have root := qd (raw := raw.map BitVec.toNat) (by decide +kernel) checked
    exact qgn raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
      ⟨C, hfan, hnot, hle, hrep⟩
