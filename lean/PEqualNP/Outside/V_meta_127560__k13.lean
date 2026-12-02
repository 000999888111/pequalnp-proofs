import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127560__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 0xaa00aa
def w1 : Nat := 0x22ee22ee
def w2 : Nat := 0x5500ff00
def w3 : Nat := 0x6666eeee
def w4 : Nat := 0xaa00aa00
def w5 : Nat := 0xaaaa0000
def w6 : Nat := 0xaaaaaaaa
def w7 : Nat := 0xaaff0000
def w8 : Nat := 0xbbbb0000
def w9 : Nat := 0xcccccccc
def w10 : Nat := 0xf000f000
def w11 : Nat := 0xf0a0f000
def w12 : Nat := 0xf0a0f0a0
def w13 : Nat := 0xf0f0f0f0
def w14 : Nat := 0xff00ff00
def w15 : Nat := 0xff22ff22
def w16 : Nat := 0xff44ff44
def w17 : Nat := 0xffaa0000
def w18 : Nat := 0xffaaff00
def w19 : Nat := 0xffaaffaa
def w20 : Nat := 0xaaaaaaaaaa
def w21 : Nat := 0xaaaa0000aaaa
def w22 : Nat := 0xcccc0000cccc
def w23 : Nat := 0xf0a00000f0a0
def w24 : Nat := 0xfaf00000faf0
def w25 : Nat := 0xffaa0000ffaa
def w26 : Nat := 0x22002200aa00aa
def w27 : Nat := 0x5000f05050f0f0
def w28 : Nat := 0x5000f0f0f0f0f0
def w29 : Nat := 0x55000000550000
def w30 : Nat := 0x5500ff00000000
def w31 : Nat := 0x55ffff00000000
def w32 : Nat := 0x88008800880088
def w33 : Nat := 0x880088aaaaaaaa
def w34 : Nat := 0xa0000000a00000
def w35 : Nat := 0xa0000000f000f0
def w36 : Nat := 0xa00000f0f0f0f0
def w37 : Nat := 0xa000a000a000a0
def w38 : Nat := 0xa000a000f000f0
def w39 : Nat := 0xa000a0f0f0f0f0
def w40 : Nat := 0xa000f000a000f0
def w41 : Nat := 0xaa000000000000
def w42 : Nat := 0xaa000000aa0000
def w43 : Nat := 0xaa000000ff0000
def w44 : Nat := 0xaa0000aaaa0000
def w45 : Nat := 0xaa0000ffaaff00
def w46 : Nat := 0xaa00aa00000000
def w47 : Nat := 0xaa00aa000000aa
def w48 : Nat := 0xaa00aa00220022
def w49 : Nat := 0xaa00aa00aa00aa
def w50 : Nat := 0xaa00aa55aaffaa
def w51 : Nat := 0xaa00aa88aa88aa
def w52 : Nat := 0xaa00aaaaaa00aa
def w53 : Nat := 0xaa00aaaaaaaaaa
def w54 : Nat := 0xaa00aacceeccee
def w55 : Nat := 0xaa00aaff00ff00
def w56 : Nat := 0xaa00aaffaaffaa
def w57 : Nat := 0xaaaaaa00aa00aa
def w58 : Nat := 0xaaaaaa00aaaaaa
def w59 : Nat := 0xaaffaa00aaffaa
def w60 : Nat := 0xbb000000bb0000
def w61 : Nat := 0xcc00cc00cc00cc
def w62 : Nat := 0xcc00cc88cc88cc
def w63 : Nat := 0xcc00ccaaeeaaee
def w64 : Nat := 0xcc00ccffccffcc
def w65 : Nat := 0xcccccc00cccccc
def w66 : Nat := 0xee00ee00ee00ee
def w67 : Nat := 0xee00eeaaee00ee
def w68 : Nat := 0xee00eeeeeeeeee
def w69 : Nat := 0xf000f000f000f0
def w70 : Nat := 0xf000f0f0f0f0f0
def w71 : Nat := 0xfa00fa00fa00fa
def w72 : Nat := 0xfc00fc00fc00fc
def w73 : Nat := 0xff000000ff0000
def w74 : Nat := 0xff00ff00000000
def w75 : Nat := 0xff00ff00aa0000
def w76 : Nat := 0xff00ff00aa00aa
def w77 : Nat := 0xff00ff00cc00cc
def w78 : Nat := 0xff00ffff00ff00
def w79 : Nat := 0x404040404040404
def w80 : Nat := 0x50f0000050f0000
def w81 : Nat := 0x5ff000005ff0000
def w82 : Nat := 0x808080808080808
def w83 : Nat := 0xa000a000a000a00
def w84 : Nat := 0xa0a00000a0a0000
def w85 : Nat := 0xa0a0a0a0a0a0a0a
def w86 : Nat := 0xa0a0aaaaaaaaaaa
def w87 : Nat := 0xa0aaaaa0a0aaaaa
def w88 : Nat := 0xaaa00aa0aaa00aa
def w89 : Nat := 0xaaa0aaa0aaa0aaa
def w90 : Nat := 0xc0c00000c0c0000
def w91 : Nat := 0xc0c0c0c0c0c0c0c
def w92 : Nat := 0xc0ccccc0c0ccccc
def w93 : Nat := 0xccc0ccc0ccc0ccc
def w94 : Nat := 0xe0e0e0e0e0e0e0e
def w95 : Nat := 0xe0eeeee0e0eeeee
def w96 : Nat := 0xe4e0eee0e4e0eee
def w97 : Nat := 0xeee00ee0eee00ee
def w98 : Nat := 0xeee0eee0eee0eee
def w99 : Nat := 0xf000f000f000f00
def w100 : Nat := 0xf0a0f000f0a0f00
def w101 : Nat := 0xf0a0f00ffaaff00
def w102 : Nat := 0xf0f00000f0f0000
def w103 : Nat := 0xf5f00000f5f0000
def w104 : Nat := 0xf5f00000fff0000
def w105 : Nat := 0xf5f0000ffff0000
def w106 : Nat := 0xf5f0f00ffffff00
def w107 : Nat := 0xf5f0fff00000000
def w108 : Nat := 0x11001100ff00ff00
def w109 : Nat := 0x110033005500ff00
def w110 : Nat := 0x20e020e020e020e0
def w111 : Nat := 0x22002200aa00aa00
def w112 : Nat := 0x22002200ff00ff00
def w113 : Nat := 0x22220000aaaa0000
def w114 : Nat := 0x2222222222222222
def w115 : Nat := 0x22222222aaaaaaaa
def w116 : Nat := 0x22222222ff22ff22
def w117 : Nat := 0x2222aa222222aa22
def w118 : Nat := 0x2222aaaa2222aaaa
def w119 : Nat := 0x22aa000022aa0000
def w120 : Nat := 0x22aa22aa22aa22aa
def w121 : Nat := 0x22ee00eeaaee00ee
def w122 : Nat := 0x22ee22ee22ee22ee
def w123 : Nat := 0x22ff22ff22222222
def w124 : Nat := 0x2a2a2a2a2a2a2a2a
def w125 : Nat := 0x2e2e2e2e2e2e2e2e
def w126 : Nat := 0x2e2eaeae2e2eaeae
def w127 : Nat := 0x2e2eeeee2e2eeeee
def w128 : Nat := 0x2f2f22222f2f2222
def w129 : Nat := 0x3030303030303030
def w130 : Nat := 0x3030f0f03030f0f0
def w131 : Nat := 0x3300330033003300
def w132 : Nat := 0x33003300ff00ff00
def w133 : Nat := 0x3300ff003300ff00
def w134 : Nat := 0x3333000033330000
def w135 : Nat := 0x3333333300000000
def w136 : Nat := 0x33cc33cc33cc33cc
def w137 : Nat := 0x33ff000033ff0000
def w138 : Nat := 0x33ff33ff00000000
def w139 : Nat := 0x33ff33ff33003300
def w140 : Nat := 0x3b3b00003b3b0000
def w141 : Nat := 0x3c3c3c3c3c3c3c3c
def w142 : Nat := 0x3f003f003f003f00
def w143 : Nat := 0x3f3f00003f3f0000
def w144 : Nat := 0x3f3f0c0c3f3f0c0c
def w145 : Nat := 0x4040c0c0f0f0f0f0
def w146 : Nat := 0x40f040f040f040f0
def w147 : Nat := 0x44004400ff00ff00
def w148 : Nat := 0x4400cc004400cc00
def w149 : Nat := 0x4400cc00ff00ff00
def w150 : Nat := 0x4444444444444444
def w151 : Nat := 0x44444444cc44cc44
def w152 : Nat := 0x44444444ff44ff44
def w153 : Nat := 0x4444cccc4444cccc
def w154 : Nat := 0x4444ccccff44ffcc
def w155 : Nat := 0x4444eeeeeeeeeeee
def w156 : Nat := 0x44aaccaa44aaccaa
def w157 : Nat := 0x44cc44cc44cc44cc
def w158 : Nat := 0x44eeccee44eeccee
def w159 : Nat := 0x44eeeeee44eeeeee
def w160 : Nat := 0x44ff000044ff0000
def w161 : Nat := 0x4c4c0c0c4c4c0c0c
def w162 : Nat := 0x4c4c4c4c4c4c4c4c
def w163 : Nat := 0x4e4e4e4e4e4e4e4e
def w164 : Nat := 0x4ece4ece4ece4ece
def w165 : Nat := 0x4f4f44444f4f4444
def w166 : Nat := 0x5000500050005000
def w167 : Nat := 0x5000f0005000f000
def w168 : Nat := 0x5000f0005050f0f0
def w169 : Nat := 0x5000f000f000f000
def w170 : Nat := 0x5000f000f0f0f0f0
def w171 : Nat := 0x5000faaa5000faaa
def w172 : Nat := 0x5050505050505050
def w173 : Nat := 0x5050f0f000000000
def w174 : Nat := 0x5050f0f05050f0f0
def w175 : Nat := 0x5050f0f0f0f0f0f0
def w176 : Nat := 0x50aaf0aa50aaf0aa
def w177 : Nat := 0x50f0000050f00000
def w178 : Nat := 0x50f050f050f050f0
def w179 : Nat := 0x50f0f0f000f000f0
def w180 : Nat := 0x50f0f0f050f0f0f0
def w181 : Nat := 0x5500000055000000
def w182 : Nat := 0x5500550055005500
def w183 : Nat := 0x55005500dd00dd00
def w184 : Nat := 0x55005500ff00ff00
def w185 : Nat := 0x55005500ffaaff00
def w186 : Nat := 0x5500ff0000000000
def w187 : Nat := 0x5500ff000000ff00
def w188 : Nat := 0x5500ff0011003300
def w189 : Nat := 0x5500ff005500ff00
def w190 : Nat := 0x5500ff005544ffcc
def w191 : Nat := 0x5500ff00dd00ff00
def w192 : Nat := 0x5500ff00ddccffcc
def w193 : Nat := 0x5500ff00ff00ff00
def w194 : Nat := 0x5500ff00ffaaff00
def w195 : Nat := 0x5500ff00ffaaffaa
def w196 : Nat := 0x5500ff225500ff22
def w197 : Nat := 0x5500ffaaffaaffaa
def w198 : Nat := 0x5500ffff00000000
def w199 : Nat := 0x5544550055445500
def w200 : Nat := 0x5544ffcc5500ff00
def w201 : Nat := 0x5555000055550000
def w202 : Nat := 0x55550000ffff0000
def w203 : Nat := 0x5555555500000000
def w204 : Nat := 0x5555ffff00000000
def w205 : Nat := 0x5555ffff5500ff00
def w206 : Nat := 0x5555ffffaaaa0000
def w207 : Nat := 0x55aa55aa55aa55aa
def w208 : Nat := 0x55aa55aaffaaffaa
def w209 : Nat := 0x55aaff0055aaff00
def w210 : Nat := 0x55aaffaa5500ffaa
def w211 : Nat := 0x55aaffaa55aaffaa
def w212 : Nat := 0x55aaffaaffaaffaa
def w213 : Nat := 0x55cc55cc55cc55cc
def w214 : Nat := 0x55ccffcc55ccffcc
def w215 : Nat := 0x55dd00cc55dd00cc
def w216 : Nat := 0x55eeffee55eeffee
def w217 : Nat := 0x55f5ffff00f000f0
def w218 : Nat := 0x55ff000055ff0000
def w219 : Nat := 0x55ff55ff00000000
def w220 : Nat := 0x55ff55ff55005500
def w221 : Nat := 0x55ff55ffaa00aa00
def w222 : Nat := 0x55ffffff00000000
def w223 : Nat := 0x55ffffff5500ff00
def w224 : Nat := 0x5a5a5a5a5a5a5a5a
def w225 : Nat := 0x5af05af05af05af0
def w226 : Nat := 0x5afa5afa5afa5afa
def w227 : Nat := 0x5f000f005f000f00
def w228 : Nat := 0x5f005f005f005f00
def w229 : Nat := 0x5f00ff000f000f00
def w230 : Nat := 0x5f00ff00ff00ff00
def w231 : Nat := 0x5f0aff000f0a0f00
def w232 : Nat := 0x5f0affaaffaaffaa
def w233 : Nat := 0x5f5f00005f5f0000
def w234 : Nat := 0x5f5f0a0a5f5f0a0a
def w235 : Nat := 0x5faaffaa5faaffaa
def w236 : Nat := 0x5fff00005fff0000
def w237 : Nat := 0x6060e0e06060e0e0
def w238 : Nat := 0x6666eeee006600ee
def w239 : Nat := 0x6666eeee6666eeee
def w240 : Nat := 0x66ee66ee66ee66ee
def w241 : Nat := 0x66eeeeee00ee00ee
def w242 : Nat := 0x7000f0007000f000
def w243 : Nat := 0x7070f0f07070f0f0
def w244 : Nat := 0x70f070f070f070f0
def w245 : Nat := 0x72f272f272f272f2
def w246 : Nat := 0x7474f4f47474f4f4
def w247 : Nat := 0x7700770077007700
def w248 : Nat := 0x7700ff007700ff00
def w249 : Nat := 0x7722ff227722ff22
def w250 : Nat := 0x7777000077770000
def w251 : Nat := 0x7777ffff00000000
def w252 : Nat := 0x77aaffaa77aaffaa
def w253 : Nat := 0x77eeffee77eeffee
def w254 : Nat := 0x77ff000077ff0000
def w255 : Nat := 0x80800000f0f0f0f0
def w256 : Nat := 0x8080808080808080
def w257 : Nat := 0x8080c0c08080c0c0
def w258 : Nat := 0x80ccc0cc80ccc0cc
def w259 : Nat := 0x8484848484848484
def w260 : Nat := 0x88000000ff00ff00
def w261 : Nat := 0x8800880088008800
def w262 : Nat := 0x88008800aaaaaaaa
def w263 : Nat := 0x8844004488440044
def w264 : Nat := 0x8844884488448844
def w265 : Nat := 0x8888000088880000
def w266 : Nat := 0x88880000f8f8f0f0
def w267 : Nat := 0x88880000ff88ff00
def w268 : Nat := 0x8888888888888888
def w269 : Nat := 0x8888cccc8888cccc
def w270 : Nat := 0x88aa88aa00aa00aa
def w271 : Nat := 0x88cc00cc00cc00cc
def w272 : Nat := 0x88cc00cc88cc00cc
def w273 : Nat := 0x88cc00ccaaeeaaee
def w274 : Nat := 0x88cc00cccccccccc
def w275 : Nat := 0x88cc00ccddccffcc
def w276 : Nat := 0x88cc00ccffccffcc
def w277 : Nat := 0x88cc88cc00cc00cc
def w278 : Nat := 0x88cc88cc88cc88cc
def w279 : Nat := 0x88ee00ee88ee00ee
def w280 : Nat := 0x8a8a0a0a8a8a0a0a
def w281 : Nat := 0x8a8a8a8a8a8a8a8a
def w282 : Nat := 0x8c0c8c0c8c0c8c0c
def w283 : Nat := 0x8c8c0c0c8c8c0c0c
def w284 : Nat := 0x8c8c8c8c8c8c8c8c
def w285 : Nat := 0x8ccc0ccc8ccc0ccc
def w286 : Nat := 0x8e0e8e0e8e0e8e0e
def w287 : Nat := 0x8eee0eee8eee0eee
def w288 : Nat := 0xa0000000a0000000
def w289 : Nat := 0xa0000000f000f000
def w290 : Nat := 0xa0000000f0f0f0f0
def w291 : Nat := 0xa000a000a000a000
def w292 : Nat := 0xa000a000f000f000
def w293 : Nat := 0xa000aa00a000aa00
def w294 : Nat := 0xa000f000a000f000
def w295 : Nat := 0xa000f0f0a000f0f0
def w296 : Nat := 0xa000ff00a000ff00
def w297 : Nat := 0xa0a0000000000000
def w298 : Nat := 0xa0a0000050505050
def w299 : Nat := 0xa0a000005050f0f0
def w300 : Nat := 0xa0a00000a0a00000
def w301 : Nat := 0xa0a00000f000f000
def w302 : Nat := 0xa0a00000f0a0f000
def w303 : Nat := 0xa0a00000f0f0f0f0
def w304 : Nat := 0xa0a0a000a0a0a000
def w305 : Nat := 0xa0a0a0a000000000
def w306 : Nat := 0xa0a0a0a0a0a0a0a0
def w307 : Nat := 0xa0a0a0a0f000f000
def w308 : Nat := 0xa0a0a0a0f0f0f0f0
def w309 : Nat := 0xa0a0aaaaa0a0aaaa
def w310 : Nat := 0xa0a0f0f0a0a0f0f0
def w311 : Nat := 0xa0aaa0aaa0aaa0aa
def w312 : Nat := 0xa0f00000f0f0f0f0
def w313 : Nat := 0xa0f000f000f000f0
def w314 : Nat := 0xa0f000f05000f000
def w315 : Nat := 0xa0f000f0a0f000f0
def w316 : Nat := 0xa0f000f0f0f0f0f0
def w317 : Nat := 0xa0f0a0f0a0f0a0f0
def w318 : Nat := 0xa0f0f0f0a0f0f0f0
def w319 : Nat := 0xa2a2a2a2a2a2a2a2
def w320 : Nat := 0xa2a2aaaaa2a2aaaa
def w321 : Nat := 0xa8a8a8a8a8a8a8a8
def w322 : Nat := 0xaa00000000000000
def w323 : Nat := 0xaa000000aa000000
def w324 : Nat := 0xaa000000aaaa0000
def w325 : Nat := 0xaa000000faf0f0f0
def w326 : Nat := 0xaa000000ff000000
def w327 : Nat := 0xaa000000ff00ff00
def w328 : Nat := 0xaa00aa0000000000
def w329 : Nat := 0xaa00aa0022002200
def w330 : Nat := 0xaa00aa00aa00aa00
def w331 : Nat := 0xaa00aa00aa88aa88
def w332 : Nat := 0xaa00aa00aaaaaaaa
def w333 : Nat := 0xaa00aa00eecceecc
def w334 : Nat := 0xaa00aa00ff00ff00
def w335 : Nat := 0xaa00aaaaaa00aaaa
def w336 : Nat := 0xaa00ff00aa00ff00
def w337 : Nat := 0xaa0aaa0aaa0aaa0a
def w338 : Nat := 0xaa220000aa220000
def w339 : Nat := 0xaa22aa22aa22aa22
def w340 : Nat := 0xaa550000aa550000
def w341 : Nat := 0xaa88aa88aa00aa00
def w342 : Nat := 0xaa88aa88aa88aa88
def w343 : Nat := 0xaaaa000000000000
def w344 : Nat := 0xaaaa000000aa0000
def w345 : Nat := 0xaaaa00000a0a0000
def w346 : Nat := 0xaaaa000022220000
def w347 : Nat := 0xaaaa0000aa000000
def w348 : Nat := 0xaaaa0000aaaa0000
def w349 : Nat := 0xaaaa0000eeeecccc
def w350 : Nat := 0xaaaa0000faaaf000
def w351 : Nat := 0xaaaa0000ff00ff00
def w352 : Nat := 0xaaaa0000ffaaff00
def w353 : Nat := 0xaaaa0000ffff0000
def w354 : Nat := 0xaaaa00aa00aa00aa
def w355 : Nat := 0xaaaa00aaaaaa00aa
def w356 : Nat := 0xaaaaaaaa00000000
def w357 : Nat := 0xaaaaaaaa000000aa
def w358 : Nat := 0xaaaaaaaa00aa00aa
def w359 : Nat := 0xaaaaaaaa0a0a0a0a
def w360 : Nat := 0xaaaaaaaa0a0a0aaa
def w361 : Nat := 0xaaaaaaaa22222222
def w362 : Nat := 0xaaaaaaaaaa00aa00
def w363 : Nat := 0xaaaaaaaaaaaaaaaa
def w364 : Nat := 0xaaaaaaaafaaafaaa
def w365 : Nat := 0xaaaaaaaaff00ff00
def w366 : Nat := 0xaaaaaaaaffaaffaa
def w367 : Nat := 0xaaee00ccaaee00cc
def w368 : Nat := 0xaaee00ee00ee00ee
def w369 : Nat := 0xaaee00eeaaee00ee
def w370 : Nat := 0xaaeeaaeeaaeeaaee
def w371 : Nat := 0xaafa00f000f000f0
def w372 : Nat := 0xaaff000000000000
def w373 : Nat := 0xaaff0000aaaa0000
def w374 : Nat := 0xaaff0000aaff0000
def w375 : Nat := 0xaaff00ff00000000
def w376 : Nat := 0xaaff00ff5500ff00
def w377 : Nat := 0xaaff00ffaaaa0000
def w378 : Nat := 0xaaffaaaaaaffaaaa
def w379 : Nat := 0xaaffaaff00000000
def w380 : Nat := 0xaaffaaffaa00aa00
def w381 : Nat := 0xaaffaaffaaaaaaaa
def w382 : Nat := 0xaeae0c0caeae0c0c
def w383 : Nat := 0xaeaeaeaeaeaeaeae
def w384 : Nat := 0xaf000f00af000f00
def w385 : Nat := 0xaf000f00ff00ff00
def w386 : Nat := 0xaf00aa00af00aa00
def w387 : Nat := 0xaf00af00af00af00
def w388 : Nat := 0xaf0f0000af0f0000
def w389 : Nat := 0xaf0faa00af0faa00
def w390 : Nat := 0xafaf0000afaf0000
def w391 : Nat := 0xafafaaaaafafaaaa
def w392 : Nat := 0xb0003000b0003000
def w393 : Nat := 0xb030b030b030b030
def w394 : Nat := 0xb0b03030b0b03030
def w395 : Nat := 0xb0b0b0b0b0b0b0b0
def w396 : Nat := 0xb300f300b300f300
def w397 : Nat := 0xba30faf0ba30faf0
def w398 : Nat := 0xbabababababababa
def w399 : Nat := 0xbb000000bb000000
def w400 : Nat := 0xbb003300bb003300
def w401 : Nat := 0xbb00bb00bb00bb00
def w402 : Nat := 0xbb330000bb330000
def w403 : Nat := 0xbbbb0000bbbb0000
def w404 : Nat := 0xbbbb333300000000
def w405 : Nat := 0xbbbbbbbb00000000
def w406 : Nat := 0xbbbbbbbbbb00bb00
def w407 : Nat := 0xbf0fbb00bf0fbb00
def w408 : Nat := 0xbf3faa00bf3faa00
def w409 : Nat := 0xc000ff00c000ff00
def w410 : Nat := 0xc0c00000c0c00000
def w411 : Nat := 0xc0c0c0c0c0c0c0c0
def w412 : Nat := 0xc0c0ccccc0c0cccc
def w413 : Nat := 0xc0c0f0f0c0c0f0f0
def w414 : Nat := 0xc0ccc0ccc0ccc0cc
def w415 : Nat := 0xc4c44444c4c44444
def w416 : Nat := 0xc4c4c4c4c4c4c4c4
def w417 : Nat := 0xc4c4ccccc4c4cccc
def w418 : Nat := 0xc4ccc4ccc4ccc4cc
def w419 : Nat := 0xc8c8c8c8c8c8c8c8
def w420 : Nat := 0xcc00cc00cc00cc00
def w421 : Nat := 0xcc00cc00eeaaeeaa
def w422 : Nat := 0xcc00cc00ff00ff00
def w423 : Nat := 0xcc00ff00cc00ff00
def w424 : Nat := 0xcc0ccc0ccc0ccc0c
def w425 : Nat := 0xcc44cc4400440044
def w426 : Nat := 0xcc44cc4444444444
def w427 : Nat := 0xcc44cc44cc44cc44
def w428 : Nat := 0xcc44cc44cccccccc
def w429 : Nat := 0xcc44cc44cceeccee
def w430 : Nat := 0xcc44cc44eeeeeeee
def w431 : Nat := 0xcc44cccccc44cccc
def w432 : Nat := 0xcc4ccc4ccc4ccc4c
def w433 : Nat := 0xccc0ccc0ccc0ccc0
def w434 : Nat := 0xcccc0000cccc0000
def w435 : Nat := 0xcccccccc00000000
def w436 : Nat := 0xcccccccc0044cccc
def w437 : Nat := 0xcccccccc00cc00cc
def w438 : Nat := 0xcccccccc0c4c0c4c
def w439 : Nat := 0xcccccccc0c4c0ccc
def w440 : Nat := 0xcccccccc44444444
def w441 : Nat := 0xcccccccc4444cccc
def w442 : Nat := 0xcccccccc44cc44cc
def w443 : Nat := 0xcccccccc88cc00cc
def w444 : Nat := 0xcccccccccc44cc44
def w445 : Nat := 0xcccccccccccccccc
def w446 : Nat := 0xcccccccceeeeeeee
def w447 : Nat := 0xccccccccfcecfccc
def w448 : Nat := 0xccccccccffccffcc
def w449 : Nat := 0xccccccccffeeffcc
def w450 : Nat := 0xcccccceeeeeeeeee
def w451 : Nat := 0xcceecccccceecccc
def w452 : Nat := 0xcceeccee00aa00aa
def w453 : Nat := 0xcceeccee00ee00ee
def w454 : Nat := 0xcceeccee4444ccee
def w455 : Nat := 0xcceeccee44ee44ee
def w456 : Nat := 0xcceeccee44eeccee
def w457 : Nat := 0xcceecceeccccccee
def w458 : Nat := 0xcceecceecceeccee
def w459 : Nat := 0xcceecceeeeeeccee
def w460 : Nat := 0xcceecceeeeeeeeee
def w461 : Nat := 0xcceeeeeecceeccee
def w462 : Nat := 0xcceeeeeecceeeeee
def w463 : Nat := 0xccfcccfcccfcccfc
def w464 : Nat := 0xccffccff00000000
def w465 : Nat := 0xcece0a0acece0a0a
def w466 : Nat := 0xcececececececece
def w467 : Nat := 0xcececeeeeeeeeeee
def w468 : Nat := 0xceceeeeececeeeee
def w469 : Nat := 0xcf000f00cf000f00
def w470 : Nat := 0xcf00cf00cf00cf00
def w471 : Nat := 0xcfcccfcccfcccfcc
def w472 : Nat := 0xcfcf0000cfcf0000
def w473 : Nat := 0xcfcfcccccfcfcccc
def w474 : Nat := 0xd0d0d0d0d0d0d0d0
def w475 : Nat := 0xdcccfcccdcccfccc
def w476 : Nat := 0xdcdcdcdcdcdcdcdc
def w477 : Nat := 0xdcfcdcfcdcfcdcfc
def w478 : Nat := 0xdd005500dd005500
def w479 : Nat := 0xdd00dd0055005500
def w480 : Nat := 0xdd00dd00dd00dd00
def w481 : Nat := 0xdd00ff005500ff00
def w482 : Nat := 0xdd44dd44dd44dd44
def w483 : Nat := 0xdd44ff44dd44ff44
def w484 : Nat := 0xdd44ffccdd44ffcc
def w485 : Nat := 0xdd55cc00dd55cc00
def w486 : Nat := 0xddcc5500ddcc5500
def w487 : Nat := 0xddccddcc55cc55cc
def w488 : Nat := 0xddccddccddccddcc
def w489 : Nat := 0xddccddccffccffcc
def w490 : Nat := 0xddccffcc5500ff00
def w491 : Nat := 0xddccffcc5544ff44
def w492 : Nat := 0xddccffcc55ccffcc
def w493 : Nat := 0xddccffccddccffcc
def w494 : Nat := 0xddccffccffccffcc
def w495 : Nat := 0xdddd0000dddd0000
def w496 : Nat := 0xdddddddd00000000
def w497 : Nat := 0xdddddddddd00dd00
def w498 : Nat := 0xddeeddeeddeeddee
def w499 : Nat := 0xddeeffccddeeffcc
def w500 : Nat := 0xddeeffeeddeeffee
def w501 : Nat := 0xe0e0e0e0e0e0e0e0
def w502 : Nat := 0xe0e0eeeee0e0eeee
def w503 : Nat := 0xeaeaeaeaeaeaeaea
def w504 : Nat := 0xee00ee00ee00ee00
def w505 : Nat := 0xee00ee00eeeeeeee
def w506 : Nat := 0xee44eeeeee44eeee
def w507 : Nat := 0xeeaacc00eeaacc00
def w508 : Nat := 0xeeaaeeaaeeaaeeaa
def w509 : Nat := 0xeecceeccaa00aa00
def w510 : Nat := 0xeeee0000eeee0000
def w511 : Nat := 0xeeeeaaaaeeeeaaaa
def w512 : Nat := 0xeeeecc44eeeecc44
def w513 : Nat := 0xeeeeccccaaaa0000
def w514 : Nat := 0xeeeeeeee00000000
def w515 : Nat := 0xeeeeeeee00ee00ee
def w516 : Nat := 0xeeeeeeee4444eeee
def w517 : Nat := 0xeeeeeeeeee00ee00
def w518 : Nat := 0xeeeeeeeeeeeeeeee
def w519 : Nat := 0xf000f000f000f000
def w520 : Nat := 0xf000f000f0f0f0f0
def w521 : Nat := 0xf000ff00f000ff00
def w522 : Nat := 0xf040f0c0f040f0c0
def w523 : Nat := 0xf050f050f050f050
def w524 : Nat := 0xf050f0f0f000f000
def w525 : Nat := 0xf050f0f0f050f0f0
def w526 : Nat := 0xf080f000f080f000
def w527 : Nat := 0xf0a00000f0a00000
def w528 : Nat := 0xf0a00000f0f0f0f0
def w529 : Nat := 0xf0a0f00000000000
def w530 : Nat := 0xf0a0f0005000f000
def w531 : Nat := 0xf0a0f000f000f000
def w532 : Nat := 0xf0a0f000f0a0f000
def w533 : Nat := 0xf0a0f000f0f0f000
def w534 : Nat := 0xf0a0f000f0f0f0f0
def w535 : Nat := 0xf0a0f0a000000000
def w536 : Nat := 0xf0a0f0a05000f000
def w537 : Nat := 0xf0a0f0a05000f0a0
def w538 : Nat := 0xf0a0f0a0f000f000
def w539 : Nat := 0xf0a0f0a0f020f020
def w540 : Nat := 0xf0a0f0a0f0a0f0a0
def w541 : Nat := 0xf0a0f0f0f0a0f0f0
def w542 : Nat := 0xf0b0f0b0f000f000
def w543 : Nat := 0xf0e0f0e0f000f000
def w544 : Nat := 0xf0f00000f0f00000
def w545 : Nat := 0xf0f0f0f000000000
def w546 : Nat := 0xf0f0f0f0005000f0
def w547 : Nat := 0xf0f0f0f05000f000
def w548 : Nat := 0xf0f0f0f05000f0f0
def w549 : Nat := 0xf0f0f0f05050f0f0
def w550 : Nat := 0xf0f0f0f0f000f000
def w551 : Nat := 0xf0f0f0f0f050f050
def w552 : Nat := 0xf0f0f0f0f0f0f0f0
def w553 : Nat := 0xf0faf0faf0faf0fa
def w554 : Nat := 0xf222f222f222f222
def w555 : Nat := 0xf2f22222f2f22222
def w556 : Nat := 0xf2f2f2f2f2f2f2f2
def w557 : Nat := 0xf2f2fafaf2f2fafa
def w558 : Nat := 0xf300ff00f300ff00
def w559 : Nat := 0xf3f30000f3f30000
def w560 : Nat := 0xf3f3f0f0f3f3f0f0
def w561 : Nat := 0xf444fcccf444fccc
def w562 : Nat := 0xf4f44444f4f44444
def w563 : Nat := 0xf4f4f4f4f4f4f4f4
def w564 : Nat := 0xf4f4fcfcf4f4fcfc
def w565 : Nat := 0xf4fcf4fcf4fcf4fc
def w566 : Nat := 0xf500ff00f500ff00
def w567 : Nat := 0xf555fffff000f000
def w568 : Nat := 0xf5f0f5f0f5f0f5f0
def w569 : Nat := 0xf5f50000f5f50000
def w570 : Nat := 0xf5f5f0f0f5f5f0f0
def w571 : Nat := 0xf5f5fffff0f0f0f0
def w572 : Nat := 0xf5ff0000f5ff0000
def w573 : Nat := 0xf5fff0f0f5fff0f0
def w574 : Nat := 0xf888f000f888f000
def w575 : Nat := 0xf8f0f8f0f8f0f8f0
def w576 : Nat := 0xf8f8f8f8f8f8f8f8
def w577 : Nat := 0xfa00aa00fa00aa00
def w578 : Nat := 0xfa00fa00fa00fa00
def w579 : Nat := 0xfaaaf000f000f000
def w580 : Nat := 0xfaaaf000faaaf000
def w581 : Nat := 0xfaaafaaaaaaaaaaa
def w582 : Nat := 0xfaaafaaafaaafaaa
def w583 : Nat := 0xfaf00000faf00000
def w584 : Nat := 0xfaf0aa00faf0aa00
def w585 : Nat := 0xfaf0f0f0faf0f0f0
def w586 : Nat := 0xfaf0faf0faf0faf0
def w587 : Nat := 0xfaf0fff0faf0fff0
def w588 : Nat := 0xfafa0000fafa0000
def w589 : Nat := 0xfafaaaaafafaaaaa
def w590 : Nat := 0xfafaf0f0fafaf0f0
def w591 : Nat := 0xfafafafafafafafa
def w592 : Nat := 0xfb00fb00fb00fb00
def w593 : Nat := 0xfbf00000fbf00000
def w594 : Nat := 0xfbf0fbf0fbf0fbf0
def w595 : Nat := 0xfc00fc00fc00fc00
def w596 : Nat := 0xfcfc0000fcfc0000
def w597 : Nat := 0xfcfcccccfcfccccc
def w598 : Nat := 0xfcfcf0f0fcfcf0f0
def w599 : Nat := 0xfcfcfcfcfcfcfcfc
def w600 : Nat := 0xff000000ff000000
def w601 : Nat := 0xff00ff0000000000
def w602 : Nat := 0xff00ff000f000f00
def w603 : Nat := 0xff00ff0033003300
def w604 : Nat := 0xff00ff004400ff00
def w605 : Nat := 0xff00ff0055005500
def w606 : Nat := 0xff00ff005500ff00
def w607 : Nat := 0xff00ff00aa000000
def w608 : Nat := 0xff00ff00aa00aa00
def w609 : Nat := 0xff00ff00aaaaaaaa
def w610 : Nat := 0xff00ff00cc00cc00
def w611 : Nat := 0xff00ff00ff00ff00
def w612 : Nat := 0xff00ff00ffa0ff00
def w613 : Nat := 0xff00ff00ffaaff00
def w614 : Nat := 0xff00ff00ffaaffaa
def w615 : Nat := 0xff00ff00ffccffcc
def w616 : Nat := 0xff0affaaffaaffaa
def w617 : Nat := 0xff11ff1100000000
def w618 : Nat := 0xff22ff00ffaaff00
def w619 : Nat := 0xff22ff2200000000
def w620 : Nat := 0xff22ff2222222222
def w621 : Nat := 0xff22ff225500ff22
def w622 : Nat := 0xff22ff227722ff22
def w623 : Nat := 0xff22ff22ff22ff22
def w624 : Nat := 0xff22ff22ffaaffaa
def w625 : Nat := 0xff22ffaaff22ffaa
def w626 : Nat := 0xff330000ff330000
def w627 : Nat := 0xff33ff3300000000
def w628 : Nat := 0xff33ff33ff00ff00
def w629 : Nat := 0xff444444ff444444
def w630 : Nat := 0xff44ff44ff44ff44
def w631 : Nat := 0xff44ffccff44ffcc
def w632 : Nat := 0xff4cff0cff4cff0c
def w633 : Nat := 0xff550000ff550000
def w634 : Nat := 0xff55ff00ff55ff00
def w635 : Nat := 0xff55ff5500000000
def w636 : Nat := 0xff55ff5500aa00aa
def w637 : Nat := 0xff55ff55ff00ff00
def w638 : Nat := 0xff55ffff00000000
def w639 : Nat := 0xff55ffffff00ff00
def w640 : Nat := 0xff88ff00ff88ff00
def w641 : Nat := 0xff88ff88ff88ff88
def w642 : Nat := 0xffa0ff00fff0fff0
def w643 : Nat := 0xffa0ffa0ffa0ffa0
def w644 : Nat := 0xffa0fff0ffa0fff0
def w645 : Nat := 0xffaa000000000000
def w646 : Nat := 0xffaa0000aaaa0000
def w647 : Nat := 0xffaa0000ffaa0000
def w648 : Nat := 0xffaaaaaaffaaaaaa
def w649 : Nat := 0xffaaff0000000000
def w650 : Nat := 0xffaaff000f0a0f00
def w651 : Nat := 0xffaaff0055005500
def w652 : Nat := 0xffaaff005500ff00
def w653 : Nat := 0xffaaff00aaaa0000
def w654 : Nat := 0xffaaff00ff00ff00
def w655 : Nat := 0xffaaff00ffaaff00
def w656 : Nat := 0xffaaff00ffffff00
def w657 : Nat := 0xffaaffaa00000000
def w658 : Nat := 0xffaaffaa00aa00aa
def w659 : Nat := 0xffaaffaa5500ff00
def w660 : Nat := 0xffaaffaa5500ffaa
def w661 : Nat := 0xffaaffaaaaaaaaaa
def w662 : Nat := 0xffaaffaaff00ff00
def w663 : Nat := 0xffaaffaaff22ff22
def w664 : Nat := 0xffaaffaaffaaffaa
def w665 : Nat := 0xffbbffbbff00ff00
def w666 : Nat := 0xffc0ffc0ffc0ffc0
def w667 : Nat := 0xffccff00ffccff00
def w668 : Nat := 0xffccffcc00000000
def w669 : Nat := 0xffccffccff00ff00
def w670 : Nat := 0xffccffccffccffcc
def w671 : Nat := 0xffddffddff00ff00
def w672 : Nat := 0xffeeffeeff00ff00
def w673 : Nat := 0xfff0fff0fff0fff0
def w674 : Nat := 0xffff0000aaaa0000
def w675 : Nat := 0xffff0000ffff0000
def w676 : Nat := 0xfffff0a0ffff0000
def w677 : Nat := 0xffffff00ffffff00
def w678 : Nat := 0xffffffff00000000
def w679 : Nat := 0xffffffff00aa00aa
def w680 : Nat := 0xffffffff00ee00ee
def w681 : Nat := 0xffffffff5500ff00
def w682 : Nat := 0xffffffffaa00aa00
def w683 : Nat := 0xffffffffaaaa0000
def w684 : Nat := 0xffffffffaaaaaaaa
def w685 : Nat := 0xffffffffaaff0000
def w686 : Nat := 0xffffffffcc44cc44
def w687 : Nat := 0xffffffffcccccccc
def w688 : Nat := 0xfffffffff0a0f000
def w689 : Nat := 0xffffffffff00ff00
def w690 : Nat := 0xffffffffffaa0000

def s0_T : Nat := 16348879061405328098
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w363,w445,w552]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 4195730024608447034
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w363,w445,w552]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 5642533481369980494
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w363,w445,w552]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 10272304543006887566
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w363,w445,w552]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 15058015121189687544
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s4_s_0
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,5,6,7,12,14,15],[0,1,2,8,9,10,11,13])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,8,11,6,10,4,5,3,7,12,2,9,14,15,13]]
def s4_d_3 : List (List Nat) := [[w61,w131,w363,w552],[w72,w363,w445,w552],[w120,w445,w552,w611],[w124,w445,w552,w611],[w142,w363,w445,w552],[w311,w445,w552,w611],[w321,w445,w552,w611],[w337,w445,w552,w611],[w342,w445,w552,w611],[w363,w414,w552,w611],[w363,w424,w552,w611],[w363,w445,w552,w595],[w363,w445,w552,w666],[w363,w463,w552,w611],[w363,w471,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 15 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w61,w363,w445,w552,w611],[w69,w363,w445,w552,w611],[w91,w363,w445,w552,w611],[w99,w363,w445,w552,w611],[w129,w363,w445,w552,w611],[w131,w363,w445,w552,w611],[w363,w411,w445,w552,w611],[w363,w420,w445,w552,w611],[w363,w445,w519,w552,w611],[w363,w445,w552,w599,w611],[w363,w445,w552,w611,w670],[w363,w445,w552,w611,w673]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 15) (nx := s4_x_3) (decHints s4_P 22 [0x4b60153b4032b201,0x1b0ba09807]) s4_cfg (s4_l_3) s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 12 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w363,w445,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 12) (nx := s4_x_4) (decHints s4_P 14 [0xba1b41327859de0,0x6]) s4_cfg (s4_l_4) s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 9294445552970006780
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s5_B s3_B s3_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s5_s_0
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,5,6,7,15],[0,1,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := [[w363,w445,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x3e0]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 1 = s5_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 12898590535891091392
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,30,31),(1,4,6),(2,2,6),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s6_B s4_B s4_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s6_s_0
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[6,7,8,9,10,11,12,13,14,15,24,25,28,29,31],[0,1,2,3,4,5,16,17,18,19,20,21,22,23,26,27,30])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 (Nat.pow 2 17 - 1) 15 17 (Nat.pow 2 17) (mkRep 17 15) (Nat.pow 2 255 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_6 : List (List Nat) := [[w363,w445,w552,w611,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x22fe0]) s6_cfg (LevelN_nil true s6_T 5) rfl rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
theorem s6_n_6 : 1 = s6_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 3327647950551526958
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w363,w445,w552]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 1 = s7_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 15625477333024561368
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,6,7],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w363,w445,w552]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 1 = s8_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 15569181478675863568
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(17361641481138401520,3,[0,1,3],true),(18374966859414961920,3,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,11,12,14,15],[0,1,2,3,5,6,7,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,3,1]]
def s9_d_3 : List (List Nat) := [[w172,w363,w445,w611],[w363,w420,w445,w552]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w363,w445,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 4 [0x3210]) s9_cfg (s9_l_3) s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 1 = s9_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 1169264894822453306
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s10_s_0
  · exact s10_s_1
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,12],[0,2,6,7,8,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,1,3]]
def s10_d_3 : List (List Nat) := [[w49,w363,w445,w552],[w129,w363,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w363,w445,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 4 [0x3210]) s10_cfg (s10_l_3) s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 1 = s10_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 15635047628263839994
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s11_s_0
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,11,12,14,15],[0,2,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w363,w445,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0x0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 15634826901304512570
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (11574427654092267680,3,[1,3,4],true) := mkSlice (w := 5) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false),(281470681808895,5,[0,1,2,3],false),(11574427654092267680,3,[1,3,4],true),(57421771435671756,3,[0,2,4],false),(56294136361779,3,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s12_s_0
  · exact s12_s_1
  · exact s12_s_2
  · exact s12_s_3
  · exact s12_s_4
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(0,[]),(2,[]),(4,[]),(0,[(2,1,3)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,12,17,19,20,21,22,23,27,28,30,31],[0,2,6,7,8,9,10,11,13,14,15,16,18,24,25,26,29])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 6 6 (Nat.pow 2 17 - 1) 15 17 (Nat.pow 2 17) (mkRep 17 15) (Nat.pow 2 255 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,0,4,2,3,5,7,6]]
def s12_d_5 : List (List Nat) := [[w22,w363,w445,w552,w611],[w330,w363,w445,w552,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 14 [0x4400330e5000e2]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 2 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w363,w445,w552,w611,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 2) (nx := s12_x_5) (decHints s12_P 24 [0x421e11e3602e4002,0x5e11e3171e12e04]) s12_cfg (s12_l_5) s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
theorem s12_n_6 : 1 = s12_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 9289941884622110956
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s13_s_0
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,6,7,15],[0,1,4,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w363,w445,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x2e0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 1 = s13_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 11739374507333952234
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s14_s_0
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6,7,9,13,15],[0,2,4,8,10,11,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,9,11,6,7,4,5,3,8,12,2,10,14,15,13]]
def s14_d_3 : List (List Nat) := [[w69,w99,w363,w445],[w71,w363,w445,w552],[w93,w363,w552,w611],[w162,w363,w552,w611],[w228,w363,w445,w552],[w278,w363,w552,w611],[w317,w363,w445,w611],[w363,w419,w552,w611],[w363,w427,w552,w611],[w363,w433,w552,w611],[w363,w445,w523,w611],[w363,w445,w552,w578],[w363,w445,w552,w643],[w363,w445,w553,w611],[w363,w445,w568,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 15 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w49,w363,w445,w552,w611],[w69,w363,w445,w552,w611],[w85,w363,w445,w552,w611],[w99,w363,w445,w552,w611],[w172,w363,w445,w552,w611],[w182,w363,w445,w552,w611],[w306,w363,w445,w552,w611],[w330,w363,w445,w552,w611],[w363,w445,w519,w552,w611],[w363,w445,w552,w591,w611],[w363,w445,w552,w611,w664],[w363,w445,w552,w611,w673]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 22 [0x4b6053b401132b20,0x1b0ba09807]) s14_cfg (s14_l_3) s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 12 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w363,w445,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 12) (nx := s14_x_4) (decHints s14_P 16 [0x29e04139781b51e0,0x60ba]) s14_cfg (s14_l_4) s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 1 = s14_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 11673588347216915136
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s15_s_0
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[6,7,9,11,13,14,15,25,29,31],[0,1,2,3,4,5,8,10,12,16,17,18,19,20,21,22,23,24,26,27,28,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 (Nat.pow 2 22 - 1) 10 22 (Nat.pow 2 22) (mkRep 22 10) (Nat.pow 2 220 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_6 : List (List Nat) := [[w363,w445,w552,w611,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x1ffe0]) s15_cfg (LevelN_nil true s15_T 5) rfl rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 1 = s15_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 6124425994594833662
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s16_s_0
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4,5,6,7,10,12,14],[0,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w363,w445,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0x0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 16493559407081481444
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_2 : List (List Nat) := [[w363,w445,w552]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 1 = s17_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 3 := lowSearch s17_B s17_l_2 (by decide +kernel)

def s18_T : Nat := 9114861777597660798
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 (Nat.pow 2 2 - 1) 6 2 (Nat.pow 2 2) (mkRep 2 6) (Nat.pow 2 12 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,3,6,11,7,4,9,8,1,10,5,2,13,14,12]]
def s18_d_2 : List (List Nat) := [[w268,w518,w552],[w281,w445,w552],[w284,w363,w552],[w306,w445,w591],[w319,w445,w552],[w363,w395,w445],[w363,w411,w599],[w363,w416,w552],[w363,w445,w474],[w363,w445,w556],[w363,w445,w563],[w363,w466,w552],[w363,w476,w552],[w383,w445,w552],[w398,w445,w552]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 15 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w85,w363,w445,w552],[w91,w363,w445,w552],[w114,w363,w445,w552],[w129,w363,w445,w552],[w150,w363,w445,w552],[w172,w363,w445,w552],[w268,w363,w445,w552],[w306,w363,w445,w552],[w363,w411,w445,w552],[w363,w445,w518,w552],[w363,w445,w552,w591],[w363,w445,w552,w599]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 15) (nx := s18_x_2) (decHints s18_P 18 [0xb3ba982b7651b43,0x210210]) s18_cfg (s18_l_2) s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 12 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w363,w445,w552]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 12) (nx := s18_x_3) (decHints s18_P 12 [0x1837a09450b62]) s18_cfg (s18_l_3) s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 1 = s18_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 9080521306444955140
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (14757395258967641292,4,[0,2,3],true) := mkSlice (w := 2) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(14757395258967641292,4,[0,2,3],true),(1085102592571150095,3,[0,1,3],false),(18374966859414961920,5,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s19_s_0
  · exact s19_s_1
  · exact s19_s_2
  · exact s19_s_3
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[]),(3,[(1,0,2)]),(3,[(2,1,2)]),(3,[(2,1,0)]),(3,[(2,0,2)]),(3,[(0,1,2)]),(3,[(0,0,1)]),(3,[(2,2,0)]),(3,[(0,0,2)]),(3,[(1,0,2),(0,0,2)]),(3,[(2,2,0),(2,1,3)]),(3,[(2,0,2),(2,1,3)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,9,10,11,12,13,14],[0,1,3,4,5,6,7,8,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 15 15 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,15,16,17,4,18,19,21,3,20,22,23,6,24],[12,7,5,10,9,26,28,8,13,14,29,30,27,33,25,34],[11,32,31,36,35]]
def s19_d_2 : List (List Nat) := [[w91,w268,w578],[w150,w411,w578],[w259,w591,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 3 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w91,w268,w591,w611],[w91,w363,w445,w578],[w150,w411,w591,w611],[w150,w445,w552,w578],[w162,w445,w591,w611],[w224,w445,w591,w611],[w268,w445,w552,w578],[w306,w445,w578,w591],[w363,w411,w445,w578],[w363,w445,w552,w592]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 3) (nx := s19_x_2) (decHints s19_P 7 [0x4354433]) s19_cfg (s19_l_2) s19_n_2 rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 10 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w79,w363,w445,w552,w611],[w85,w150,w445,w552,w611],[w91,w172,w363,w445,w611],[w91,w268,w363,w552,w611],[w91,w363,w445,w591,w611],[w150,w363,w411,w552,w611],[w150,w445,w552,w591,w611],[w162,w363,w445,w552,w611],[w268,w445,w552,w591,w611],[w284,w363,w445,w552,w611],[w284,w363,w552,w611],[w306,w445,w591,w611],[w363,w383,w445,w552,w611],[w363,w411,w445,w591,w611],[w363,w416,w445,w552,w611],[w363,w416,w552,w611],[w363,w419,w445,w552,w611],[w363,w445,w503,w552,w611],[w363,w445,w552,w563,w611],[w363,w445,w552,w576,w611],[w363,w445,w552,w578],[w363,w445,w552,w578,w591]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 10) (nx := s19_x_3) (decHints s19_P 45 [0x51150430031224ba,0xb080db0e193087,0xeb0e02b5015b1b5b,0xa1b42b790]) s19_cfg (s19_l_3) s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 22 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w85,w363,w445,w552,w611],[w91,w363,w445,w552,w611],[w150,w363,w445,w552,w611],[w172,w363,w445,w552,w611],[w268,w363,w445,w552,w611],[w306,w363,w445,w552,w611],[w363,w411,w445,w552,w611],[w363,w445,w552,w591,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 22) (nx := s19_x_4) (decHints s19_P 154 [0xe6b600cfb00e21e0,0x31c06b6b10e0401,0xe2158271e7b2211,0xe3b132c100221e7b,0x3b20b3b3b490e201,0xe13c4b10e211613b,0xe08b15110110e8b0,0xb00e21e9b104c020,0xe11b220e0729b002,0x106c011ab100e5c0,0x221ecb0e211bb0b2,0xe10ab1092bcb0e1,0x8c66002327c8bb66,0x2e69c6]) s19_cfg (s19_l_4) s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 8 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w363,w445,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 8) (nx := s19_x_5) (decHints s19_P 16 [0x4291ea731b0b5228,0x5ea2]) s19_cfg (s19_l_5) s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 1 = s19_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 292175484069741582
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,10],[0,4,5,6,7,8,9,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w363,w445,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 9150891124380827390
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s21_B s18_B s18_L (by decide +kernel)
def s21_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s21_s_0
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14],[0,8,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 (Nat.pow 2 3 - 1) 13 3 (Nat.pow 2 3) (mkRep 3 13) (Nat.pow 2 39 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_5 : List (List Nat) := [[w363,w445,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0xcfe0]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 1 = s21_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 9150755953170056206
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (9838263505978427528,4,[2,3,4],true) := mkSlice (w := 3) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (14699973487531969536,4,[0,2,4],true) := mkSlice (w := 10) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (16557098929935,3,[0,1,3],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (18374686483949813760,5,[0,1,2],false) := mkSlice (w := 24) s22_B s18_B s18_L (by decide +kernel)
def s22_Z : List SliceD := [(18374966859414961920,7,[0,1,2,4],false),(18446462603027742720,6,[0,1,2,3],false),(9838263505978427528,4,[2,3,4],true),(23925738098196565,3,[1,2,4],false),(14355442858917939,3,[0,2,4],false),(14699973487531969536,4,[0,2,4],true),(16557098929935,3,[0,1,3],false),(18374686483949813760,5,[0,1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s22_s_0
  · exact s22_s_1
  · exact s22_s_2
  · exact s22_s_3
  · exact s22_s_4
  · exact s22_s_5
  · exact s22_s_6
  · exact s22_s_7
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(6,[]),(4,[]),(3,[]),(5,[]),(1,[]),(7,[(2,2,0)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(7,[(1,0,2)]),(0,[(2,1,2)]),(0,[(2,3,2)]),(0,[(0,2,3)]),(1,[(2,1,2)]),(1,[(2,0,2)]),(0,[(1,0,2),(0,3,4)]),(1,[(0,0,3)]),(0,[(0,0,2)]),(0,[(2,2,0)]),(0,[(2,1,0)]),(0,[(0,1,2)]),(0,[(2,0,2),(2,1,4)]),(0,[]),(0,[(0,0,3)]),(0,[(0,1,3)]),(0,[(0,0,1)]),(0,[(2,3,0)]),(1,[(0,0,2)]),(1,[(2,0,1)]),(1,[(0,0,3),(2,0,2)]),(0,[(2,2,0),(2,1,4)]),(1,[(0,0,3),(2,0,2),(1,1,5)]),(0,[(1,0,2),(0,0,2)]),(1,[(0,1,2)]),(1,[(2,0,2),(2,1,4)]),(1,[(2,0,2),(1,1,4)]),(0,[(2,1,0),(1,2,4)]),(1,[(0,0,3),(2,0,1)]),(1,[(1,0,1),(0,0,3)]),(1,[(0,0,2),(0,3,4)]),(1,[(2,1,0),(2,3,4)]),(1,[(1,1,2)]),(7,[(2,2,0),(2,1,3)]),(0,[(1,0,1)]),(1,[(0,0,3),(2,1,4)]),(1,[(0,0,1),(0,3,4)]),(1,[(2,0,1),(1,2,4),(0,0,3)]),(1,[(1,0,1),(0,0,1),(0,3,5)]),(1,[(2,1,0)]),(1,[(1,0,1)]),(1,[(0,0,1)]),(0,[(0,2,3),(2,3,2)]),(1,[(0,2,3)]),(0,[(2,3,2),(2,1,4)]),(0,[(0,2,3),(0,0,3)]),(1,[(2,1,0),(1,2,4)]),(1,[(2,0,1),(1,2,4)]),(1,[(1,0,1),(0,3,4)]),(0,[(2,1,2),(1,0,4)]),(0,[(1,0,2),(2,1,4)]),(0,[(0,1,3),(2,4,2)]),(0,[(2,3,2),(2,0,4)]),(0,[(0,2,3),(2,1,4)]),(0,[(0,1,2),(0,3,4)]),(0,[(0,1,3),(2,1,2)]),(0,[(0,1,3),(2,2,4)]),(0,[(0,1,3),(1,2,4)]),(0,[(0,1,2),(2,1,2)]),(0,[(2,1,2),(2,3,4)]),(0,[(0,1,2),(2,3,4)]),(0,[(2,0,2),(2,3,4)]),(0,[(0,0,2),(2,3,4)]),(1,[(1,1,2),(0,2,3)]),(0,[(0,0,3),(2,4,2)]),(1,[(0,2,3),(2,0,4)]),(0,[(2,0,2),(2,2,0)]),(0,[(2,3,0),(2,1,0)]),(0,[(1,0,2),(2,1,0)]),(0,[(1,0,2),(0,3,4),(2,1,0)]),(0,[(0,0,2),(1,0,2),(2,5,3)]),(7,[(2,1,0),(2,2,3)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,10,17,18,19,20,21,22,23,25,26,27,28,29,30],[0,4,5,6,7,8,9,11,12,13,14,15,16,24,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 81 81 (Nat.pow 2 15 - 1) 17 15 (Nat.pow 2 15) (mkRep 15 17) (Nat.pow 2 255 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3,4,6,5,7,9,8,87,16,88,81,89,90],[84,15,13,83,21,14,82,86,85,93,138,113,106,91,92,130],[142,145,17,18,11,94,124,153,96,95,110,97,100,98,109,160],[139,115,155,134,12,19,10,31,143,121,144,151,152,29,112,99],[103,101,102,161,108,120,107,147,114,136,135,133,20,125,117,116],[122,154,111,104,131,146,132,156,159,140,141,128,32,126,137,148],[105,185,184,27,22,39,118,127,119,35,158,129,149,30,150,157],[190,170,206,203,28,162,168,167,173,172,175,182,179,183,191,202],[214,251,23,42,37,123,38,40,219,34,164,209,41,207,268,208],[166,171,199,178,181,204,189,187,188,196,195,201,200,213,212,211],[235,236,237,240,176,169,33,26,25,24,47,46,58,59,44,45],[224,242,259,279,257,280,210,222,165,177,216,247,53,264,253,267],[51,269,254,270,241,197,252,261,248,217,218,180,198,215,205,193],[194,192,186,233,234,221,239,238,54,174,163,258,266,272,36,79],[78,80,75,74,76,77,73,72,220,225,260,278,262,281,255,256],[275,60,244,67,64,62,61,246,265,273,274,263,65,250,69,276],[277,223,245,226,71,227,232,231,229,230,228]]
def s22_d_3 : List (List Nat) := [[w85,w282,w586,w675],[w85,w397,w445,w675],[w94,w244,w330,w675],[w94,w261,w586,w675],[w94,w330,w445,w583],[w164,w445,w586,w675],[w226,w445,w586,w675],[w286,w330,w552,w675],[w330,w466,w552,w583],[w389,w466,w552,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 10 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w24,w85,w330,w445,w586],[w24,w291,w363,w445,w586],[w85,w130,w330,w445,w675],[w85,w157,w445,w586,w675],[w85,w178,w282,w330,w675],[w85,w178,w330,w477,w675],[w85,w178,w445,w586,w675],[w85,w218,w445,w586,w675],[w85,w259,w552,w611,w675],[w85,w282,w330,w552,w675],[w85,w330,w445,w552,w583],[w85,w330,w445,w583,w586],[w85,w330,w445,w598,w675],[w85,w389,w445,w552,w675],[w88,w363,w445,w544,w552],[w88,w391,w445,w552,w675],[w94,w102,w330,w445,w675],[w94,w178,w330,w445,w675],[w94,w261,w330,w552,w675],[w94,w330,w411,w552,w675],[w94,w330,w434,w552,w675],[w94,w330,w445,w544,w675],[w94,w330,w445,w586,w675],[w95,w330,w445,w552,w675],[w97,w363,w445,w552,w675],[w102,w330,w466,w552,w675],[w114,w330,w445,w552,w583],[w114,w330,w552,w565,w675],[w114,w389,w445,w552,w675],[w125,w330,w552,w675],[w126,w363,w552,w611,w675],[w127,w363,w552,w611,w675],[w130,w330,w518,w552,w675],[w130,w363,w563,w611,w675],[w143,w330,w518,w552,w675],[w150,w465,w552,w611,w675],[w163,w416,w552,w611,w675],[w164,w330,w445,w552,w675],[w178,w226,w330,w445,w675],[w178,w330,w445,w556,w675],[w178,w330,w466,w552,w675],[w218,w330,w466,w552,w675],[w224,w259,w552,w611,w675],[w224,w416,w552,w611,w675],[w225,w363,w445,w552,w675],[w225,w363,w445,w586,w675],[w226,w330,w445,w552,w675],[w236,w363,w445,w586,w675],[w240,w330,w552,w675],[w244,w330,w518,w552,w675],[w245,w330,w445,w552,w675],[w246,w363,w552,w611,w675],[w254,w330,w518,w552,w675],[w261,w518,w552,w586,w675],[w282,w330,w552,w591,w675],[w282,w363,w552,w586,w675],[w291,w363,w445,w583,w586],[w293,w363,w445,w544,w552],[w293,w445,w552,w591,w675],[w295,w330,w445,w591,w675],[w295,w363,w445,w586,w675],[w323,w363,w445,w544,w586],[w330,w418,w552,w591,w675],[w330,w445,w465,w552,w675],[w330,w445,w518,w552,w583],[w330,w445,w552,w555,w675],[w330,w445,w552,w557,w675],[w330,w445,w552,w583,w589],[w330,w445,w556,w586,w675],[w330,w445,w573,w591,w675],[w330,w466,w544,w552,w675],[w330,w466,w552,w569,w675],[w330,w466,w552,w586,w675],[w330,w468,w544,w552,w675],[w363,w393,w445,w586,w675],[w363,w397,w445,w552,w675],[w363,w401,w445,w552,w593],[w363,w407,w445,w552,w675],[w363,w408,w445,w552,w675],[w389,w445,w518,w552,w675],[w389,w445,w552,w591,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 10) (nx := s22_x_3) (decHints s22_P 55 [0x2b1b2ba2bcbbb4af,0x5bcd05b8b1b04b3b,0xacb02cd2e234b0db,0x2208b1b0a0231b00,0xb5af0584f2bf6f5b,0xbb6afcd3b307fd]) s22_cfg (s22_l_3) s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
set_option maxHeartbeats 0 in
theorem s22_n_4 : 81 = s22_d_4.length := by decide +kernel
def s22_d_5_0 : List (List Nat) := [[w24,w330,w363,w445,w552,w586],[w80,w330,w363,w445,w552,w675],[w81,w363,w445,w552,w578,w675],[w83,w178,w363,w445,w552,w675],[w83,w218,w363,w445,w552,w675],[w83,w330,w445,w552,w591,w675],[w85,w91,w268,w552,w611,w675],[w85,w91,w330,w445,w552,w675],[w85,w102,w330,w445,w552,w675],[w85,w130,w363,w445,w611,w675],[w85,w150,w411,w552,w611,w675],[w85,w150,w416,w552,w611,w675],[w85,w150,w434,w552,w611,w675],[w85,w153,w445,w552,w611,w675],[w85,w157,w330,w445,w552,w675],[w85,w162,w445,w552,w611,w675],[w85,w163,w445,w552,w611,w675],[w85,w172,w416,w552,w611,w675],[w85,w178,w330,w445,w552,w675],[w85,w178,w330,w445,w675],[w85,w201,w416,w552,w611,w675],[w85,w218,w330,w445,w552,w675],[w85,w224,w445,w552,w611,w675],[w85,w234,w445,w552,w611,w675],[w85,w284,w552,w611,w675],[w85,w330,w411,w445,w552,w675],[w85,w330,w416,w445,w552,w675],[w85,w330,w416,w552,w675],[w85,w330,w434,w445,w552,w675],[w85,w330,w445,w544,w552,w675],[w85,w330,w445,w552,w569,w675],[w85,w330,w445,w552,w586,w675],[w85,w330,w445,w586,w675],[w85,w330,w466,w552,w675],[w85,w336,w445,w552,w675],[w85,w363,w445,w598,w611,w675],[w85,w387,w445,w552,w675],[w85,w401,w445,w552,w675],[w87,w150,w445,w552,w611,w675],[w87,w330,w445,w544,w552,w675],[w87,w330,w445,w552,w675],[w88,w102,w363,w445,w552,w675],[w88,w363,w445,w552,w675],[w91,w114,w330,w552,w675],[w91,w118,w363,w552,w611,w675],[w91,w124,w363,w552,w611,w675],[w91,w125,w363,w552,w611,w675],[w91,w141,w363,w552,w611,w675],[w91,w144,w363,w552,w611,w675],[w91,w174,w363,w445,w611,w675],[w91,w281,w552,w611,w675],[w91,w363,w423,w552,w675],[w91,w363,w445,w590,w611,w675],[w91,w363,w470,w552,w675],[w92,w114,w363,w552,w611,w675],[w94,w102,w363,w445,w611,w675],[w94,w330,w445,w552,w675],[w94,w363,w411,w552,w611,w675],[w94,w363,w434,w552,w611,w675],[w94,w363,w445,w544,w611,w675],[w95,w363,w445,w552,w611,w675],[w102,w114,w330,w445,w552,w675],[w102,w178,w330,w363,w445,w675],[w102,w293,w363,w445,w552,w675],[w102,w330,w363,w445,w544,w552],[w102,w330,w363,w445,w586,w675],[w102,w330,w445,w518,w552,w675],[w102,w330,w445,w552,w591,w675],[w102,w363,w386,w445,w552,w675],[w102,w363,w389,w445,w552,w675],[w102,w363,w401,w445,w552,w675],[w102,w363,w416,w552,w611,w675],[w102,w363,w445,w504,w552,w675],[w102,w363,w445,w552,w578,w675],[w102,w363,w466,w552,w611,w675],[w114,w157,w330,w552,w675],[w114,w178,w330,w445,w552,w675],[w114,w218,w330,w445,w552,w675],[w114,w330,w445,w544,w552,w675],[w114,w330,w445,w552,w586,w675],[w118,w330,w445,w552,w675],[w124,w330,w445,w552,w675],[w125,w363,w411,w552,w611,w675],[w125,w363,w552,w611,w675],[w128,w363,w445,w552,w611,w675],[w130,w150,w363,w552,w611,w675],[w130,w330,w363,w445,w552,w675],[w130,w363,w518,w552,w611,w675],[w140,w363,w416,w552,w611,w675],[w141,w363,w552,w611,w675],[w143,w150,w363,w552,w611,w675],[w143,w330,w363,w445,w552,w675],[w143,w363,w518,w552,w611,w675],[w146,w363,w401,w445,w552,w675],[w157,w363,w445,w552,w586,w675],[w160,w363,w401,w445,w552,w675],[w165,w363,w445,w552,w611,w675],[w174,w330,w363,w445,w552,w675],[w177,w330,w363,w445,w552,w675],[w178,w282,w330,w363,w552,w675],[w178,w330,w363,w445,w544,w675],[w178,w330,w363,w477,w552,w675],[w178,w330,w445,w518,w552,w675],[w178,w330,w445,w552,w591,w675],[w178,w363,w445,w552,w586,w675],[w180,w330,w363,w445,w552,w675],[w218,w330,w445,w518,w552,w675],[w218,w330,w445,w552,w591,w675],[w218,w363,w445,w552,w586,w675],[w224,w445,w552,w611,w675],[w233,w330,w363,w445,w552,w675],[w236,w330,w363,w445,w552,w675],[w244,w330,w363,w445,w552,w675],[w254,w330,w363,w445,w552,w675],[w261,w330,w518,w552,w675],[w261,w363,w445,w552,w586,w675],[w280,w445,w552,w611,w675],[w282,w330,w363,w552,w675],[w283,w363,w552,w611,w675],[w291,w330,w445,w552,w591,w675],[w291,w363,w445,w552,w586,w675],[w291,w363,w445,w586,w675],[w293,w363,w445,w552,w675],[w295,w330,w363,w445,w552,w675],[w296,w363,w445,w552,w675],[w309,w363,w445,w544,w552,w611],[w309,w445,w518,w552,w611,w675],[w309,w445,w552,w591,w611,w675],[w319,w330,w445,w552,w675],[w320,w445,w552,w611,w675],[w323,w330,w363,w445,w544,w552],[w323,w330,w445,w552,w591,w675],[w323,w363,w445,w552,w586,w675],[w330,w348,w363,w445,w544,w552],[w330,w363,w388,w445,w552,w675],[w330,w363,w389,w445,w552,w675],[w330,w363,w393,w445,w552,w675],[w330,w363,w402,w445,w552,w675],[w330,w363,w416,w552,w675],[w330,w363,w418,w552,w675],[w330,w363,w445,w544,w586,w675],[w330,w363,w445,w552,w559,w675],[w330,w363,w445,w552,w565,w675],[w330,w363,w445,w552,w569,w675],[w330,w363,w445,w552,w572,w675],[w330,w363,w445,w552,w573,w675],[w330,w363,w445,w552,w575,w675],[w330,w363,w445,w552,w583],[w330,w363,w445,w552,w583,w586],[w330,w363,w445,w552,w583,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : LevelN true s22_T 5 s22_d_5_0 := levelStep_fast (nl := 81) (nx := s22_x_4) (decHints s22_P 516 [0x321f6b5882b5bb6b,0x1c2e07af4dd0a2f2,0x41f3031f08b023ac,0xf33bbc31f5b03b2f,0x3a33d2f3a4b0edc2,0x3bbc01b51f3dbcb,0xd331e00e33e03b0e,0xc710f800f8beb03f,0x35b4e320f2ca377c,0xd30e02e32b3c1b3a,0xeb2202e30010fcdc,0x3061f300332e00e3,0xc3dc55330030e00e,0xe2fc028afec22e3e,0xbe022002071f2200,0xf17f0d0230f4e022,0x50f040f001d1e027,0xd70f060f0e01d2d,0x81f070f60fe2f1d0,0x24d220fbfb5223d,0xb2f2f2255d80f0d2,0x3f201c3430552429,0x20a0f091f290f220,0x227713f7200a1f2,0xc0f2000e394fb0f2,0xe20e02000e3200e3,0xf33b1f00fc202200,0x2f38b0c2302c1fd0,0x6d2d1f20029b0c3e,0xf25b07d724406d33,0xf02440201e82437,0xb240355db23ff0fe,0x33f0f02d217f020c,0x203200e85a22e0f7,0x51b5f1fe1f33f9af,0x4c230002f225a4f0,0x4c203f020001f203,0xf6ff6f28d0201f2,0x111e347f238d240f,0x84f84f2e0f23f0e2,0x2fc2f84f2114bf0f,0x220e3a2f312f21f1,0xf12f12f2202f222f,0x2ffb35d221e3bb32,0xb1e133e1ff1f355a,0xc6b533223e415d2f,0x307d05055c35255,0xc23dd222e30201e3,0x30333f0e3090f535,0x42f2c6bb0f6c6b6b,0x3056b6b3c32f8]) s22_cfg (s22_l_4) s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 : List (List Nat) := [[w330,w363,w445,w552,w584,w675],[w330,w363,w445,w552,w585,w675],[w330,w363,w445,w552,w590,w675],[w330,w363,w445,w552,w598,w675],[w330,w411,w518,w552,w675],[w330,w434,w518,w552,w675],[w330,w445,w518,w544,w552,w675],[w330,w445,w518,w552,w586,w675],[w330,w445,w544,w552,w589,w675],[w330,w445,w544,w552,w591,w675],[w330,w445,w552,w556,w675],[w330,w466,w552,w675],[w336,w363,w445,w552,w587,w675],[w363,w382,w445,w552,w611,w675],[w363,w384,w445,w552,w675],[w363,w389,w445,w552,w675],[w363,w391,w445,w521,w552,w675],[w363,w401,w445,w544,w552,w675],[w363,w401,w445,w552,w594,w675],[w363,w409,w445,w552,w675],[w363,w410,w518,w552,w611,w675],[w363,w411,w552,w563,w611,w675],[w363,w412,w518,w552,w611,w675],[w363,w412,w552,w599,w611,w675],[w363,w415,w544,w552,w611,w675],[w363,w415,w552,w611,w675],[w363,w416,w544,w552,w611,w675],[w363,w416,w552,w563,w611,w675],[w363,w416,w552,w569,w611,w675],[w363,w417,w552,w611,w675],[w363,w434,w552,w563,w611,w675],[w363,w445,w465,w552,w611,w675],[w363,w445,w469,w552,w675],[w363,w445,w473,w521,w552,w675],[w363,w445,w502,w552,w611,w675],[w363,w445,w504,w544,w552,w675],[w363,w445,w518,w521,w552,w675],[w363,w445,w521,w544,w552],[w363,w445,w521,w552,w591,w675],[w363,w445,w521,w552,w599,w675],[w363,w445,w544,w552,w577,w675],[w363,w445,w544,w552,w578,w675],[w363,w445,w552,w555,w611,w675],[w363,w445,w552,w557,w611,w675],[w363,w445,w552,w558,w675],[w363,w445,w552,w562,w611,w675],[w363,w445,w552,w564,w611,w675],[w363,w445,w552,w566,w675],[w363,w466,w544,w552,w611,w675],[w363,w466,w552,w569,w611,w675],[w363,w468,w544,w552,w611,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : LevelN true s22_T 5 s22_d_5_1 := levelStep_fast (nl := 81) (nx := s22_x_4) (decHints s22_P 153 [0xeb0036b3036b6b0,0x6d200fc00e200e23,0xf0020c20200e21d0,0xaaf8d70f81f00260,0xb4f6c27f050f00e2,0xf3e057a0f13f20f3,0xd3ed3cc33e007f07,0xcdcd00f5e051fcdc,0xf3d4d3311331511c,0xc4f43f3052dcac80,0xf1e32030f21e11e3,0x111e3420fd141fd0,0x25d11ecfb52f2242,0xf1a1f51caf51baf,0xf00f11331233552c,0x61f10]) s22_cfg (s22_l_4) s22_n_4 rfl (by decide +kernel)
def s22_d_5 : List (List Nat) := (s22_d_5_0 ++ s22_d_5_1)
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := (LevelN_append s22_l_5_0 s22_l_5_1)
def s22_x_5 := toC16 s22_d_5
set_option maxHeartbeats 0 in
theorem s22_n_5 : 201 = s22_d_5.length := by decide +kernel
def s22_d_6 : List (List Nat) := [[w82,w363,w445,w552,w611,w675],[w83,w330,w363,w445,w552,w675],[w84,w363,w445,w552,w611,w675],[w85,w91,w363,w445,w552,w611,w675],[w85,w102,w363,w445,w552,w611,w675],[w85,w150,w445,w552,w611,w675],[w85,w172,w445,w552,w611,w675],[w85,w201,w445,w552,w611,w675],[w85,w268,w445,w552,w611,w675],[w85,w306,w445,w552,w611,w675],[w85,w330,w363,w445,w552,w675],[w85,w330,w445,w552,w675],[w85,w348,w445,w552,w611,w675],[w85,w363,w411,w445,w552,w611,w675],[w85,w363,w416,w445,w552,w611,w675],[w85,w363,w416,w552,w611,w675],[w85,w363,w434,w445,w552,w611,w675],[w85,w363,w445,w544,w552,w611,w675],[w85,w363,w445,w552,w569,w611,w675],[w85,w363,w466,w552,w611,w675],[w87,w363,w445,w544,w552,w611,w675],[w87,w363,w445,w552,w611,w675],[w90,w363,w445,w552,w611,w675],[w91,w102,w363,w445,w552,w611,w675],[w91,w114,w363,w552,w611,w675],[w91,w129,w363,w552,w611,w675],[w91,w134,w363,w552,w611,w675],[w91,w268,w363,w552,w611,w675],[w91,w306,w363,w445,w552,w611,w675],[w91,w319,w363,w445,w552,w611,w675],[w91,w330,w363,w445,w552,w675],[w91,w348,w363,w445,w552,w611,w675],[w91,w363,w411,w552,w611,w675],[w91,w363,w434,w552,w611,w675],[w91,w363,w445,w544,w552,w611,w675],[w91,w363,w445,w552,w559,w611,w675],[w92,w363,w445,w544,w552,w611,w675],[w92,w363,w445,w552,w611,w675],[w94,w363,w445,w552,w611,w675],[w102,w114,w363,w445,w552,w611,w675],[w102,w150,w363,w445,w552,w611,w675],[w102,w268,w363,w445,w552,w611,w675],[w102,w309,w363,w445,w552,w611,w675],[w102,w330,w363,w445,w552,w675],[w102,w363,w391,w445,w552,w611,w675],[w102,w363,w412,w445,w552,w611,w675],[w102,w363,w445,w473,w552,w611,w675],[w102,w363,w445,w518,w552,w611,w675],[w102,w363,w445,w521,w552,w675],[w102,w363,w445,w544,w552,w611],[w102,w363,w445,w552,w591,w611,w675],[w102,w363,w445,w552,w599,w611,w675],[w114,w330,w445,w552,w675],[w114,w363,w445,w544,w552,w611,w675],[w118,w363,w434,w445,w552,w611,w675],[w118,w363,w445,w552,w611,w675],[w124,w363,w411,w445,w552,w611,w675],[w124,w363,w445,w552,w611,w675],[w130,w363,w445,w552,w611,w675],[w143,w363,w445,w552,w611,w675],[w150,w363,w411,w552,w611,w675],[w150,w363,w434,w552,w611,w675],[w150,w363,w445,w544,w552,w611,w675],[w153,w348,w363,w445,w552,w611,w675],[w153,w363,w445,w552,w611,w675],[w157,w330,w363,w445,w552,w675],[w162,w306,w363,w445,w552,w611,w675],[w162,w363,w445,w552,w611,w675],[w174,w363,w445,w552,w611,w675],[w178,w330,w363,w445,w552,w675],[w218,w330,w363,w445,w552,w675],[w233,w363,w445,w552,w611,w675],[w256,w363,w445,w552,w611,w675],[w261,w330,w363,w445,w552,w675],[w265,w363,w445,w552,w611,w675],[w268,w363,w445,w544,w552,w611,w675],[w281,w445,w552,w611,w675],[w284,w363,w552,w611,w675],[w291,w330,w363,w445,w552,w675],[w300,w363,w445,w552,w611,w675],[w306,w330,w363,w445,w552,w675],[w306,w445,w552,w591,w611,w675],[w309,w363,w445,w552,w611,w675],[w310,w363,w445,w552,w611,w675],[w319,w363,w445,w552,w611,w675],[w323,w330,w363,w445,w552,w675],[w330,w348,w363,w445,w552,w675],[w330,w363,w411,w445,w552,w675],[w330,w363,w434,w445,w552,w675],[w330,w363,w445,w544,w552,w675],[w330,w363,w445,w552,w586,w675],[w330,w445,w518,w552,w675],[w330,w445,w552,w591,w675],[w336,w363,w445,w552,w675],[w348,w363,w445,w544,w552,w611],[w348,w445,w552,w591,w611,w675],[w363,w387,w445,w552,w675],[w363,w390,w445,w552,w611,w675],[w363,w395,w445,w552,w611,w675],[w363,w401,w445,w552,w675],[w363,w403,w445,w552,w611,w675],[w363,w410,w445,w552,w611,w675],[w363,w411,w518,w552,w611,w675],[w363,w411,w552,w599,w611,w675],[w363,w412,w445,w552,w611,w675],[w363,w413,w445,w552,w611,w675],[w363,w416,w445,w552,w611,w675],[w363,w416,w552,w611,w675],[w363,w423,w445,w552,w675],[w363,w434,w518,w552,w611,w675],[w363,w434,w552,w599,w611,w675],[w363,w445,w470,w552,w675],[w363,w445,w472,w552,w611,w675],[w363,w445,w474,w552,w611,w675],[w363,w445,w495,w552,w611,w675],[w363,w445,w501,w552,w611,w675],[w363,w445,w504,w552,w675],[w363,w445,w510,w552,w611,w675],[w363,w445,w518,w544,w552,w611,w675],[w363,w445,w521,w552,w675],[w363,w445,w544,w552,w589,w611,w675],[w363,w445,w544,w552,w591,w611,w675],[w363,w445,w544,w552,w597,w611,w675],[w363,w445,w544,w552,w599,w611,w675],[w363,w445,w552,w556,w611,w675],[w363,w445,w552,w559,w611,w675],[w363,w445,w552,w560,w611,w675],[w363,w445,w552,w563,w611,w675],[w363,w445,w552,w569,w611,w675],[w363,w445,w552,w570,w611,w675],[w363,w445,w552,w578,w675],[w363,w445,w552,w588,w611],[w363,w445,w552,w588,w611,w675],[w363,w445,w552,w590,w611,w675],[w363,w445,w552,w596,w611,w675],[w363,w445,w552,w598,w611,w675],[w363,w466,w552,w611,w675],[w363,w476,w552,w611,w675],[w398,w445,w552,w611,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 201) (nx := s22_x_5) (decHints s22_P 2210 [0x1662e2009b00e3,0x2daf22000e27c1e3,0x25b1e20e3eaf5527,0xaf210e02e3cb22db,0x33130bf330e41e1f,0xeab1ba3022e011,0xd3b39301610f7d,0xb2f30e012e03c2e,0x53f050f0eb3302c1,0x1f31e1052f3e02d0,0xe10060f0081f103,0x331e0336d31e100,0xa000e300e30e0330,0x1330e1dc100e30e0,0x55300d4f030e05e3,0x31e0330e02e357f,0x67f0d0f0332e903,0xf20f30e090fb0f0,0x30c30f3ec00371f2,0xc70f20f20f31d40f,0xffc020f03d01b01,0xab01e31eab3b20f2,0xe1332e1ac110e,0x3c30100201c2c112,0xfe4f2e31e00e3b0f,0xf332d0e33c377fe4,0x20131bf160f0e390,0x7f87f4b41f3deb11,0x677fa7f1fc116189,0x9b00e3171f00e3,0xe300a7fe2fe2f2e3,0x2bf0e00e3d0f3000,0x1e31a0f116103bf,0x2e310884bf230e,0xe10e3ed3313d2f31,0x40e10e2b7f310e00,0xe7b6bf2125bf220e,0xf4f0c2f24201600,0x2f00bc2010e414e,0xd21e1091f5e063f0,0xe12e003f00108,0x223e022b1f21e1,0xa000e200e20e022,0x20e05e200e20110e,0x44c7f55200e205f0,0x200e21b0bc003e2,0x4c01f0e16127bf1,0x10e2008bf222f14e,0xf110e7b0221e7b00,0x115f0222e19bf221,0xe13002110100e261,0xf2f0f21002e21000,0xe0fb6e010e211ab,0x4432f44e016611e4,0xf0e0fe1f45d2e4fb,0x1e7f05c343001d7,0x1024200100f52420,0xf33f25fd73f3bbf1,0x383f2fdbbcbff7,0xa1f559d6c5520023,0xb56c3b42f5cc0fdd,0x10513f08f53110b0,0x25f028f4211218f1,0xf48f4dbf00138f0,0xf13108f15cce0f1c,0x1ffd35f112e52128,0xf0e10e61173f2e15,0x45f01158f6c35f58,0x61f42f68f0e8abab,0x8f4607b7b78f0618,0x98f5e09006115f8,0x94f243f24d2c1f9e,0x1f2e0bc1e0f2f94f,0xf10ebf05c94f94fd,0x1e32e200f0f0d1,0xe02e313fbf10e93f,0x21f0110080f20114,0xb03001e322f2e200,0x111e01662e31e09,0xe01122f01100a3f2,0x1e16610011a8f310,0x5fb3f1e10cf210e4,0x2112111cfc3f4b15,0xe43e120e7b3000e1,0x3f65fd3f222cf210,0x9b20e01120e13cfe,0x1e02c024e0b8f0e0,0xc8f00e60e065f0e2,0xf200eb021e0661e0,0xd8f5104cf000e255,0xe11e011002d2f015,0xac3e02e2125cf0,0xf0e20ead5e00e211,0xe244f8f552e8f26c,0x1f1e037f37f2f3f1,0x1e011dc00202ec0c,0xc0e01662e20e00e1,0xe5001100e21100d,0xe41e175f210e011,0xc1585f133e17cf21,0xc7772f7762f0e514,0x9f209f0e004f21e8,0x2f25529f5514f221,0x72f343f24f555b26,0x1e5dd95f221d40f3,0x5fbb8cf14f200230,0xf0e0b2dbb5f5522a,0xeab3370fd5ff2fc5,0x9f210e43e1200130,0xe311339cf34f1e13,0xe30e00e12e20e00,0x249f2acf0e22e410,0xf2e5f2000e359f55,0x2030e0f5f0047f47,0xe31e01e22e100e3,0xf06fe02030020110,0xe00e42e11e46e091,0xe11e23f8e052f02f,0x28c2e291e30e23f2,0x3344f06f0e369f55,0x1e316f22a2fa2f,0xe095e30e11e30e12,0x331e01e334f5533,0xe112f12f53f011e,0xe31e01112f12f0,0xe383f3300e82f20,0x1e345f325f100334,0x414e012e082f73f1,0x113e0110e00e1334,0x30e01662e34e00e2,0xf2e22e5303305f0e,0x3326f330b279f2bc,0xe30b46f336f0e255,0x1e0385f389f30e08,0x6e2440b54f33033,0xc0e056f002a3f21e,0x42200e3f55200e21,0x6f00280f21e04e24,0xc3f299f0e23d0e06,0xf2ccf25522022002,0x76f0b46f95fa9f14,0xeda0f30b9f03d1f,0x5502020b54ffc86f,0xf3fe5f776c1e0b6c,0x62f8c62f244f06f2,0xf3734dc9fb5f26f,0x220200e203e730c3,0x5fcfecfdcfa1fa9f,0xad2e0f5f0bb0b52b,0xb4fb4f224f2c9f20,0x66f2e056f1e0c5f,0x4fb4f76f2e032f5e,0x72fcb716f1e0c0fb,0x9ce0d5f8836f08c0,0xdf1de042f8886f0,0xe06d5e00e0b1123f,0xd9f4e1010661e1a,0xe10011d9f54f2e1,0xe0662e0113300880,0x15510e8c16e031fb,0xe15e012e01e14e01,0x1100112e01e10e52,0xde01102e124415e0,0xe9f29f0df26e0b2f,0xd8f5e096fc4fc4f2,0x5e012e000fc4fc4f,0x4f0300e12e2442e1,0x1e2110e2f30df226,0xf9f0056f22e00e1,0xfb0d3f64f3300f4f,0x1100e14463f017e0,0x60e118f2238f0302,0xe012278f1002e206,0xe01e10e01e14e41c,0x2021662e20e00e27,0x2030303020202e20,0x20af203031e9bd4f,0xe9ba6fe4fe4f2e20,0xe9b10fe4fe4f97f1,0x12e4b1f9e406fe01,0xf093f0066f22e01e,0xe060e45d2e4b3f64,0xafe010222e40e13,0x1ae01e15e42e08d,0x11ce0112e42e10,0xce011441e10e42e1,0x11e4de02e42e1001,0xdf1af5e40cfe03e,0x42e1be0cc930df93,0xf1f01064f76f112e,0x348f26151afe1f10,0x368f33a4f3383f22,0x5511288f2e215511,0x135f10e9c1559c11,0xb9f11430df430df1,0x186f11615f01df31,0x7b112116152afab,0xdf830df9e498f46e,0x7f030116611e4830,0xbb6fb6f7b1440dfc,0xde02e2444e1227b7,0xb8f8e01e10e40e1,0x3af3af1e09b0af0e,0x730df730df0e0c8f,0xb82f82f16611e3af,0x20133640df57faba,0x440e1de02e3445e1,0x2af20e70cfe01e12,0x10cfe08b88261f88,0x6b6e100fe04e6b2e,0x9f5500e31e6b000e,0x2e131e120101f188,0x44e1be01e10110e8,0xdf99f030141f14e,0x440e121e1200e224,0xe02e467f49e01e12,0xde2fe2f87f1e400f,0x42e11e40cfe01e47,0xe42e11e40cfe00e]) s22_cfg (s22_l_5) s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
set_option maxHeartbeats 0 in
theorem s22_n_6 : 139 = s22_d_6.length := by decide +kernel
def s22_d_7 : List (List Nat) := [[w85,w363,w445,w552,w611,w675],[w91,w363,w445,w552,w611,w675],[w102,w363,w445,w552,w611,w675],[w114,w363,w445,w552,w611,w675],[w129,w363,w445,w552,w611,w675],[w134,w363,w445,w552,w611,w675],[w150,w363,w445,w552,w611,w675],[w172,w363,w445,w552,w611,w675],[w201,w363,w445,w552,w611,w675],[w268,w363,w445,w552,w611,w675],[w306,w363,w445,w552,w611,w675],[w330,w363,w445,w552,w675],[w348,w363,w445,w552,w611,w675],[w363,w411,w445,w552,w611,w675],[w363,w434,w445,w552,w611,w675],[w363,w445,w518,w552,w611,w675],[w363,w445,w544,w552,w611,w675],[w363,w445,w552,w591,w611,w675],[w363,w445,w552,w599,w611,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 139) (nx := s22_x_6) (decHints s22_P 811 [0xe8f01d02b37c4b3,0xe90e0d5fc5fdcec0,0xb005f40f1eab8b35,0x2c3a1e04b3cb0e03,0xac1b030eb32e93c9,0x1e90ab00d1e905b0,0xe02b21e9dbabab2d,0xd0e011f0c2d7ffc1,0x3f41f1e7b50f25eb,0x5b03d052f0090f07,0x7b030f1ebd71f20,0xd0f23ebd1c1e00c2,0x7b7b6d1ebdb0f020,0x1021f8b11ebd81f,0x10c2f50f1f9fa4f,0x3f6e9c0e662f22f,0xf02f51f64c116f9c,0xcbc9c1db91f1eda0,0x9c181fb1f11e61e9,0x5e614c11e9c1e61e,0x40e059f0e039f6e0,0xf4ae0f5f00e93f5e,0xe46e052f5e02e401,0x1e4a0f93f93f8d1,0x1f2e043f2e0d4f2e,0xe469f41e0991e01,0xe01c08fe049f0e06,0x25fbe00e42e11e45,0xf41e0991e079f0e0,0x8e0b0f06fe0644b5,0xe045f6e05e61e46,0x9fad02ead1e014f,0xcb8e095f0e060e0,0x5c02ead2e0f1f9e,0xdf030dfdd1ead1e,0xe0f8f5e01eaded03,0xf8c06e8c7c00f2f2,0xa7e085f00e50e0e7,0xe52e11e8c04fe0,0x6f1e0f4f0e0b7fbe,0x5e0600e9fc6f02ec,0xe61ec6f9e06ae01b,0x6f0e02b0e0cc4e05,0x3bae060e07d04ed,0xc1f1ed6f6e090fce,0xd6f51f230df230df,0xfc0f1e0cc194b31e,0x82f14d15e7c0e042,0x4b3a3f3e010f10e,0x103017c7c3380f30,0x7c082f011e7c03d0,0x61f0e90e7c2e11e,0xf33fbb65fd1fa1f0,0xf0e3f0000f0b0b55,0xf03c2cd3f080f001,0x6f071f0b3f00b0c3,0xe6bc0b0b63f00b0a,0xf14d16cfd1e07d10,0x4e74f113f18b154,0x3c3f30eb396f014e,0x30f0103e674f74f3,0xf11e74f1e61e74f0,0xb32f00cc13e611f3,0xac01f1f0024f1e0f,0xb6f011e11fb3f20,0x4f15e11f0e0bd0c2,0x72f00e1f10eb6f10,0x11e11f02013e40c2,0xff0f007d10e11f2e,0xd015c0053f1e0e0,0x4f14e61ee6fa6f20,0xe6f15d150f1f7f10,0xe4d0f234f010e04e,0xde05e61ee6f01e64,0x2e024f5e02e4e3f4,0xf0e4e5f2e453f3e4,0xb20df2e4a8f2e4d2,0x75f3e460e019f00e,0x1e402f130df130df,0x6f4d1dd8d75fc1f,0x12d44f10170f60f0,0x1e6f3f11e9d63f9d,0x1b2f31f083f04f1,0x9d4e61e9d16da5f1,0x64c3e61e9d64c15e,0x3f76e0a3f5e02e9d,0x70907fe096f02e7d,0x46f70091f8844f1e,0x661e036f26f005e7,0x5e072f0cfe01e700,0x5f2e4bd2e434f3e4,0x29f6e4b1f15f15fa,0x3e460e4]) s22_cfg (s22_l_6) s22_n_6 rfl (by decide +kernel)
def s22_x_7 := toC16 s22_d_7
theorem s22_n_7 : 19 = s22_d_7.length := rfl
def s22_d_8 : List (List Nat) := [[w363,w445,w552,w611,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_8 : LevelN true s22_T 8 s22_d_8 := levelStep_fast (nl := 19) (nx := s22_x_7) (decHints s22_P 34 [0xf1b2b2d2ca5bdc4b,0xc3b66eb1e92f3c92,0x6ec1e92fdbbb40fa,0x2f8b660d1e92fcb6,0x1e9]) s22_cfg (s22_l_7) s22_n_7 rfl (by decide +kernel)
def s22_x_8 := toC16 s22_d_8
theorem s22_n_8 : 1 = s22_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 9 := lowSearch s22_B s22_l_8 (by decide +kernel)

def s23_T : Nat := 10014469530089851642
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w363,w445,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 379434058310223172
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,6,8,10],[0,1,3,4,5,7,9,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w363,w445,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 1 = s24_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 8495044421218498020
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (17361641481138401520,5,[0,1,3],false) := mkSlice (w := 4) s25_B s18_B s18_L (by decide +kernel)
def s25_Z : List SliceD := [(17361641481138401520,5,[0,1,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s25_s_0
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,5,6,7,8,10,12,13,14],[0,1,3,4,9,11,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := [[w363,w445,w552,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x8fe0]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 1 = s25_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 8494920588721390916
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (14757395258967641292,6,[0,2,3,4],true) := mkSlice (w := 2) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s26_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (18374966859414961920,4,[0,1,2,4],true) := mkSlice (w := 8) s26_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (93823560602965,3,[1,2,3],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (3674993371882992384,3,[0,2,4],true) := mkSlice (w := 8) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (17361376567555522560,5,[0,1,3],false) := mkSlice (w := 20) s26_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s26_B s17_B s17_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false),(14757395258967641292,6,[0,2,3,4],true),(17361641481138401520,7,[0,1,3,4],false),(18374966859414961920,4,[0,1,2,4],true),(18446462603027742720,6,[0,1,2,3],false),(5787213827046133840,3,[1,3,4],false),(93823560602965,3,[1,2,3],false),(3674993371882992384,3,[0,2,4],true),(67555025218437360,3,[0,1,4],false),(17361376567555522560,5,[0,1,3],false),(71776119077928960,3,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s26_s_0
  · exact s26_s_1
  · exact s26_s_2
  · exact s26_s_3
  · exact s26_s_4
  · exact s26_s_5
  · exact s26_s_6
  · exact s26_s_7
  · exact s26_s_8
  · exact s26_s_9
  · exact s26_s_10
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(0,[]),(8,[]),(3,[]),(7,[]),(9,[(1,0,2)]),(10,[]),(4,[]),(5,[]),(1,[]),(1,[(2,2,0)]),(2,[(1,0,2),(0,3,4)]),(0,[(2,2,0)]),(2,[(1,0,2)]),(2,[(2,2,0)]),(2,[(2,3,0)]),(2,[(2,3,2)]),(2,[(0,2,3)]),(2,[(2,1,2)]),(2,[(2,1,0)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(4,[(2,0,3)]),(2,[(0,1,3)]),(2,[(0,0,3)]),(4,[(0,0,2)]),(1,[(2,0,2)]),(1,[(1,0,2)]),(2,[(0,1,2)]),(2,[]),(1,[(0,0,2)]),(2,[(0,0,1)]),(2,[(2,2,0),(2,1,4)]),(4,[(2,1,0)]),(4,[(2,1,3)]),(1,[(2,3,0)]),(1,[(0,0,3)]),(1,[(2,3,0),(2,1,4)]),(2,[(2,0,2),(2,1,4)]),(2,[(2,1,0),(1,2,4)]),(4,[(2,3,0)]),(1,[(0,2,3)]),(2,[(0,1,3),(1,2,4)]),(2,[(2,1,2),(1,0,4)]),(2,[(0,0,1),(1,2,4)]),(2,[(2,3,0),(1,2,4)]),(1,[(1,0,2),(0,1,4)]),(4,[(0,0,3)]),(2,[(2,1,2),(2,3,4)]),(2,[(0,1,2),(1,0,4)]),(2,[(2,2,0),(2,1,2)]),(2,[(2,0,2),(2,3,4)]),(1,[(1,0,2),(0,3,4)]),(2,[(1,0,2),(2,1,2)]),(2,[(1,0,2),(0,1,2)]),(2,[(2,2,0),(0,0,2)]),(2,[(2,1,0),(2,3,4)]),(2,[(0,0,1),(2,3,4)]),(1,[(2,3,2)]),(4,[(0,0,1)]),(1,[(2,2,3)]),(2,[(0,2,3),(0,0,3)]),(1,[(2,0,3)]),(2,[(0,1,3),(1,0,4)]),(1,[(2,3,0),(2,2,4)]),(1,[(0,0,2),(2,3,4)]),(2,[(0,0,2),(2,3,4)]),(2,[(2,3,0),(2,1,4)]),(4,[(2,0,3),(2,1,4)]),(4,[(2,1,0),(1,3,4)]),(1,[(2,3,0),(1,2,4)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,6,8,10,18,21,22,23,24,26,28,29,30],[0,1,3,4,5,7,9,11,12,13,14,15,16,17,19,20,25,27,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 71 71 (Nat.pow 2 19 - 1) 13 19 (Nat.pow 2 19) (mkRep 19 13) (Nat.pow 2 247 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,3,4,5,9,6,7,8,10,12,11,27,26,13],[77,73,79,22,30,72,37,82,76,91,75,46,74,80,83,25],[35,36,109,114,116,14,71,123,18,122,33,19,90,104,110,20],[21,15,41,85,84,78,81,86,97,88,99,100,92,87,106,112],[118,111,133,134,132,34,131,16,52,89,50,101,138,40,95,93],[105,125,119,96,113,98,117,121,43,135,24,28,23,17,29,136],[60,53,124,62,137,115,126,45,57,32,103,107,102,108,47,127],[61,120,56,54,49,63,129,130,128,39,94,31,141,139,147,153],[154,70,55,67,65,66,64,38,68,48,69,51,44,42,148,157],[142,155,144,58,156,145,146,143,158,159,59,140,165,149,150,166],[164,151,152,162,161,163,160]]
def s26_d_4 : List (List Nat) := [[w25,w207,w363,w445,w552],[w166,w363,w445,w527,w611],[w182,w363,w482,w552,w675],[w207,w264,w363,w552,w675],[w207,w278,w363,w552,w675],[w207,w363,w445,w540,w675],[w207,w363,w488,w552,w675],[w207,w363,w498,w552,w675],[w207,w498,w552,w611,w675],[w227,w300,w363,w445,w611],[w258,w310,w363,w611,w675],[w278,w310,w363,w611,w675],[w294,w300,w363,w445,w611],[w310,w363,w396,w445,w675],[w310,w363,w445,w632,w675],[w363,w445,w527,w532,w611]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [0x5]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 16 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w23,w363,w445,w540,w611],[w23,w363,w445,w540,w611,w664],[w25,w330,w363,w445,w552,w664],[w25,w363,w445,w540,w611],[w40,w310,w363,w445,w611,w675],[w49,w182,w278,w363,w552,w675],[w49,w182,w363,w488,w552,w675],[w59,w363,w445,w552,w664,w675],[w61,w189,w363,w445,w552,w675],[w61,w310,w363,w445,w611,w675],[w103,w363,w445,w540,w611,w675],[w150,w310,w363,w445,w611,w675],[w161,w310,w363,w445,w611,w675],[w166,w363,w445,w540,w611,w675],[w182,w207,w363,w445,w552,w675],[w182,w213,w363,w445,w552,w675],[w182,w310,w363,w445,w611,w675],[w182,w363,w427,w552,w611,w675],[w182,w363,w427,w552,w675],[w182,w363,w445,w540,w611,w675],[w182,w363,w445,w552,w611,w647],[w182,w363,w445,w552,w630,w675],[w182,w363,w445,w552,w634,w675],[w199,w363,w445,w552,w611,w675],[w201,w278,w363,w552,w611,w675],[w201,w363,w445,w540,w611,w675],[w207,w363,w445,w552,w611,w675],[w207,w363,w445,w552,w664,w675],[w207,w363,w445,w552,w675],[w207,w445,w552,w611,w675],[w215,w363,w445,w552,w611,w675],[w227,w310,w363,w445,w611,w675],[w257,w310,w363,w445,w611,w675],[w269,w310,w363,w445,w611,w675],[w272,w348,w363,w552,w611,w675],[w278,w348,w363,w552,w611,w675],[w294,w310,w363,w445,w611,w675],[w300,w310,w363,w445,w611],[w310,w336,w363,w445,w611,w675],[w310,w348,w363,w445,w611],[w310,w363,w420,w445,w611,w675],[w310,w363,w445,w611,w634,w675],[w310,w363,w445,w611,w644,w675],[w310,w363,w445,w611,w664,w675],[w318,w363,w445,w611,w675],[w330,w363,w445,w540,w611,w675],[w330,w363,w445,w540,w664,w675],[w336,w348,w363,w445,w552,w611],[w336,w363,w445,w552,w664,w675],[w348,w363,w445,w532,w611,w675],[w348,w363,w445,w540,w611,w675],[w363,w367,w445,w552,w611,w675],[w363,w427,w552,w664,w675],[w363,w445,w478,w552,w675],[w363,w445,w485,w552,w611,w675],[w363,w445,w486,w552,w611,w675],[w363,w445,w507,w552,w611,w675],[w363,w445,w527,w540,w611],[w363,w445,w527,w540,w611,w664],[w363,w445,w527,w540,w611,w675],[w363,w445,w532,w611,w675],[w363,w445,w540,w600,w611,w675],[w363,w445,w540,w600,w664,w675],[w363,w445,w540,w611,w647],[w363,w445,w540,w611,w647,w675],[w363,w445,w541,w611,w675],[w363,w445,w552,w611,w629,w675],[w363,w445,w552,w625,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 16) (nx := s26_x_4) (decHints s26_P 145 [0xe5bc51b1e51b2e5,0xb6046b5b0bfb551b,0xbab940c059d8d051,0x43b05cbbb0b0bfb5,0x4d0f40c990b6b334,0x1655cb20664f0b0b,0x47b991cadbc09db4,0xe53c052c05bdbb22,0x550051e4c2c3c001,0x90e3010db0022502,0xb1b0b0b61e200339,0x5cd51b1b51b1b55a,0x339905051b533]) s26_cfg (s26_l_4) s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
set_option maxHeartbeats 0 in
theorem s26_n_5 : 68 = s26_d_5.length := by decide +kernel
def s26_d_6 : List (List Nat) := [[w25,w363,w445,w552,w611,w664],[w29,w363,w445,w552,w611,w675],[w42,w363,w445,w552,w611,w675],[w49,w182,w363,w445,w552,w611,w675],[w49,w182,w363,w445,w552,w675],[w49,w182,w445,w552,w611,w675],[w49,w330,w445,w552,w611,w675],[w49,w363,w427,w552,w611,w675],[w49,w363,w445,w552,w664,w675],[w49,w363,w458,w552,w611,w675],[w58,w363,w445,w552,w611,w675],[w61,w182,w363,w445,w552,w611,w675],[w61,w182,w363,w445,w552,w675],[w61,w201,w363,w445,w552,w611,w675],[w61,w330,w363,w445,w552,w611,w675],[w61,w348,w363,w445,w552,w611,w675],[w61,w363,w445,w552,w600,w611,w675],[w61,w363,w445,w552,w664,w675],[w65,w363,w445,w552,w600,w611,w675],[w73,w182,w363,w445,w552,w675],[w73,w363,w445,w552,w600,w611],[w73,w363,w445,w552,w664,w675],[w118,w363,w445,w552,w611,w675],[w120,w363,w445,w552,w611,w675],[w133,w363,w445,w552,w611,w675],[w137,w363,w445,w552,w611,w675],[w150,w182,w363,w445,w552,w611,w675],[w150,w201,w363,w445,w552,w611,w675],[w150,w330,w363,w445,w552,w611,w675],[w150,w348,w363,w445,w552,w611,w675],[w150,w363,w445,w552,w600,w611,w675],[w153,w348,w363,w445,w552,w611,w675],[w157,w330,w363,w445,w552,w611,w675],[w181,w363,w445,w552,w611,w675],[w182,w201,w363,w445,w552,w611,w675],[w182,w268,w363,w445,w552,w611,w675],[w182,w278,w363,w445,w552,w611,w675],[w182,w278,w363,w552,w611,w675],[w182,w330,w363,w445,w552,w675],[w182,w348,w363,w445,w552,w611,w675],[w182,w363,w420,w445,w552,w675],[w182,w363,w434,w445,w552,w611,w675],[w182,w363,w445,w552,w600,w675],[w182,w363,w445,w552,w611,w664,w675],[w182,w363,w488,w552,w611,w675],[w182,w445,w552,w611,w664,w675],[w189,w348,w363,w445,w552,w611,w675],[w189,w363,w445,w552,w611,w675],[w201,w269,w363,w445,w552,w611,w675],[w201,w310,w363,w445,w611,w675],[w201,w336,w363,w445,w552,w611,w675],[w201,w348,w363,w445,w552,w611],[w201,w363,w420,w445,w552,w611,w675],[w201,w363,w445,w552,w611,w634,w675],[w201,w363,w445,w552,w611,w664,w675],[w218,w363,w445,w552,w611,w675],[w247,w363,w445,w552,w611,w675],[w250,w363,w445,w552,w611,w675],[w278,w363,w552,w611,w675],[w310,w363,w445,w611,w675],[w323,w363,w445,w552,w611,w675],[w330,w363,w445,w552,w611,w664,w675],[w330,w363,w445,w552,w664,w675],[w330,w445,w552,w611,w664,w675],[w335,w363,w445,w552,w611,w675],[w336,w363,w445,w552,w611,w675],[w339,w363,w445,w552,w611,w675],[w348,w363,w420,w445,w552,w611,w675],[w348,w363,w445,w552,w600,w611],[w348,w363,w445,w552,w611,w655,w675],[w348,w363,w445,w552,w611,w664,w675],[w363,w370,w445,w552,w611,w675],[w363,w374,w445,w552,w611,w675],[w363,w378,w445,w552,w611,w675],[w363,w401,w445,w552,w611,w675],[w363,w403,w445,w552,w611,w675],[w363,w420,w445,w552,w664,w675],[w363,w427,w552,w611,w675],[w363,w445,w508,w552,w611,w675],[w363,w445,w511,w552,w611,w675],[w363,w445,w540,w611,w664,w675],[w363,w445,w540,w611,w675],[w363,w445,w552,w600,w611,w664,w675],[w363,w445,w552,w600,w664,w675],[w363,w445,w552,w611,w626,w675],[w363,w445,w552,w611,w630,w675],[w363,w445,w552,w611,w633,w675],[w363,w445,w552,w611,w634,w675],[w363,w445,w552,w611,w641,w675],[w363,w445,w552,w611,w647],[w363,w445,w552,w611,w647,w664],[w363,w445,w552,w611,w647,w664,w675],[w363,w445,w552,w611,w647,w675],[w363,w445,w552,w611,w648,w675],[w363,w445,w552,w611,w655,w675],[w363,w445,w552,w611,w667,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 68) (nx := s26_x_5) (decHints s26_P 1324 [0xe4770e36b1b1b4e5,0xe0330e5331c30e53,0xb0e342f500e52e40,0xe91440e61e0551b1,0x3bedadd3391e0332,0xe0f0b2e0fd8d0304,0xf2399db5b3300e9,0x1e21e31003e21e30,0xe03cc32e93b3b0e0,0x55994cc42e09933,0xe9140e033990e30e,0xe61e09933e0332,0x20e04e8b333e911,0xbcd0b2449b9b90e,0xb1ea3300f0f0e0b0,0xf0fa0bf0ff0fa0b0,0xa2cdc160101f0f0f,0xf7b3610801ec0a22,0xe362f0e400e32252,0xb2e42b44a2b40061,0x770063362f62f332,0xe0701e701e7070e0,0x2e00e20e00e80e70,0x3550e30e081e3544,0x311f33e92e12e00e,0x9182f0014e072f20,0xe3b333e92e11e09,0x2409913b20e014e0,0x152f0e74e214e4,0x72200e13e02e21e4,0xbaa0e7011773e04e,0xefc0b0b6210f2b2,0x82f003bcb0d16080,0x60060e077192f0e0,0xe21100e61e00b00,0x1f21e00e2a2f2255,0xf20f20831f5c00e2,0xbaa161e0b2b2b241,0xb1e74e2440ea1e0,0x2020e74f73e2db22,0xf6c52000e20b000e,0xb221ea440e08030,0xf0220221e0ba202e,0x881e2021e0b602b2,0x42b02e20b2e04e7,0x21a22b27eb021d32,0xe272e2a775b2e74e,0x37730e2332244552,0x1f550e08051f6c0e,0x74e21120e62221f2,0x84f00602e27b201e,0x40f02dbbbb02e52d,0xc231e04c03d007c0,0x3d90e02e850f027,0xf22061f090e050f,0x38c520040fc2f086,0x2e080581f557771f,0xf94f1e04e7220166,0xea2b2b22a4fa4f94,0xe4001a0e74e20e13,0xd2f2200e13e02e21,0xfd2f0e15c3e02330,0x24421ee2fde144d2,0xe76ee2f731f7730f,0xf3cbbbbf2f00e4c1,0x4c23f013ffb91f03,0x20f08c0cbbbbb01e,0x2cbb60f4c4c003d0,0x4e21660e05e4cbb,0x91e47029c20dd21e,0x9b1f1e209fda1f0e,0x332300f30e26b00e,0x83e91660e00e30e2,0x33f77992e703e70e,0x71f0e74e2166440e,0x100e2b4fb4f750f7,0x3012e0200e63e93e,0xe024461043f00e93,0x5e0330e01b0053f0,0x800963f2008853f,0x33aa1e18009c1f70,0x20e9b1ed1f0ea1e1,0x1fa1a1d1fd1f0880,0x4e72201664e0d1fd,0x2201660e01e30e70,0x2243b3b9b9b706e7,0x771e211e74e20e1,0x1233073f2200e14e,0x42b00fc073f73f1e,0xf3e400e483f0e422,0xcc32e91e14483f83,0xec4f9e11e0e0fed3,0xf1e1221e10d4f307,0x8803b3b2b2b1e93,0xe10e01e193f93f,0xfa3f2e02330a3f22,0xe534b3e431d0e3b1,0xe1f3370f33abb3f0,0xb40c0c431c53380f,0x5c1f1d34b9c9d0e4,0xc552e40c40c481f5,0xc55d3fc3f534b4b0,0x8b290f235590fbdb,0x70f5540e020e0800,0x16e00e51e0ad00e5,0x12e30ea0f3ee4f2e,0x3f3b3b9b9b10f33b,0x3f3b441e13e4e3fe,0x67e0880f4f0e35ee,0xf3e30e8b2e05f001,0x3ec2f3e48b8b7741,0x3e12330e00e8b2e0,0xfd0f00882e05e15f,0xb1e0eb3301e1b4d0,0x7e1b04d0f2e41e1,0xe1b3e43eb0e30053,0xe51e00e1b3380f32,0x67e00e50e055e1f0,0xe055007e50055001,0xe05e500162e01e20,0x30e53e42334e01b0,0xb30e50e32e533b0f,0xe1f3f330e01e51b1,0x882e05e25f3]) s26_cfg (s26_l_5) s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
set_option maxHeartbeats 0 in
theorem s26_n_6 : 96 = s26_d_6.length := by decide +kernel
def s26_d_7 : List (List Nat) := [[w49,w363,w445,w552,w611,w675],[w61,w363,w445,w552,w611,w675],[w73,w363,w445,w552,w611,w675],[w150,w363,w445,w552,w611,w675],[w182,w363,w445,w552,w611,w675],[w201,w363,w445,w552,w611,w675],[w268,w363,w445,w552,w611,w675],[w330,w363,w445,w552,w611,w675],[w348,w363,w445,w552,w611,w675],[w363,w420,w445,w552,w611,w675],[w363,w434,w445,w552,w611,w675],[w363,w445,w552,w600,w611,w675],[w363,w445,w552,w611,w664,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 96) (nx := s26_x_6) (decHints s26_P 647 [0x3b3b662c4104d5b0,0x4b7b35e5d35f1ad4,0xb3b045f00e8b06b0,0xdbfb1c7b35b2e943,0xd08b8b2e41e5d1e0,0x155f0e108b8b07e5,0x10e62edc3e192f0e,0x661e165f10ea0f0e,0xcd3ccb3ed38d1edc,0x63e13edc9da0fa0f,0xfa0f20f7edc61e16,0x1f0ab075f06b03a0,0xe85ec0f14606410e,0xec0f485f85f08eb1,0xc0f1e01d7310f301,0xeb07ec0f0e82e41e,0xe12e0d2e11e62e8,0xefc0e1a5f0e195f,0x4fd1e0d662e1b5f1,0xe0da1ffcfc00fdd4,0x1f7e0d61e1662e13,0xfa124b9c8c4fcfc0,0xb3f123f03faa6aa2,0xe21f2d24d7c25eac,0x1eacddaa30fc5f71,0x73ddbfb1c9c8c7c2,0xccba60f21eac51f7,0x91f29eaca7a40fa3,0x1f1e5c100e81d0e7,0xd0c3f6d63f6e6d17,0x42fc1fab0d5f72f2,0x1e6da1f5c5c08ec0,0xd1e80ec051f061f0,0x6d1e85c9d5ccc1e6,0x2e04f2e11e61e87e,0x80e143f0e1e5f0e1,0x442e912e61d3f0e1,0xe04f3e15e61e030f,0x105d5b00f5ff5f07,0xc7c25e4d1f2f1e9b,0xb2f00e33f0b0f0a,0xf70f90f1e9fd9b9b,0x21e4d1e07c25b980,0xe77e4d07709b8d9b,0x1f113f1e6c100e81,0x6b016f06fb0f05ef,0xf6c6c08ec050fb1f,0xec3e83d914f2e900,0xe86ccd6c11f1ef1f,0xe11e824f07ef1f1,0x2f10e61e1f3f126f,0x11f60f2434f421e0,0x10e62e02f3e1cc77,0xe1663e181f0e180e,0x136f0e11e77e02f4,0x1e12f10e61e141f,0xe15e12f4e840f44,0xe16e61131f0e146f,0x7d01e87e12f11e81,0xf0b0f01e22f01f7d,0x54f44f02d0bd056,0xe22f880024f091f2,0x27d7d1e0f7d7d101,0xfe22f1e87d20f7d,0x2b2b4eb4e8eb1e80,0xb380f70f90f1e4b4,0x5514f9cac8c9c8c7,0x4ed4434f41e4b61f,0xb5542b2b132b2b14,0x3be4b76f66f5e4b2,0x10f35554f44f7b5d,0xc553b6fa6f96f86f,0xab385b]) s26_cfg (s26_l_6) s26_n_6 rfl (by decide +kernel)
def s26_x_7 := toC16 s26_d_7
theorem s26_n_7 : 13 = s26_d_7.length := rfl
def s26_d_8 : List (List Nat) := [[w363,w445,w552,w611,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 13) (nx := s26_x_7) (decHints s26_P 30 [0xc3cad1e32f1c665b,0x2c1e32fdb887bfbb,0xcb7e32f686bd6ab6,0x6b88]) s26_cfg (s26_l_7) s26_n_7 rfl (by decide +kernel)
def s26_x_8 := toC16 s26_d_8
theorem s26_n_8 : 1 = s26_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 8495196196772839406
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s27_B s21_B s21_L (by decide +kernel)
def s27_Z : List SliceD := [(17361641481138401520,6,[0,1,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s27_s_0
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,18,21,22,23,24,26,28,29,30],[0,4,16,17,19,20,25,27,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := s27_t.mts.map (Nat.pow 2)
def s27_QM : List Nat := s27_t.xts.map (Nat.pow 2)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 (Nat.pow 2 9 - 1) 23 9 (Nat.pow 2 9) (mkRep 9 23) (Nat.pow 2 207 - 1) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_6 : List (List Nat) := [[w363,w445,w552,w611,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x1cfe0]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 1 = s27_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def stop_T : Nat := 8495196194883244014
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8),(4,1,17),(5,12,44)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,7,[1,2,3,4,5],true) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757395258967641292,7,[0,2,3,4,5],true) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (17361641481138401520,9,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446462603027742720,9,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446744069414584320,7,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (9838263505978427528,6,[2,3,4,5],true) := mkSlice (w := 3) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (5787213827046133840,3,[1,3,5],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (11574427654092267680,5,[1,3,4,5],true) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1431655765,3,[1,2,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (13889313184910721216,5,[0,3,4,5],true) := mkSlice (w := 6) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3689292520605548544,5,[0,2,3,5],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14757170082422194176,6,[0,2,3,5],true) := mkSlice (w := 18) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (3689348813882916864,4,[0,2,3,4],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (17361376567555522560,7,[0,1,3,5],false) := mkSlice (w := 20) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1085102592318504960,4,[0,1,3,4],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (17361641477096079360,6,[0,1,3,4],false) := mkSlice (w := 36) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18446462598732840960,6,[0,1,2,3],false) := mkSlice (w := 48) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (2449995581255328256,3,[2,4,5],true) := mkSlice (w := 9) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (88304527626320,3,[1,3,5],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (21845,3,[1,2,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (52982716575792,3,[0,3,5],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (3674937296789962752,3,[0,2,5],true) := mkSlice (w := 24) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (13107,3,[0,2,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (983055,3,[0,1,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (17361376563513262080,5,[0,1,3],false) := mkSlice (w := 52) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (71776119061217280,3,[0,1,2],false) := mkSlice (w := 48) stop_B s17_B s17_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4,5],true),(3689348814741910323,7,[0,2,3,4,5],false),(14757395258967641292,7,[0,2,3,4,5],true),(17361641481138401520,9,[0,1,3,4,5],false),(18446462603027742720,9,[0,1,2,3,5],false),(18446744069414584320,7,[0,1,2,3,4],false),(9838263505978427528,6,[2,3,4,5],true),(5787213827046133840,3,[1,3,5],false),(11574427654092267680,5,[1,3,4,5],true),(1431655765,3,[1,2,3],false),(13889313184910721216,5,[0,3,4,5],true),(3689292520605548544,5,[0,2,3,5],false),(14757170082422194176,6,[0,2,3,5],true),(858993459,5,[0,2,3,4],false),(3689348813882916864,4,[0,2,3,4],false),(17361376567555522560,7,[0,1,3,5],false),(1085102592318504960,4,[0,1,3,4],false),(4042322160,4,[0,1,3,4],false),(17361641477096079360,6,[0,1,3,4],false),(4294901760,4,[0,1,2,3],false),(18446462598732840960,6,[0,1,2,3],false),(2449995581255328256,3,[2,4,5],true),(88304527626320,3,[1,3,5],false),(21845,3,[1,2,3],false),(52982716575792,3,[0,3,5],false),(3674937296789962752,3,[0,2,5],true),(13107,3,[0,2,3],false),(983055,3,[0,1,4],false),(17361376563513262080,5,[0,1,3],false),(71776119061217280,3,[0,1,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
  · exact stop_s_23
  · exact stop_s_24
  · exact stop_s_25
  · exact stop_s_26
  · exact stop_s_27
  · exact stop_s_28
  · exact stop_s_29
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(21,[]),(6,[]),(28,[]),(9,[]),(27,[]),(13,[]),(23,[]),(24,[]),(29,[]),(6,[(2,1,3)]),(25,[]),(7,[]),(26,[]),(6,[(0,1,3)]),(1,[]),(12,[]),(1,[(0,0,3)]),(22,[]),(6,[(2,1,2)]),(20,[(1,0,3)]),(8,[]),(20,[(2,0,3)]),(28,[(1,0,2)]),(3,[(0,0,3),(2,4,5)]),(11,[]),(10,[(0,0,2)]),(12,[(2,2,3)]),(14,[]),(20,[(2,1,0)]),(3,[(2,0,2),(2,1,5)]),(6,[(0,1,2)]),(15,[(1,0,2),(0,3,4)]),(18,[(0,0,3),(1,0,2)]),(18,[(2,0,2)]),(6,[(2,0,3)]),(18,[(1,0,1),(0,0,3)]),(6,[(0,0,3)]),(6,[(2,3,2)]),(6,[(0,2,3)]),(6,[(1,1,2)]),(18,[(0,0,3),(2,0,2)]),(4,[(0,0,3)]),(18,[(2,0,2),(1,1,4),(0,0,3)]),(4,[(2,0,3)]),(6,[(2,3,1)]),(28,[(2,2,0)]),(6,[(1,1,3)]),(3,[(0,0,3),(2,0,2)]),(4,[(2,3,0),(2,0,3)]),(3,[(0,0,4),(1,2,5)]),(3,[(0,0,3),(2,2,5)]),(6,[(2,3,2),(2,0,4)]),(4,[(1,0,3)]),(3,[(0,0,3),(1,2,5)]),(3,[(1,0,2),(0,4,5)]),(6,[(2,2,3),(2,1,4)]),(3,[(0,2,4),(2,0,5)]),(3,[(2,4,2),(2,0,5)]),(4,[(0,0,4),(2,3,5)]),(18,[(2,0,2),(1,1,4)]),(3,[(2,0,2),(2,1,5),(0,0,3)]),(6,[(1,2,3)]),(3,[(2,0,2),(1,1,5)]),(3,[(0,0,4),(2,2,5)]),(3,[(2,0,2),(1,1,5),(0,0,3)]),(3,[(2,0,2)]),(4,[(0,0,4)]),(3,[(0,0,2)]),(6,[(2,3,2),(2,1,4)]),(3,[(2,4,2)]),(3,[(1,1,2)]),(3,[(0,0,4)]),(4,[(2,0,3),(2,1,5)]),(18,[(0,0,3),(2,0,1)]),(18,[(1,0,1)]),(4,[(0,3,4)]),(3,[(0,1,4),(2,2,5)]),(4,[(1,0,3),(0,0,3)]),(3,[(2,0,2),(2,4,5)]),(4,[(1,0,3),(0,4,5)]),(3,[(0,2,4)]),(3,[(1,0,1)]),(4,[(0,3,4),(2,0,5)]),(3,[(1,0,1),(2,5,2)]),(3,[(2,1,2)]),(5,[(1,0,1)]),(6,[(1,1,2),(0,0,4)]),(3,[]),(3,[(2,1,0),(1,2,5)]),(3,[(2,0,1),(1,2,5)]),(3,[(1,0,2)]),(5,[(1,1,3)]),(3,[(0,1,4),(1,2,5)]),(3,[(2,1,0),(2,2,5)]),(3,[(2,0,1),(2,2,5)]),(3,[(0,0,3),(1,2,5),(2,0,2)]),(3,[(0,0,3)]),(18,[(0,0,2)]),(3,[(0,2,4),(0,0,3)]),(4,[(0,1,4),(1,3,5)]),(4,[(0,0,4),(1,3,5)]),(3,[(0,0,3),(2,1,5)]),(3,[(1,0,1),(0,2,5)]),(3,[(0,0,3),(0,0,3),(2,2,6)]),(4,[(2,3,0)]),(3,[(0,0,3),(2,4,2)]),(3,[(2,4,1),(2,2,5)]),(3,[(1,1,2),(0,1,4)]),(3,[(0,1,4),(2,0,5)]),(3,[(2,1,2),(2,0,5)]),(3,[(1,1,2),(0,1,2)]),(3,[(0,1,2),(2,0,5)]),(3,[(2,4,0),(2,2,5)]),(3,[(0,0,3),(0,2,4),(2,0,6)]),(3,[(0,1,4)]),(4,[(0,1,3)]),(3,[(2,1,0)]),(3,[(0,0,2),(2,4,5)]),(3,[(2,0,1),(1,2,5),(0,0,3)]),(3,[(0,0,3),(1,0,1),(2,6,2)]),(3,[(0,1,2)]),(3,[(2,4,0)]),(3,[(0,2,4),(2,4,2)]),(4,[(0,3,4),(1,0,3)]),(3,[(0,1,2),(2,4,5)]),(4,[(0,0,3),(2,0,3)]),(3,[(1,0,1),(0,0,3)]),(4,[(2,0,3),(1,1,5)]),(4,[(0,1,4),(2,3,5)]),(3,[(2,0,1),(0,0,3)]),(5,[(2,0,1),(1,3,5),(0,0,4)]),(18,[(0,0,3),(2,0,1),(1,2,5)]),(4,[]),(4,[(2,4,3)]),(3,[(2,2,1)]),(3,[(2,2,0)]),(4,[(2,1,0)]),(3,[(2,4,1),(1,2,5)]),(4,[(0,1,4),(2,0,5)]),(4,[(2,1,3),(2,0,5)]),(4,[(0,1,3),(2,0,5)]),(3,[(2,4,0),(1,2,5)]),(3,[(0,0,3),(0,0,4)]),(3,[(1,0,2),(0,0,3)]),(3,[(0,0,3),(0,0,2)]),(4,[(1,0,3),(0,2,5)]),(5,[(0,0,4),(2,0,1)]),(3,[(1,0,1),(0,1,2)]),(3,[(0,0,3),(2,1,2)]),(3,[(2,2,0),(1,1,5)]),(6,[(1,1,3),(0,0,4)]),(3,[(2,4,1)]),(3,[(2,0,1)]),(3,[(0,0,4),(2,5,2)]),(3,[(0,2,4),(0,0,4)]),(3,[(0,0,2),(0,4,5)]),(3,[(2,1,2),(2,4,1)]),(3,[(1,0,1),(0,1,4)]),(3,[(2,1,2),(2,2,1)]),(3,[(2,2,1),(2,4,5)]),(3,[(2,1,2),(2,0,1)]),(3,[(2,2,0),(2,4,5)]),(3,[(2,1,0),(2,4,5)]),(3,[(2,0,1),(2,4,5)]),(3,[(1,0,1),(0,4,5)]),(8,[(0,0,1)]),(4,[(2,1,3)]),(3,[(0,0,1)]),(4,[(2,4,3),(2,0,5)]),(3,[(2,4,0),(2,3,5)]),(3,[(2,2,0),(2,3,5)]),(3,[(2,2,0),(2,1,5)]),(4,[(2,3,0),(2,1,5)]),(3,[(1,0,2),(0,3,5)]),(3,[(2,1,0),(2,3,5)]),(6,[(0,0,1)]),(4,[(1,0,1),(1,3,4)]),(3,[(2,1,2),(2,4,5)]),(3,[(1,1,2),(0,4,5)]),(4,[(2,4,0),(2,3,5)]),(3,[(0,0,3),(2,5,2)]),(3,[(1,1,2),(1,2,4)]),(0,[(2,3,4)]),(4,[(0,1,4)]),(18,[(2,0,1)]),(3,[(2,0,2),(0,0,2)]),(3,[(1,0,2),(0,2,4)]),(3,[(0,0,3),(0,1,4)]),(3,[(0,0,3),(0,1,2)]),(3,[(1,0,1),(0,0,3),(0,1,4)]),(3,[(1,0,1),(0,0,3),(0,1,2)]),(6,[(0,0,1),(0,0,3)]),(3,[(1,1,2),(0,2,4)]),(3,[(1,0,2),(0,0,3),(2,6,2)]),(4,[(2,1,0),(1,3,5)]),(3,[(1,0,1),(0,3,5)]),(6,[(2,2,1)]),(5,[(1,0,1),(0,4,5)]),(3,[(0,0,3),(0,1,4),(2,0,6)]),(3,[(0,0,3),(2,0,1),(2,1,2)]),(3,[(0,0,3),(2,1,2),(2,0,6)]),(3,[(0,0,3),(0,1,2),(2,0,6)]),(15,[(1,0,2)]),(3,[(1,1,2),(2,4,2)]),(3,[(1,1,2),(2,2,4)]),(5,[(2,0,1)]),(4,[(2,1,3),(2,4,5)]),(4,[(2,0,3),(2,4,5)]),(4,[(1,3,4),(0,2,5),(1,0,1)]),(0,[(2,3,4),(2,1,5)]),(6,[(2,2,3),(2,0,4)]),(3,[(0,2,4),(2,0,2)]),(3,[(0,2,4),(1,0,5)]),(4,[(2,4,0),(2,2,5)]),(6,[(2,3,1),(2,1,3)]),(3,[(0,0,3),(1,0,2),(0,2,4)]),(3,[(0,0,3),(0,1,4),(2,2,6)]),(3,[(0,0,3),(0,1,4),(1,2,6)]),(3,[(0,0,3),(0,0,4),(2,2,6)]),(2,[(0,0,3),(2,5,4)]),(4,[(1,0,3),(2,0,3)]),(3,[(0,0,3),(1,2,5),(2,0,2),(1,1,7)]),(4,[(0,0,1)]),(3,[(1,0,2),(2,4,2)]),(4,[(0,0,4),(2,5,3)]),(4,[(2,0,1),(1,3,4)]),(4,[(2,4,0),(1,3,5)]),(4,[(2,1,0),(2,3,5)]),(28,[(0,0,2)]),(3,[(1,0,1),(0,3,5),(1,2,4)]),(3,[(0,0,3),(1,2,5),(1,0,1)]),(3,[(2,0,1),(2,4,2)]),(3,[(1,0,1),(2,4,2)]),(3,[(1,2,4),(0,0,1)]),(4,[(1,1,3),(0,3,4)]),(3,[(2,1,2),(0,0,2)]),(3,[(0,0,3),(2,1,2),(2,4,6)]),(6,[(2,2,3)]),(3,[(1,0,2),(0,0,2)]),(3,[(0,0,2),(2,1,5)]),(3,[(1,0,1),(0,1,4),(2,2,6)]),(3,[(0,0,3),(0,0,4),(1,2,6)]),(3,[(2,0,2),(2,4,5),(0,0,3)]),(6,[(1,1,2),(2,4,3)]),(6,[(1,1,2),(0,3,4)]),(4,[(1,0,3),(0,2,5),(2,1,0)]),(3,[(0,0,3),(0,2,3),(2,0,6)]),(3,[(1,0,1),(0,0,3),(0,1,4),(2,2,7)]),(4,[(2,3,0),(2,1,5),(2,0,3)]),(4,[(2,4,0)]),(3,[(0,0,1),(2,2,4)]),(3,[(2,0,1),(1,2,4)]),(3,[(2,2,0),(2,0,2)]),(4,[(2,1,0),(2,4,5)]),(3,[(0,0,3),(0,2,4),(2,4,2)]),(3,[(0,0,3),(1,0,2),(2,4,2)]),(3,[(2,1,0),(2,3,5),(1,2,4)]),(3,[(0,0,3),(1,2,5),(0,2,4)]),(4,[(2,3,0),(2,1,0)]),(3,[(0,0,3),(1,2,5),(2,0,1)]),(4,[(1,0,3),(2,5,4)]),(12,[(2,1,3)]),(3,[(2,2,0),(2,3,5),(2,0,2)]),(4,[(0,0,1),(2,3,4)]),(3,[(1,0,1),(1,2,4)]),(4,[(0,3,4),(0,0,4)]),(4,[(0,0,3),(0,4,5)]),(3,[(2,0,1),(0,2,4)]),(3,[(1,0,1),(0,2,4)]),(16,[]),(3,[(2,1,2),(2,0,2)]),(5,[(2,0,1),(1,3,5)]),(13,[(0,1,2)]),(3,[(2,0,1),(1,2,5),(1,2,4)]),(3,[(0,0,3),(2,0,2),(0,2,4)]),(3,[(0,0,3),(0,2,4),(1,0,6)]),(3,[(0,0,3),(2,0,1),(0,2,4)]),(3,[(1,0,1),(0,0,3),(0,2,4)]),(3,[(2,0,2),(1,1,5),(0,2,4)]),(3,[(1,0,2),(0,3,5),(0,2,4)]),(4,[(1,0,3),(0,2,5),(0,3,4)]),(3,[(1,0,1),(0,3,5),(0,2,4)]),(3,[(0,0,3),(2,1,5),(2,0,2)]),(4,[(1,0,3),(2,1,5)]),(4,[(1,0,3),(0,0,4)]),(4,[(0,0,3),(2,3,0)]),(4,[(0,2,3),(2,5,0)]),(3,[(2,0,2),(1,1,5),(0,0,3),(0,2,4)]),(15,[(0,0,2),(1,0,2)]),(3,[(2,0,1),(1,2,5),(0,0,3),(1,2,7)]),(28,[(2,2,0),(2,1,3)]),(4,[(1,0,1)]),(4,[(0,3,4),(2,4,3)]),(3,[(2,0,2),(2,4,2)]),(4,[(2,3,4),(2,1,3)]),(3,[(2,1,2),(1,2,4)]),(4,[(0,1,3),(2,4,5)]),(3,[(2,0,2),(0,1,2)]),(4,[(0,0,3),(2,4,5)]),(3,[(1,0,1),(0,0,3),(2,4,2)]),(3,[(2,0,1),(1,2,5),(2,2,4)]),(3,[(1,0,1),(0,3,5),(2,2,4)]),(4,[(1,3,4),(0,2,5),(2,0,1)]),(3,[(2,1,0),(1,2,5),(1,2,4)]),(3,[(1,0,1),(2,5,2),(0,1,4)]),(3,[(0,0,3),(2,0,2),(2,1,2)]),(3,[(0,0,3),(2,0,2),(0,1,2)]),(3,[(1,0,1),(2,5,2),(0,1,2)]),(4,[(1,0,3),(2,3,0)]),(4,[(2,3,0),(1,1,5)]),(3,[(0,0,3),(0,1,3),(2,0,6)]),(3,[(0,0,3),(1,0,1),(2,6,2),(0,1,4)]),(3,[(0,0,3),(1,0,1),(2,6,2),(0,1,2)]),(6,[(2,0,1)]),(3,[(0,0,3),(1,2,5),(1,0,1),(2,7,2)]),(10,[]),(3,[(2,1,0),(1,2,4)]),(4,[(1,0,1),(0,3,4)]),(3,[(0,1,4),(1,2,5),(2,0,2)]),(3,[(2,0,2),(0,1,4)]),(3,[(2,4,2),(1,1,2),(2,2,4)]),(3,[(0,0,3),(2,0,2),(2,4,2)]),(3,[(0,0,3),(2,0,1),(2,4,2)]),(3,[(2,0,2),(1,1,5),(2,4,2)]),(3,[(1,0,2),(0,3,5),(2,4,2)]),(3,[(1,0,2),(2,4,2),(2,0,6)]),(3,[(1,0,1),(0,3,5),(2,4,2)]),(3,[(2,0,2),(2,1,5),(1,2,4)]),(3,[(0,0,3),(0,2,4),(0,0,4)]),(3,[(0,0,3),(2,0,2),(0,1,4)]),(3,[(0,0,3),(0,1,2),(2,4,6)]),(3,[(1,0,1),(0,1,2),(2,4,6)]),(4,[(0,0,4),(2,3,0)]),(3,[(0,0,3),(0,0,2),(2,4,6)]),(4,[(2,1,3),(1,0,5)]),(4,[(2,3,0),(2,0,1)]),(6,[(2,0,2)]),(3,[(2,0,2),(2,1,5),(2,2,0)]),(3,[(2,0,2),(1,1,5),(0,0,2)]),(3,[(2,0,2),(1,1,5),(0,0,3),(2,4,2)]),(0,[(0,0,2),(2,4,5),(2,2,4)]),(3,[(1,0,1),(0,0,3),(0,1,2),(2,4,7)]),(4,[(2,0,3),(2,1,5),(1,0,3)]),(4,[(1,0,3),(0,2,5),(0,0,4)]),(4,[(2,3,0),(1,1,5),(1,0,3)]),(4,[(0,0,3),(1,0,3),(2,6,4)]),(4,[(1,0,3),(0,2,5),(0,0,3)]),(18,[(0,0,2),(0,3,4)]),(6,[(0,0,3),(2,0,2)]),(11,[(2,2,0)]),(4,[(1,0,1),(2,4,3)]),(3,[(2,1,2),(2,2,4)]),(3,[(2,1,0),(2,2,4)]),(3,[(2,1,2),(2,0,4)]),(4,[(2,3,0),(2,4,5)]),(3,[(2,4,2),(2,0,5),(0,2,4)]),(3,[(0,0,3),(1,2,5),(2,4,2)]),(3,[(2,0,2),(2,1,5),(2,2,4)]),(4,[(2,0,3),(2,1,5),(2,3,4)]),(3,[(2,1,0),(2,3,5),(2,2,4)]),(3,[(2,1,0),(1,2,5),(2,2,4)]),(3,[(0,1,4),(2,2,5),(2,0,2)]),(4,[(2,1,3),(2,3,0)]),(4,[(0,1,3),(2,3,0)]),(19,[]),(3,[(2,4,0),(2,0,2)]),(4,[(2,0,3),(1,0,1)]),(4,[(2,4,0),(2,3,0)]),(0,[(1,3,4)]),(4,[(2,4,0),(0,0,4)]),(3,[(0,0,3),(2,3,2),(2,0,6)]),(3,[(0,0,3),(2,1,5),(1,0,2)]),(4,[(2,3,0),(2,4,3)]),(3,[(1,0,2),(0,0,4)]),(6,[(0,1,2),(2,3,4)]),(3,[(0,0,3),(0,1,4),(2,2,6),(2,0,2)]),(3,[(0,1,4),(1,2,5),(0,0,3),(2,0,2)]),(0,[(0,0,2),(2,3,5)]),(17,[]),(4,[(2,4,0),(1,3,5),(2,3,0)]),(4,[(2,4,0),(2,2,5),(2,3,0)]),(4,[(2,0,3),(2,1,5),(2,3,0)]),(4,[(2,2,4),(2,1,3),(1,0,6)]),(4,[(0,2,4),(2,1,3),(1,0,6)]),(4,[(2,4,0),(2,3,5),(0,0,4)]),(4,[(2,4,0),(2,2,5),(0,0,4)]),(6,[(2,3,2),(1,1,4)]),(6,[(2,2,3),(1,1,4)]),(4,[(2,0,3),(2,3,0),(1,1,6)]),(4,[(0,2,3),(2,5,0),(0,2,4)]),(4,[(2,3,0),(2,1,5),(2,2,4)]),(4,[(2,3,0),(2,1,5),(0,2,4)]),(4,[(2,3,0),(1,1,5),(0,2,4)]),(4,[(2,2,3),(2,3,0),(1,1,6)]),(4,[(2,3,0),(1,1,5),(0,2,3)]),(12,[(2,2,0)]),(4,[(2,3,0),(1,1,5),(0,2,3),(0,2,4)]),(18,[(0,0,1),(0,3,4)]),(18,[(1,0,1),(0,0,1),(0,3,5)]),(28,[(2,1,0),(2,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,18,22,24,26,33,34,35,37,38,39,40,41,42,43,44,45,46,47,50,53,54,55,56,58,60,61,62],[0,4,12,13,14,15,16,17,19,20,21,23,25,27,28,29,30,31,32,36,48,49,51,52,57,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 400 400 (Nat.pow 2 27 - 1) 37 27 (Nat.pow 2 27) (mkRep 27 37) (Nat.pow 2 999 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,3,1,2,4,5,7,6,9,11,10,8,12,18,13,16],[14,19,17,20,15,25,21,24,22,31,27,30,37,26,38,39],[55,48,32,51,28,35,41,86,68,33,23,61,45,42,46,103],[43,417,34,44,400,407,415,458,435,454,29,58,77,459,466,408],[405,428,414,437,438,150,418,425,452,436,795,40,52,401,403,410],[404,409,411,461,460,453,448,551,146,493,524,518,60,79,49,66],[467,406,130,446,463,449,451,468,507,542,59,91,85,464,402,416],[477,478,445,412,431,442,413,423,434,421,422,419,420,471,456,450],[455,479,470,469,523,95,165,502,506,510,525,36,538,527,636,544],[817,818,182,123,56,57,75,462,465,473,429,439,440,441,474,475],[443,430,472,427,447,457,444,547,481,484,480,196,537,494,498,503],[499,505,678,573,526,511,513,512,521,688,532,519,560,596,603,645],[706,571,72,53,432,433,476,424,426,846,569,570,672,743,546,515],[550,482,483,837,496,486,73,495,501,504,500,652,681,514,531,534],[687,517,522,520,640,528,533,536,210,845,577,540,541,543,602,556],[562,575,576,855,597,589,646,616,614,623,629,724,750,767,736,675],[705,707,791,819,842,82,104,572,668,847,485]]
def stop_d_3 : List (List Nat) := [[w211,w445,w545,w580],[w232,w289,w348,w445]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w11,w96,w348,w445,w611],[w11,w348,w445,w532,w623],[w11,w348,w458,w532,w611],[w13,w49,w315,w348,w493],[w13,w66,w248,w348,w552],[w13,w110,w122,w348,w611],[w13,w211,w315,w348,w445],[w13,w279,w348,w552,w611],[w13,w303,w348,w458,w611],[w13,w315,w348,w445,w623],[w13,w315,w348,w458,w611],[w18,w211,w348,w445,w552],[w28,w348,w458,w552,w611],[w49,w101,w348,w445,w532],[w49,w167,w348,w493,w545],[w49,w189,w445,w545,w580],[w49,w348,w445,w532,w650],[w49,w348,w493,w547,w678],[w66,w119,w189,w552,w678],[w66,w243,w348,w545,w611],[w66,w248,w348,w545,w552],[w66,w348,w481,w552,w678],[w66,w348,w490,w552,w678],[w78,w348,w460,w552,w611],[w98,w248,w348,w552,w678],[w114,w348,w519,w545,w631],[w121,w348,w481,w552,w678],[w122,w348,w519,w545,w611],[w138,w348,w515,w552,w611],[w167,w211,w348,w445,w545],[w167,w348,w445,w545,w623],[w167,w348,w458,w545,w611],[w176,w189,w348,w445,w545],[w176,w348,w445,w545,w611],[w189,w253,w348,w552,w678],[w189,w348,w458,w519,w545],[w197,w303,w348,w445,w611],[w211,w279,w348,w552,w678],[w211,w348,w445,w519,w545],[w211,w348,w445,w532,w678],[w211,w348,w445,w547,w678],[w211,w348,w445,w550,w678],[w211,w445,w552,w580,w678],[w214,w249,w348,w552,w678],[w232,w303,w348,w445,w611],[w238,w348,w552,w611,w678],[w239,w348,w519,w545,w611],[w241,w348,w552,w611,w678],[w242,w348,w518,w545,w611],[w248,w348,w518,w519,w545],[w249,w348,w445,w519,w545],[w265,w518,w545,w580,w611],[w272,w348,w519,w545,w664],[w272,w363,w545,w580,w611],[w279,w348,w545,w552,w611],[w285,w363,w545,w580,w611],[w287,w348,w552,w611,w678],[w289,w297,w348,w445,w664],[w289,w348,w445,w545,w664],[w299,w348,w445,w611,w664],[w302,w348,w445,w623,w678],[w302,w348,w458,w611,w678],[w303,w348,w445,w611,w660],[w314,w348,w363,w445,w611],[w327,w348,w445,w549,w664],[w327,w348,w445,w552,w660],[w345,w363,w445,w532,w602],[w348,w360,w445,w532,w602],[w348,w431,w519,w545,w664],[w348,w445,w519,w545,w624],[w348,w445,w524,w545,w664],[w348,w445,w529,w532,w616],[w348,w445,w529,w532,w623],[w348,w450,w532,w611,w649],[w348,w458,w529,w532,w611],[w348,w460,w550,w601,w611],[w348,w467,w529,w532,w611],[w350,w360,w445,w532,w611],[w350,w363,w445,w529,w611],[w363,w400,w445,w545,w580]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 11 [0xf21f9d9dabab9d9d,0x81df21f221dfe81d,0xf]) stop_cfg (stop_l_3) stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 80 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w1,w122,w348,w552,w611,w678],[w2,w49,w348,w493,w552,w678],[w2,w211,w348,w445,w552,w678],[w3,w239,w348,w552,w611,w678],[w5,w303,w348,w445,w611,w664],[w5,w327,w348,w445,w552,w664],[w10,w348,w363,w445,w531,w611],[w10,w348,w363,w445,w538,w611],[w11,w49,w348,w445,w532,w611],[w11,w49,w348,w445,w532,w655],[w11,w49,w348,w445,w552,w655],[w11,w114,w348,w445,w532,w611],[w11,w345,w363,w445,w532,w611],[w11,w348,w360,w445,w532,w611],[w11,w348,w363,w439,w532,w611],[w11,w348,w363,w445,w529,w611],[w11,w348,w363,w445,w532,w602],[w11,w348,w363,w445,w532,w611],[w11,w348,w363,w445,w532,w612],[w11,w348,w363,w447,w532,w611],[w11,w348,w364,w445,w532,w611],[w11,w348,w445,w518,w532,w611],[w11,w348,w445,w532,w582,w611],[w11,w348,w445,w532,w611,w664],[w11,w350,w363,w445,w532,w611],[w13,w49,w189,w272,w348,w552],[w13,w49,w189,w315,w348,w445],[w13,w49,w189,w348,w493,w552],[w13,w49,w189,w445,w552,w655],[w13,w49,w272,w348,w552,w611],[w13,w49,w303,w348,w445,w611],[w13,w49,w315,w348,w445,w611],[w13,w66,w189,w348,w445,w552],[w13,w66,w265,w348,w552,w611],[w13,w68,w348,w445,w552,w611],[w13,w110,w122,w363,w611,w675],[w13,w114,w303,w348,w445,w611],[w13,w114,w315,w348,w445,w611],[w13,w114,w348,w552,w611,w631],[w13,w122,w348,w552,w611],[w13,w122,w348,w552,w611,w678],[w13,w158,w348,w445,w552,w611],[w13,w189,w211,w348,w445,w552],[w13,w189,w348,w445,w552,w623],[w13,w189,w348,w458,w552,w611],[w13,w204,w348,w458,w552,w611],[w13,w207,w264,w552,w611,w675],[w13,w207,w427,w552,w611,w675],[w13,w209,w363,w445,w552,w611],[w13,w211,w348,w445,w552,w611],[w13,w239,w348,w552,w611],[w13,w239,w348,w552,w611,w678],[w13,w248,w348,w518,w552,w611],[w13,w249,w348,w445,w552,w611],[w13,w251,w348,w518,w552,w611],[w13,w266,w348,w518,w552,w611],[w13,w272,w306,w348,w363,w611],[w13,w272,w315,w348,w363,w611],[w13,w272,w348,w552,w611,w664],[w13,w297,w348,w445,w611,w664],[w13,w303,w348,w445,w518,w611],[w13,w303,w348,w445,w611,w664],[w13,w313,w348,w363,w445,w611],[w13,w315,w348,w363,w493,w611],[w13,w315,w348,w445,w518,w611],[w13,w315,w348,w445,w611,w664],[w13,w316,w348,w363,w445,w611],[w13,w327,w348,w445,w552,w664],[w13,w348,w363,w445,w531,w611],[w13,w348,w363,w445,w534,w611],[w13,w348,w431,w552,w611,w664],[w13,w348,w445,w452,w552,w611],[w13,w348,w445,w552,w611,w620],[w13,w348,w445,w552,w611,w624],[w13,w348,w445,w552,w639,w664],[w13,w348,w458,w552,w611,w635],[w13,w348,w460,w552,w601,w611],[w13,w363,w445,w528,w611,w647],[w14,w114,w348,w552,w631,w678],[w14,w122,w348,w552,w611,w678],[w14,w138,w348,w518,w552,w611],[w14,w211,w348,w445,w552,w678],[w14,w239,w348,w552,w611,w678],[w14,w343,w348,w445,w552,w623],[w14,w343,w348,w458,w552,w611],[w14,w348,w431,w552,w664,w678],[w18,w49,w189,w348,w445,w552],[w18,w49,w348,w449,w552,w655],[w18,w53,w348,w445,w552,w655],[w18,w56,w348,w445,w552,w655],[w18,w89,w348,w445,w552,w655],[w18,w209,w348,w363,w445,w552],[w18,w348,w357,w445,w532,w611],[w18,w348,w363,w445,w532,w601],[w18,w348,w363,w449,w532,w611],[w18,w348,w445,w552,w623],[w18,w348,w458,w552,w611],[w20,w348,w445,w532,w611,w649],[w21,w363,w445,w535,w538,w611],[w28,w49,w348,w445,w552,w611],[w28,w49,w348,w445,w552,w655],[w28,w114,w348,w445,w552,w611],[w28,w348,w363,w445,w532,w611],[w28,w348,w445,w518,w552,w611],[w28,w348,w445,w552,w611,w661],[w35,w303,w348,w445,w664,w678],[w39,w348,w458,w552,w611,w678],[w45,w348,w445,w552,w664,w678],[w49,w167,w189,w348,w445,w545],[w49,w167,w348,w445,w545,w611],[w49,w167,w348,w493,w552,w678],[w49,w189,w263,w348,w552,w678],[w49,w189,w272,w348,w545,w552],[w49,w189,w279,w348,w552,w678],[w49,w189,w285,w348,w552,w678],[w49,w189,w348,w437,w552,w678],[w49,w189,w348,w443,w552,w678],[w49,w189,w348,w445,w519,w545],[w49,w189,w348,w445,w532,w678],[w49,w189,w348,w445,w547,w678],[w49,w189,w348,w445,w550,w678],[w49,w189,w348,w483,w552,w678],[w49,w189,w348,w493,w545,w552],[w49,w189,w352,w445,w552,w678],[w49,w189,w445,w507,w552,w678],[w49,w189,w445,w545,w552,w655],[w49,w189,w445,w552,w580,w678],[w49,w189,w493,w552,w655,w678],[w49,w193,w271,w348,w552,w678],[w49,w193,w348,w494,w552,w678],[w49,w211,w263,w348,w552,w678],[w49,w211,w272,w348,w552,w678],[w49,w272,w348,w545,w552,w611],[w49,w302,w348,w445,w611,w678],[w49,w315,w348,w493,w552,w678],[w49,w348,w445,w529,w532,w611],[w49,w348,w445,w529,w532,w655],[w49,w348,w445,w546,w552,w655],[w49,w348,w493,w552,w678,w681],[w50,w189,w348,w445,w552,w678],[w53,w78,w348,w445,w552,w611],[w53,w189,w348,w493,w552,w678],[w53,w189,w445,w552,w655,w678],[w53,w348,w445,w532,w611,w678],[w53,w348,w445,w532,w655,w678],[w53,w348,w445,w550,w601,w611],[w54,w189,w348,w445,w552,w678],[w56,w189,w348,w445,w552,w678],[w56,w343,w348,w445,w552,w611],[w56,w348,w425,w552,w611,w678]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 80) (nx := stop_x_4) (decHints stop_P 123 [0x33f3d5f23fc5f20f,0x52f53f330f21f43f,0xd2e352f30f363f33,0x2f363f53f3eb3eb9,0xb41f40fad31f31f6,0xb1b61f50f951fada,0xfab62f91b2e650f1,0xb40f941fabadab61,0x131f1d151fad2e1a,0x73f0451df60f2009,0xdf0e72f3f0df71f,0x183f0e5f3e2d0e38,0xa8f70fbdf5f98f19,0xdfdd90f80f70f93f,0xf6d16fcc06fbdfb0,0xfbda3f70f0ca0f26,0x36f31f81fed80f80,0x46fccc3f6db3feb,0x2]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w56,w348,w427,w552,w611,w678],[w56,w348,w445,w552,w655,w678],[w58,w189,w348,w493,w552,w678],[w61,w189,w249,w348,w552,w678],[w66,w113,w348,w552,w611,w678],[w66,w119,w348,w552,w611,w678],[w66,w138,w348,w552,w611,w678],[w66,w189,w265,w348,w552,w678],[w66,w189,w272,w348,w552,w678],[w66,w189,w348,w411,w552,w678],[w66,w189,w348,w420,w552,w678],[w66,w189,w348,w435,w552,w678],[w66,w189,w348,w445,w545,w552],[w66,w193,w348,w445,w552,w678],[w66,w243,w348,w552,w611,w678],[w66,w248,w348,w552,w678],[w66,w251,w348,w552,w611,w678],[w66,w265,w348,w545,w552,w611],[w66,w303,w348,w445,w611,w678],[w66,w348,w445,w549,w611,w678],[w66,w348,w445,w552,w606,w678],[w67,w348,w445,w552,w606,w678],[w67,w348,w445,w552,w611,w678],[w69,w189,w348,w458,w552,w678],[w69,w211,w348,w445,w552,w678],[w69,w303,w348,w445,w664,w678],[w70,w348,w460,w552,w611,w678],[w78,w363,w460,w552,w611,w675],[w86,w348,w445,w529,w532,w611],[w89,w189,w272,w348,w552,w678],[w89,w189,w348,w493,w552,w678],[w89,w189,w445,w552,w655,w678],[w89,w272,w348,w552,w611,w678],[w96,w348,w445,w532,w611,w678],[w98,w189,w348,w445,w552,w678],[w98,w265,w348,w552,w611,w678],[w101,w348,w363,w445,w532,w611],[w106,w363,w445,w540,w611,w675],[w110,w122,w348,w552,w611,w678],[w114,w153,w348,w519,w545,w611],[w114,w154,w348,w552,w611,w678],[w114,w167,w348,w445,w545,w611],[w114,w189,w214,w348,w552,w678],[w114,w189,w348,w445,w519,w545],[w114,w189,w348,w552,w631,w678],[w114,w302,w348,w445,w611,w678],[w114,w348,w445,w529,w532,w611],[w114,w348,w519,w552,w631,w678],[w114,w348,w545,w552,w611,w631],[w114,w348,w552,w561,w611,w678],[w119,w189,w518,w552,w611,w678],[w122,w189,w348,w552,w611,w678],[w122,w189,w348,w552,w678],[w122,w348,w519,w552,w611,w678],[w122,w348,w545,w552,w611],[w122,w348,w552,w655,w678],[w122,w363,w519,w545,w611,w675],[w138,w363,w515,w552,w611,w675],[w156,w189,w348,w445,w552,w678],[w158,w189,w348,w445,w552,w678],[w158,w348,w445,w545,w552,w611],[w167,w211,w348,w445,w552,w678],[w167,w272,w348,w363,w545,w611],[w167,w285,w348,w363,w545,w611],[w167,w348,w363,w445,w529,w611],[w167,w348,w363,w475,w545,w611],[w167,w348,w363,w493,w545,w611],[w167,w348,w445,w518,w545,w611],[w167,w348,w445,w545,w582,w611],[w167,w348,w445,w545,w611,w664],[w167,w348,w445,w552,w623,w678],[w167,w348,w458,w552,w611,w678],[w167,w363,w445,w545,w580,w611],[w169,w348,w363,w445,w545,w611],[w171,w348,w445,w532,w611,w678],[w175,w348,w445,w545,w611,w664],[w176,w189,w348,w445,w552,w678],[w176,w348,w445,w552,w611,w678],[w179,w348,w445,w552,w664,w678],[w180,w348,w445,w519,w664,w678],[w180,w348,w445,w545,w611,w664],[w186,w348,w363,w445,w547,w611],[w189,w211,w263,w348,w552,w678],[w189,w211,w272,w348,w552,w678],[w189,w211,w348,w427,w552,w678],[w189,w211,w348,w445,w545,w552],[w189,w211,w348,w445,w552,w678],[w189,w211,w348,w458,w552,w678],[w189,w211,w348,w493,w552,w678],[w189,w211,w348,w500,w552,w678],[w189,w211,w445,w552,w655,w678],[w189,w212,w348,w445,w552,w678],[w189,w216,w348,w445,w552,w678],[w189,w239,w348,w552,w611,w678],[w189,w252,w348,w445,w552,w678],[w189,w272,w348,w363,w519,w545],[w189,w272,w348,w552,w623,w678],[w189,w279,w348,w552,w611,w678],[w189,w348,w363,w445,w547,w601],[w189,w348,w363,w484,w552,w678],[w189,w348,w363,w493,w519,w545],[w189,w348,w369,w420,w552,w678],[w189,w348,w431,w552,w664,w678],[w189,w348,w445,w518,w519,w545],[w189,w348,w445,w519,w545,w664],[w189,w348,w445,w545,w552,w623],[w189,w348,w445,w552,w554,w678],[w189,w348,w445,w552,w624,w678],[w189,w348,w458,w519,w552,w678],[w189,w348,w458,w545,w552,w611],[w189,w363,w445,w519,w545,w655],[w189,w363,w445,w545,w580,w611],[w193,w212,w348,w445,w552,w678],[w193,w348,w363,w445,w519,w545],[w193,w348,w445,w552,w623,w678],[w193,w348,w458,w552,w611,w678],[w197,w204,w348,w445,w552,w611],[w204,w348,w445,w519,w545,w664],[w204,w348,w445,w549,w611,w664],[w204,w348,w445,w552,w611,w660],[w205,w348,w445,w552,w623,w678],[w205,w348,w458,w552,w611,w678],[w206,w348,w445,w552,w611,w664],[w207,w264,w545,w552,w611,w675],[w207,w427,w545,w552,w611,w675],[w209,w348,w363,w445,w532,w678],[w209,w348,w363,w493,w552,w678],[w209,w348,w363,w499,w552,w678],[w209,w348,w445,w552,w664,w678],[w209,w355,w445,w552,w611,w678],[w209,w363,w445,w545,w552,w611],[w209,w363,w493,w552,w611,w678],[w209,w363,w499,w552,w611,w678],[w210,w348,w445,w552,w611,w678],[w211,w263,w348,w552,w611,w678],[w211,w272,w348,w552,w611,w678],[w211,w315,w348,w445,w552,w678],[w211,w348,w427,w552,w611,w678],[w211,w348,w445,w519,w552,w678],[w211,w348,w445,w545,w552,w611],[w211,w348,w445,w552,w655,w678],[w211,w348,w445,w552,w678,w681],[w211,w348,w445,w552,w678,w689],[w212,w348,w445,w552,w611,w678],[w217,w348,w445,w552,w664,w678],[w223,w348,w363,w493,w552,w678],[w223,w348,w445,w552,w664,w678],[w229,w297,w348,w363,w445,w611],[w229,w348,w363,w445,w545,w611],[w231,w348,w363,w445,w611,w678]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 80) (nx := stop_x_4) (decHints stop_P 176 [0x2cb2e3fcbd3f56f2,0xbf3fb0f2ab24cb0f,0xfed51f14f0004f2a,0xf19abab21e114f04,0xebb81df324fb8fc3,0xf3b3fc8f34fab9d0,0xf56f66f0c0f82f50,0xf76f91f0ab44fd3,0xbd3f020b0fcbc0fc,0x1b86f6600d51df62,0xf00660e06686f62e,0x1fabf5fa3f160f86,0xf0266f2370f654fa,0xf298f0cc654feb93,0xf80ff5f0c0c92fa8,0xb0df22d0fabcb080,0xfabab2b2b0c81dff,0xeab66fab9d0ffb0d,0xebddab93fedabdd0,0x2ab8b1dbda1feb1d,0x3f20f8bcd0be0f02,0x62f0e220fd5fc5f2,0x6f90fab90fa3fab2,0x1d226f16f71f0]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w235,w348,w445,w552,w611,w678],[w237,w239,w348,w552,w611,w678],[w239,w348,w519,w552,w611,w678],[w239,w348,w545,w552,w611],[w242,w348,w363,w445,w545,w611],[w242,w348,w518,w552,w611,w678],[w243,w348,w518,w545,w611],[w248,w348,w363,w445,w519,w545],[w248,w348,w518,w519,w552,w678],[w248,w348,w518,w545,w552,w611],[w249,w348,w445,w519,w552,w678],[w249,w348,w445,w545,w552,w611],[w255,w348,w518,w552,w611,w678],[w260,w348,w518,w552,w611,w678],[w265,w348,w515,w552,w611,w678],[w265,w348,w518,w519,w545,w611],[w265,w363,w445,w545,w580,w611],[w265,w518,w552,w580,w611,w678],[w266,w348,w518,w552,w611,w678],[w267,w348,w518,w552,w611,w678],[w271,w348,w354,w552,w611,w678],[w272,w348,w358,w552,w611,w678],[w272,w348,w363,w519,w545,w611],[w272,w348,w363,w547,w611,w678],[w272,w348,w519,w552,w664,w678],[w272,w348,w545,w552,w611,w664],[w272,w363,w552,w580,w611,w678],[w273,w348,w363,w552,w611,w678],[w275,w348,w363,w552,w611,w678],[w276,w348,w363,w552,w611,w678],[w277,w348,w358,w552,w611,w678],[w279,w348,w552,w611,w678],[w285,w363,w552,w580,w611,w678],[w289,w297,w348,w363,w445,w611],[w289,w303,w348,w445,w664,w678],[w289,w348,w363,w445,w545,w611],[w289,w348,w445,w552,w664,w678],[w297,w302,w348,w363,w445,w611],[w297,w303,w348,w445,w611,w664],[w297,w348,w363,w445,w602,w611],[w297,w348,w445,w519,w664,w678],[w298,w303,w348,w363,w445,w611],[w299,w303,w348,w363,w445,w611],[w299,w348,w363,w445,w611],[w301,w343,w348,w363,w445,w611],[w302,w343,w348,w363,w445,w611],[w302,w348,w356,w363,w445,w611],[w302,w348,w445,w518,w611,w678],[w302,w348,w445,w611,w664,w678],[w303,w327,w348,w445,w664,w678],[w303,w343,w348,w445,w611,w664],[w303,w348,w445,w519,w664,w678],[w303,w348,w445,w545,w611,w664],[w303,w348,w445,w611,w623,w678],[w303,w348,w445,w639,w664,w678],[w303,w348,w458,w552,w611,w678],[w303,w348,w458,w611,w678],[w315,w348,w363,w493,w519,w678],[w315,w348,w445,w519,w664,w678],[w315,w348,w445,w552,w623,w678],[w315,w348,w458,w552,w611,w678],[w316,w348,w363,w445,w611,w681],[w316,w348,w363,w493,w611,w678],[w316,w348,w445,w611,w664,w678],[w323,w348,w445,w519,w545,w664],[w323,w348,w445,w550,w664,w678],[w323,w363,w445,w545,w580,w611],[w327,w343,w348,w445,w552,w664],[w327,w348,w363,w445,w549,w611],[w327,w348,w445,w545,w552,w664],[w327,w348,w445,w552,w623,w678],[w327,w348,w445,w571,w664,w678],[w327,w348,w458,w552,w611,w678],[w327,w348,w461,w552,w611,w678],[w343,w348,w445,w519,w545,w664],[w343,w363,w445,w545,w580,w611],[w345,w363,w445,w532,w611,w678],[w348,w352,w445,w552,w623,w678],[w348,w352,w458,w552,w611,w678],[w348,w354,w494,w552,w611,w678],[w348,w358,w445,w532,w611,w678],[w348,w360,w445,w532,w611,w678],[w348,w363,w376,w445,w552,w611],[w348,w363,w400,w445,w519,w545],[w348,w363,w431,w519,w545,w611],[w348,w363,w445,w519,w529,w611],[w348,w363,w445,w519,w529,w655],[w348,w363,w445,w519,w545,w631],[w348,w363,w445,w519,w545,w640],[w348,w363,w445,w519,w545,w654],[w348,w363,w445,w519,w546,w655],[w348,w363,w445,w522,w545,w611],[w348,w363,w445,w524,w545,w611],[w348,w363,w445,w526,w545,w611],[w348,w363,w445,w529,w531,w611],[w348,w363,w445,w529,w532,w611],[w348,w363,w445,w529,w580,w611],[w348,w363,w445,w530,w611,w678],[w348,w363,w445,w531,w545,w611],[w348,w363,w445,w532,w546,w611],[w348,w363,w445,w532,w605,w678],[w348,w363,w445,w532,w606,w678],[w348,w363,w445,w532,w611,w650],[w348,w363,w445,w535,w538,w611],[w348,w363,w445,w536,w611,w678],[w348,w363,w445,w545,w574,w611],[w348,w363,w445,w545,w579,w611],[w348,w363,w491,w552,w611,w678],[w348,w363,w492,w552,w611,w678],[w348,w363,w493,w547,w611,w678],[w348,w368,w445,w552,w611,w678],[w348,w385,w445,w552,w664,w678],[w348,w420,w515,w552,w611,w678],[w348,w431,w519,w552,w664,w678],[w348,w431,w545,w552,w611,w664],[w348,w445,w518,w529,w532,w611],[w348,w445,w519,w552,w624,w678],[w348,w445,w524,w552,w664,w678],[w348,w445,w529,w532,w581,w611],[w348,w445,w529,w532,w582,w611],[w348,w445,w529,w532,w611,w664],[w348,w445,w532,w552,w623,w678],[w348,w445,w532,w623,w678],[w348,w445,w537,w611,w660,w678],[w348,w445,w545,w552,w611,w624],[w348,w445,w545,w552,w639,w664],[w348,w445,w549,w601,w611,w664],[w348,w445,w549,w611,w623,w678],[w348,w445,w550,w623,w678],[w348,w445,w552,w567,w664,w678],[w348,w445,w552,w601,w611,w660],[w348,w445,w552,w606,w622,w678],[w348,w445,w552,w606,w623,w678],[w348,w445,w552,w611,w621,w678],[w348,w445,w571,w639,w664,w678],[w348,w450,w552,w611,w649],[w348,w450,w552,w611,w649,w655],[w348,w453,w552,w611,w678],[w348,w454,w552,w611,w678],[w348,w455,w552,w611,w678],[w348,w456,w552,w611,w678],[w348,w457,w552,w613,w678],[w348,w458,w519,w552,w655,w678],[w348,w458,w532,w611,w678],[w348,w458,w549,w611,w678],[w348,w458,w550,w611,w678],[w348,w458,w551,w611,w678],[w348,w458,w552,w606,w611,w678],[w348,w458,w552,w606,w678],[w348,w458,w552,w611,w649]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 80) (nx := stop_x_4) (decHints stop_P 180 [0x2b1f682f60e182f2,0xb11ab66b1fb1f34f,0xda2fc8fa2f8b04fa,0x44f44fa2f14fb1fe,0xb1f82f73fdc096f1,0xd81dfb2fabb2fa2f,0xf0ed0fa1f73f1b2f,0xf4e0df354fadeda1,0xfb6f33cdcd3a6fa6,0x33120f660e11d3a6,0x40f140f19cde0f1d,0x90f8b92f41f61f11,0x1df021df26f021df,0x91f30bcd23f0bb5,0xc2f8b64f92f0981f,0x7c7c0e8bc0f3ebeb,0xf60f26d43feb374f,0xbdbdb74f84fc2fc2,0x121df121df72febe,0x2fbb74f84f21f76f,0xdb100380df380df7,0x100912d2ddbdbe5f,0x36fdd0df90091919,0x91000e2d190e133f,0x83f19100]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w348,w458,w552,w613,w678],[w348,w459,w552,w606,w611,w678],[w348,w459,w552,w606,w678],[w348,w460,w552,w601,w611,w689],[w348,w481,w518,w552,w611,w678],[w348,w481,w518,w552,w678],[w348,w490,w518,w552,w611,w678],[w350,w363,w445,w532,w611,w678],[w363,w400,w445,w552,w580,w678],[w363,w445,w519,w545,w624,w675],[w363,w460,w550,w601,w611,w675]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 80) (nx := stop_x_4) (decHints stop_P 24 [0x5ccbc3f46f910091,0x61d8f5cd51df1e3f,0x6f84f64f63f3f3f1,0x4]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ (stop_d_5_1 ++ (stop_d_5_2 ++ stop_d_5_3)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 (LevelN_append stop_l_5_2 stop_l_5_3)))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 461 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w0,w348,w458,w552,w611,w678],[w1,w122,w363,w552,w611,w675,w678],[w2,w49,w189,w348,w445,w552,w678],[w2,w272,w348,w363,w552,w611,w678],[w2,w348,w363,w375,w445,w552,w611],[w2,w348,w363,w493,w552,w611,w678],[w5,w66,w348,w445,w552,w611,w678],[w5,w204,w348,w445,w552,w611,w664],[w5,w303,w348,w363,w445,w611],[w5,w327,w348,w363,w445,w552,w611],[w5,w348,w363,w445,w532,w611,w678],[w5,w348,w445,w552,w601,w611,w664],[w5,w348,w445,w552,w611,w623,w678],[w5,w348,w458,w552,w611,w678],[w6,w272,w348,w363,w552,w611,w678],[w6,w303,w348,w363,w445,w611],[w6,w327,w348,w363,w445,w552,w611],[w6,w348,w363,w445,w532,w611,w678],[w9,w49,w189,w348,w445,w552,w678],[w10,w363,w445,w538,w611,w675],[w11,w348,w363,w445,w532,w611],[w11,w348,w363,w445,w532,w611,w655],[w11,w348,w363,w445,w532,w611,w678],[w11,w348,w363,w445,w552,w611,w655],[w12,w73,w363,w445,w540,w611,w675],[w12,w359,w445,w540,w611,w675],[w12,w363,w438,w540,w611,w675],[w12,w363,w445,w527,w611,w675],[w12,w363,w445,w535,w611,w675],[w13,w30,w348,w363,w445,w552,w611],[w13,w31,w363,w445,w552,w611,w647],[w13,w42,w189,w363,w445,w552,w611],[w13,w49,w189,w348,w445,w552],[w13,w49,w189,w348,w445,w552,w611],[w13,w49,w189,w348,w445,w552,w678],[w13,w49,w204,w348,w445,w552,w611],[w13,w49,w207,w445,w552,w611,w675],[w13,w68,w363,w445,w552,w611,w675],[w13,w74,w189,w348,w363,w445,w552],[w13,w114,w153,w348,w552,w611],[w13,w114,w153,w348,w552,w611,w678],[w13,w114,w189,w348,w445,w552,w611],[w13,w114,w204,w348,w445,w552,w611],[w13,w122,w363,w552,w611,w675],[w13,w122,w363,w552,w611,w675,w678],[w13,w136,w363,w552,w611,w675],[w13,w186,w348,w363,w445,w552,w611],[w13,w189,w272,w348,w363,w552,w611],[w13,w189,w348,w363,w445,w552,w601],[w13,w189,w348,w363,w493,w552,w611],[w13,w189,w348,w445,w518,w552,w611],[w13,w189,w348,w445,w552,w611,w664],[w13,w189,w363,w445,w552,w611,w655],[w13,w193,w348,w363,w445,w552,w611],[w13,w204,w303,w348,w363,w445,w611],[w13,w204,w348,w445,w518,w552,w611],[w13,w204,w348,w445,w552,w611,w664],[w13,w207,w445,w552,w611,w675],[w13,w222,w348,w363,w445,w552,w611],[w13,w248,w348,w363,w445,w552,w611],[w13,w251,w348,w363,w445,w552,w611],[w13,w265,w348,w518,w552,w611],[w13,w265,w348,w518,w552,w611,w678],[w13,w266,w348,w363,w445,w552,w611],[w13,w272,w348,w363,w552,w611],[w13,w272,w348,w363,w552,w611,w678],[w13,w297,w348,w363,w445,w611],[w13,w323,w348,w445,w552,w611,w664],[w13,w323,w363,w445,w552,w611,w655],[w13,w325,w348,w363,w445,w552,w611],[w13,w327,w348,w363,w445,w552,w611],[w13,w343,w348,w445,w552,w611,w664],[w13,w348,w363,w375,w445,w552,w611],[w13,w348,w363,w377,w445,w552,w611],[w13,w348,w363,w400,w445,w552,w611],[w13,w348,w363,w404,w445,w552,w611],[w13,w348,w363,w431,w552,w611],[w13,w348,w363,w431,w552,w611,w678],[w13,w348,w363,w445,w552,w611,w631],[w13,w348,w363,w445,w552,w611,w638],[w13,w348,w363,w445,w552,w611,w639],[w13,w348,w363,w445,w552,w611,w640],[w13,w348,w363,w445,w552,w611,w649],[w13,w348,w363,w445,w552,w611,w653],[w13,w348,w363,w445,w552,w611,w654],[w13,w353,w363,w445,w552,w611,w656],[w13,w363,w445,w452,w552,w611,w675],[w13,w363,w445,w552,w601,w611,w646],[w13,w363,w445,w552,w611,w620,w675],[w13,w363,w445,w552,w611,w624,w675],[w13,w363,w458,w552,w611,w635,w675],[w13,w363,w460,w552,w601,w611,w675],[w14,w42,w348,w445,w552,w664,w678],[w14,w49,w189,w348,w445,w552,w678],[w14,w49,w343,w348,w445,w552,w611],[w14,w49,w348,w356,w445,w552,w611],[w14,w49,w348,w427,w552,w611,w678],[w14,w49,w348,w445,w552,w655,w678],[w14,w49,w348,w458,w552,w611,w678],[w14,w61,w114,w348,w552,w611,w678],[w14,w66,w348,w445,w552,w611,w678],[w14,w114,w153,w348,w552,w611,w678],[w14,w114,w343,w348,w445,w552,w611],[w14,w120,w348,w445,w552,w611,w678],[w14,w122,w363,w552,w611,w675,w678],[w14,w138,w348,w363,w445,w552,w611],[w14,w138,w363,w518,w552,w611,w675],[w14,w138,w363,w552,w670,w675],[w14,w222,w348,w363,w445,w552,w611],[w14,w265,w348,w518,w552,w611,w678],[w14,w272,w348,w363,w552,w611,w678],[w14,w323,w348,w445,w552,w664,w678],[w14,w324,w348,w363,w445,w552,w611],[w14,w339,w348,w445,w552,w611,w678],[w14,w343,w348,w445,w518,w552,w611],[w14,w343,w348,w445,w552,w611,w664],[w14,w348,w363,w375,w445,w552,w611],[w14,w348,w363,w400,w445,w552,w678],[w14,w348,w363,w404,w445,w552,w611],[w14,w348,w363,w427,w552,w611,w678],[w14,w348,w363,w431,w552,w611,w678],[w14,w348,w363,w445,w532,w611,w678],[w14,w348,w363,w445,w552,w611,w649],[w14,w348,w363,w445,w552,w631,w678],[w14,w348,w420,w518,w552,w611,w678],[w14,w348,w445,w552,w611,w623,w678],[w14,w348,w445,w552,w623,w678],[w14,w348,w458,w552,w611,w678],[w14,w363,w445,w538,w611,w675],[w14,w363,w445,w552,w611,w645,w647],[w15,w348,w445,w552,w611,w623,w678],[w18,w49,w348,w445,w552,w611],[w18,w49,w348,w445,w552,w655],[w18,w49,w348,w445,w552,w655,w678],[w18,w114,w348,w445,w552,w611],[w18,w189,w348,w363,w445,w552,w611],[w18,w323,w348,w363,w445,w552,w611],[w18,w323,w348,w363,w445,w552,w655],[w18,w348,w357,w445,w552,w611,w655],[w18,w348,w363,w445,w519,w552,w655],[w18,w348,w363,w445,w532,w552,w611],[w18,w348,w363,w445,w532,w611],[w18,w348,w363,w445,w532,w611,w678],[w18,w348,w363,w445,w552,w601,w655],[w18,w348,w363,w445,w552,w611,w649],[w18,w348,w363,w449,w552,w611,w655],[w18,w348,w445,w518,w552,w611],[w20,w348,w445,w552,w611,w649],[w20,w348,w445,w552,w611,w649,w655],[w21,w356,w363,w445,w538,w611,w678]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 461) (nx := stop_x_5) (decHints stop_P 766 [0x9e8f900eab0e02e1,0x4fb12df9d0091100,0xdf21f33f402df2b9,0x1b9b2e03dfcb08d2,0xf0f8f8b020ccf21f,0x1fd92dfdcf19f109,0x129f6e2df0e150f5,0x151f663e1181df1e,0x1df50f003df081df,0xdf0d13dfa4f0cc75,0xbbe33df0a33df123,0x43df0b33dfab02,0x10e21e172f143df,0x3df910eab11643df,0xfecf10253df099c4,0x7d2df2d194e1053d,0xe8c1e33e15e2df10,0x39f023df00ccdc10,0x3fc8f0edbad38e41,0xfbd70f04fb3f14f8,0x3f33dbdb43fb0ff0,0xc3fdbdb3f3f371fe,0xc3f61fdb223df40f,0xf0803df953dfdbdb,0xbd3101df00ccd03d,0xd7d436d6b6b41feb,0xe47d0e40edb3e47,0xe42e8b6e4db40e7d,0x684febebdb40e8b6,0xf99a3f9119b1f53f,0xf99d8f9c0f86f960,0xf93f9f5f7db6fa2,0x7b96f7d66f973f16,0x90f1e644f6911d3f,0xab56f9a1f1b2f0e6,0x4fdd55e0f6680f66,0x1dfb4fb4f06f61eb,0x7d0e4516f501df50,0x30f66ab6b6b0b40e,0xc0fa6f6681dfcdab,0xf92fab6501df7d99,0x23f6e71df8b6ab86,0xb99d5f8bcd7d98f6,0xc5f6ab6b6b60f6b6,0xf81f8b91f66ab669,0xb0b482f7d4452f36,0x611654fed9d0f696,0x6d0f6abab44fab0e,0xec2dfa8f0eab11ab,0x1b1b54f11ed6b2f0,0xf5fcd634f660b0e6,0x64e33e2df30e131b,0xf9319b1fa2f120f6,0xe198b1e10b20f52,0xf169974f11663e9,0x6b6b96b936f998b9,0xf6b6b9eb116b6b11,0xf7b24f34a71df4c2,0xfd2fb8f46fe5f476,0xf49f2b94f1c6f3fc,0x83b0e6f0422df8d6,0xb104cc1f880259f0,0xb3b64f203b0e03b3,0x3f69f0e42df20803,0xf064f208022079f6,0x52df6d0df6d0dff6,0x550e400451dff6ff,0xf11e6d0df0b0e40b,0xac2df00fc2df671d,0xc1d2df009d2df69f,0xb19c80210ad6fd,0xfcf007f1080210e,0x4f0df100ccc03df,0x4fc23df00263f031,0x2f903df01028f6f6,0x11e380df0e272f7,0x3df10e380df79f0,0x2d89f02d1e8012da,0x1e2d002de6f0012e,0x1f0e72f02003e410,0xa9f2e099f00335e0,0x1f07e1df09e1df00,0xf2e0a9f3e01117f4,0xb9f1ed1f0104c0c1,0xf0df00c9f1e0300e,0xfaa9f03f0df31e03,0x1951dfbe1dfa951d,0xf613df3ce1df0e01,0x13df6d137c7cae1d,0xf6d027fce1df030f,0xe0db0e0aae1f0f0,0x1df1e1f00cc751df,0xf0df103e1f6b6b8e,0xe1df4f0df3301004,0xdf05eac327f6b6b7,0xe11e0ac0e0aa3f0,0xe11e01b1b343df1b,0x1df0e0443df0edb0,0xedb1f]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w21,w363,w445,w538,w611,w678],[w26,w348,w445,w552,w611,w678],[w27,w348,w363,w445,w552,w611,w678],[w28,w348,w363,w445,w552,w611],[w28,w348,w363,w445,w552,w611,w649],[w28,w348,w363,w445,w552,w611,w655],[w28,w348,w363,w445,w552,w611,w678],[w35,w303,w348,w363,w445,w611,w678],[w36,w348,w363,w445,w552,w611,w678],[w39,w49,w348,w445,w552,w611,w678],[w39,w363,w458,w552,w611,w675,w678],[w42,w189,w348,w363,w493,w552,w678],[w42,w189,w348,w445,w552,w664,w678],[w42,w189,w363,w445,w545,w552,w611],[w42,w189,w363,w493,w552,w611,w678],[w44,w189,w363,w445,w552,w611,w678],[w44,w348,w445,w552,w611,w664,w678],[w45,w348,w363,w445,w552,w611,w678],[w45,w348,w363,w445,w552,w655,w678],[w46,w348,w458,w552,w611,w678],[w47,w348,w445,w552,w613,w678],[w48,w348,w445,w552,w611,w678],[w49,w56,w348,w445,w552,w611,w678],[w49,w61,w189,w348,w445,w552,w678],[w49,w69,w189,w348,w445,w552,w678],[w49,w132,w348,w445,w552,w678],[w49,w148,w189,w348,w445,w552,w678],[w49,w153,w189,w348,w445,w552,w678],[w49,w167,w189,w348,w445,w552,w678],[w49,w167,w348,w445,w552,w611,w678],[w49,w184,w277,w363,w552,w675,w678],[w49,w184,w348,w445,w552,w611,w678],[w49,w189,w211,w348,w445,w552,w678],[w49,w189,w272,w348,w363,w552,w678],[w49,w189,w272,w348,w445,w552,w678],[w49,w189,w272,w348,w552,w611,w678],[w49,w189,w272,w348,w552,w678],[w49,w189,w315,w348,w445,w552,w678],[w49,w189,w348,w411,w445,w552,w678],[w49,w189,w348,w420,w445,w552,w678],[w49,w189,w348,w427,w445,w552,w678],[w49,w189,w348,w427,w552,w611,w678],[w49,w189,w348,w427,w552,w678],[w49,w189,w348,w445,w519,w552,w678],[w49,w189,w348,w445,w545,w552],[w49,w189,w348,w445,w545,w552,w611],[w49,w189,w348,w445,w552,w655,w678],[w49,w189,w348,w445,w552,w678,w681],[w49,w189,w348,w445,w552,w678,w689],[w49,w189,w348,w458,w552,w611,w678],[w49,w189,w348,w458,w552,w678],[w49,w189,w348,w493,w552,w611,w678],[w49,w189,w348,w493,w552,w678],[w49,w189,w445,w552,w655,w678],[w49,w193,w348,w445,w552,w611,w678],[w49,w193,w348,w445,w552,w678],[w49,w205,w348,w445,w552,w611,w678],[w49,w207,w445,w545,w552,w611,w675],[w49,w211,w348,w445,w552,w611,w678],[w49,w211,w348,w445,w552,w678],[w49,w248,w348,w445,w552,w678],[w49,w272,w348,w552,w611,w678],[w49,w303,w348,w445,w552,w611,w678],[w49,w303,w348,w445,w611,w678],[w49,w315,w348,w445,w552,w611,w678],[w49,w323,w445,w552,w655,w678],[w49,w327,w348,w445,w552,w611,w678],[w49,w348,w349,w445,w552,w611,w678],[w49,w348,w352,w445,w552,w611,w678],[w49,w348,w367,w445,w552,w611,w678],[w49,w348,w394,w445,w552,w611,w678],[w49,w348,w427,w512,w552,w611,w678],[w49,w348,w427,w552,w611,w678,w686],[w49,w348,w427,w552,w655,w678],[w49,w348,w428,w552,w611,w678],[w49,w348,w437,w552,w611,w678],[w49,w348,w440,w552,w611,w678],[w49,w348,w441,w552,w611,w678],[w49,w348,w444,w552,w611,w678],[w49,w348,w445,w507,w552,w611,w678],[w49,w348,w445,w519,w552,w655,w678],[w49,w348,w445,w532,w611,w678],[w49,w348,w445,w532,w655,w678],[w49,w348,w445,w549,w611,w678],[w49,w348,w445,w550,w611,w678],[w49,w348,w445,w551,w611,w678],[w49,w348,w445,w552,w605,w611,w678],[w49,w348,w445,w552,w606,w611,w678],[w49,w348,w445,w552,w606,w678],[w49,w348,w445,w552,w611,w649],[w49,w348,w445,w552,w613,w678],[w49,w348,w445,w552,w614,w678],[w49,w348,w445,w552,w640,w678],[w49,w348,w445,w552,w649,w655],[w49,w348,w445,w552,w654,w678],[w49,w348,w445,w552,w662,w678],[w49,w348,w445,w552,w669,w678],[w49,w348,w458,w552,w655,w678],[w49,w374,w427,w552,w611,w678],[w51,w348,w445,w552,w611,w678],[w52,w348,w445,w552,w606,w611,w678],[w52,w348,w445,w552,w606,w678],[w53,w78,w363,w445,w552,w611,w675],[w53,w182,w426,w552,w611,w675,w678],[w53,w189,w348,w445,w552,w611,w678],[w53,w189,w348,w445,w552,w678],[w53,w208,w445,w552,w611,w675,w678],[w53,w348,w426,w552,w611,w678],[w53,w348,w445,w552,w601,w611,w689],[w53,w348,w445,w552,w605,w611,w678],[w53,w348,w445,w552,w611,w655,w678],[w53,w348,w445,w552,w655,w678],[w53,w348,w460,w552,w611,w678],[w53,w363,w445,w550,w601,w611,w675],[w53,w374,w445,w552,w611,w678],[w54,w348,w445,w552,w611,w678],[w55,w363,w445,w552,w611,w675],[w56,w348,w445,w552,w601,w611,w678],[w56,w348,w445,w552,w611,w678],[w56,w363,w425,w552,w611,w675,w678],[w56,w363,w427,w552,w611,w675,w678],[w57,w327,w348,w445,w552,w611,w678],[w61,w114,w189,w348,w552,w611,w678],[w61,w114,w189,w348,w552,w678],[w61,w114,w348,w552,w655,w678],[w61,w348,w358,w445,w552,w611,w678],[w66,w138,w363,w552,w611,w675,w678],[w66,w189,w348,w445,w552,w611,w678],[w66,w189,w348,w445,w552,w678],[w66,w204,w348,w445,w552,w611,w678],[w66,w265,w348,w552,w611,w678],[w66,w323,w348,w445,w552,w611,w678],[w66,w343,w348,w445,w552,w611,w678],[w66,w348,w369,w445,w552,w611,w678],[w66,w348,w420,w552,w611,w678],[w66,w348,w435,w552,w611,w678],[w66,w348,w445,w552,w601,w611,w678],[w66,w348,w445,w552,w611,w617,w678],[w66,w348,w445,w552,w611,w678,w680],[w66,w348,w445,w552,w611,w678,w683],[w66,w348,w445,w552,w655,w678],[w68,w348,w445,w552,w611,w678],[w69,w114,w189,w348,w445,w552,w678],[w69,w189,w272,w348,w363,w552,w678],[w69,w189,w348,w363,w493,w552,w678],[w69,w189,w348,w445,w518,w552,w678],[w69,w189,w348,w445,w552,w664,w678],[w69,w193,w348,w363,w445,w552,w678],[w69,w204,w348,w445,w552,w664,w678],[w69,w323,w348,w445,w552,w664,w678]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 461) (nx := stop_x_5) (decHints stop_P 972 [0x20e100db37f1ea0a,0x1ebeb0e10910e00e,0x9f57feb11d9f47f1,0x4febebf9feb31dbe,0x1d4f91367f103ebc,0x2df0b4a2df7d4f7b,0x18a2df0b0af77f98,0xb6b6b021481df1af,0xe1d2f01d2f002100,0xe10091e1001e9003,0x1009114e0943df00,0x59f3b9111e00e20e,0xfe32df2b2b0e0200,0xe10012e0931df87,0xdff1f062df771df,0x2df272df1162df8f,0x1dfe4f2af2b97f36,0xdf02d62df372dfcf,0xdfd72df0883b5df1,0x6a7f2b3af0c0a72,0xaf02782dfda2df2b,0x2b2ba7fb7f972df3,0x4afea2dfc0fc7f00,0xb5af2bf1f2b2bd8f,0xb0e1a72df10022b2,0xdfe7f91a7fd7f002,0x16af97f1fa0df292,0xf7af1f4f1e1b72df,0xb2df910e9cf1dfc7,0xf1dff7f05f392df1,0x4c2b2df96aff4f9d,0x5f3b2dfa9f1902f0,0x98af3d4b2df908f1,0xb0e1d72df100200c,0xc91b7f2b0019912,0xf2be72df0c25f02b,0x4f2b8f0df4c25fd7,0x86f7af21f15f4afe,0x4f0011025f009af0,0x992df5b2df0060ff,0x112df1e1692df102,0xf05f01f92df91aaf,0xc5af0c0048b2a2d,0xe192e135f101100c,0x12e091212df0c1,0xbcb00bd2df0090e1,0xff5ff7f8f0df2e0c,0xdf8c0e166f193f2d,0x1e166f18c118c4f2,0x10e02e193f18f2df,0x31c33dc403df3009,0x99baf94fa03df0e,0xcba11dfab1000e2b,0xdf651df103d04c4c,0xe100910e014e0651,0x89f00339112e0200,0xe101f01f0049f2e0,0xe19112e0743df00,0xe19112e0843df0,0xf1f0e4ccb9112e02,0xa4f8b8bdd0dfeb4c,0x43df005f0df5f0df,0xe0ac0dfac0df00b,0x40f712df90e002f,0x61fcaf990e002f3e,0xdafc43dfdaf0e100,0xf0033bb194e16b11,0x1f01f008af4e0ea,0x9114e0e8f00e100,0x5c0e16b6becf83b0,0x191106b115c053df,0x7f2e11e0153df00e,0x9116e0253df02e15,0x13e09114e098e100,0x910015e0100f9f10,0x1df114e0910016e0,0x10201e900110e087,0xe17b7b3e0910e01,0xb0353df9111e00e2,0xb115c453df5c1e16,0x2df70bf0faf90e16,0xdfe2f1b3b2b2b15b,0xb1b1bf1e2f0e1182,0x3df91e10e3b0e191,0x4c3b3b0bf122df55,0xf0e1bb192bfe2f1e,0xe18e1df10e945fe2,0xdf94e13b222e91b2,0x3440077122df0c53,0x1f1039f1e022003,0xb3303b3b001e401f,0xf3b03b3b522df1e3,0x1e01f422dfc6fc1,0xdf059f002522df02,0x60200c952dfdc503,0x922df052df63bf2b,0x1e0d52df0066002b,0xc4bf21800660e06,0x2df0c2b18f002b2b,0x2df1e2b0018f2b28,0x2bf22df2bd22dfe2,0x2198f5bf2b132df,0xbd2df00832df8b,0xe0432df020e0cbcb,0x2df0632df0532df1,0xb2012ba8f732dfd2,0x32df02010a23df02,0xbcb2b2200cb2b003,0xf018f0b22df02e2c,0xf831df4bf0e0831d,0x2e089f00cbcb831d,0x31df0132df0a22df,0x1731df731df22e07,0xc4e0201208201208,0xdf004c2e04c002b4,0x3b1b1b00a31dfa31,0x13b1b3b2e1b0011e,0x31df0abab0d3f1b1,0x931dfabab6981df9,0xf6bf8b06b2dfab00,0xe32d]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w69,w343,w348,w445,w552,w664,w678],[w70,w189,w348,w363,w445,w552,w678],[w70,w343,w348,w363,w445,w552,w611],[w70,w363,w445,w552,w611,w646,w678],[w70,w363,w460,w552,w611,w675,w678],[w73,w363,w445,w535,w540,w611,w675],[w74,w189,w348,w363,w493,w552,w678],[w74,w189,w348,w445,w552,w664,w678],[w74,w348,w458,w552,w611,w678],[w78,w348,w363,w445,w552,w601,w611],[w78,w348,w363,w445,w552,w611],[w100,w348,w363,w445,w611,w649],[w100,w348,w363,w445,w611,w649,w678],[w104,w363,w445,w538,w611,w675,w678],[w105,w363,w445,w535,w540,w611,w675],[w105,w363,w445,w540,w611,w675,w678],[w107,w348,w363,w445,w532,w611,w678],[w109,w348,w363,w445,w552,w611,w678],[w110,w122,w363,w552,w611,w675,w678],[w113,w348,w518,w552,w611,w678],[w114,w153,w189,w348,w552,w611,w678],[w114,w153,w348,w519,w552,w611,w678],[w114,w153,w348,w545,w552,w611],[w114,w167,w348,w445,w552,w611,w678],[w114,w189,w272,w348,w552,w611,w678],[w114,w189,w348,w445,w519,w552,w678],[w114,w189,w348,w445,w545,w552,w611],[w114,w193,w348,w445,w552,w611,w678],[w114,w205,w348,w445,w552,w611,w678],[w114,w303,w348,w445,w552,w611,w678],[w114,w303,w348,w445,w611,w678],[w114,w315,w348,w445,w552,w611,w678],[w114,w327,w348,w445,w552,w611,w678],[w114,w348,w352,w445,w552,w611,w678],[w114,w348,w367,w552,w611,w678],[w114,w348,w445,w519,w552,w655,w678],[w114,w348,w445,w532,w611,w678],[w114,w348,w445,w549,w611,w678],[w114,w348,w445,w550,w611,w678],[w114,w348,w445,w552,w606,w611,w678],[w114,w348,w445,w552,w606,w678],[w114,w348,w445,w552,w611,w649],[w114,w348,w445,w552,w613,w678],[w114,w348,w552,w611,w631,w678],[w115,w189,w348,w445,w552,w611,w678],[w116,w348,w445,w552,w611,w678],[w117,w189,w272,w348,w552,w611,w678],[w119,w189,w363,w445,w552,w611,w678],[w119,w348,w518,w552,w611,w678],[w120,w189,w348,w445,w552,w611,w678],[w120,w189,w348,w445,w552,w678],[w120,w348,w445,w552,w655,w678],[w122,w348,w552,w611,w678],[w122,w363,w519,w552,w611,w675,w678],[w122,w363,w545,w552,w611,w675],[w132,w348,w518,w552,w611,w678],[w136,w363,w545,w552,w611,w675],[w138,w348,w518,w552,w611,w678],[w145,w348,w363,w445,w552,w611,w678],[w149,w348,w363,w445,w552,w611,w678],[w151,w348,w358,w445,w552,w611,w678],[w153,w348,w358,w445,w552,w611,w678],[w154,w348,w363,w445,w552,w611,w678],[w155,w348,w445,w552,w611,w678],[w158,w348,w445,w552,w611,w678],[w159,w348,w445,w552,w611,w678],[w167,w189,w348,w363,w445,w545,w611],[w167,w272,w348,w363,w552,w611,w678],[w167,w285,w348,w363,w552,w611,w678],[w167,w315,w348,w363,w445,w611,w678],[w167,w348,w363,w445,w532,w611,w678],[w167,w348,w363,w475,w552,w611,w678],[w167,w348,w363,w493,w552,w611,w678],[w167,w348,w445,w518,w552,w611,w678],[w167,w348,w445,w552,w582,w611,w678],[w167,w348,w445,w552,w611,w664,w678],[w167,w363,w445,w552,w580,w611,w678],[w168,w348,w363,w445,w552,w611,w678],[w169,w348,w363,w445,w552,w611,w678],[w170,w348,w363,w445,w552,w611,w678],[w173,w348,w445,w552,w611,w664,w678],[w174,w348,w363,w445,w552,w611,w649],[w175,w348,w363,w445,w545,w611],[w175,w348,w363,w445,w552,w601,w611],[w175,w348,w445,w552,w611,w664,w678],[w179,w348,w363,w445,w552,w611,w678],[w180,w348,w363,w445,w519,w611,w678],[w180,w348,w363,w445,w545,w611],[w180,w348,w445,w552,w611,w664,w678],[w184,w208,w363,w445,w552,w675,w678],[w184,w277,w348,w363,w552,w611,w678],[w184,w348,w358,w445,w552,w611,w678],[w185,w348,w363,w445,w552,w611,w678],[w186,w348,w363,w445,w552,w611,w681],[w186,w348,w363,w493,w552,w611,w678],[w186,w348,w445,w552,w611,w664,w678],[w188,w348,w363,w445,w552,w611,w678],[w189,w209,w348,w363,w445,w552,w678],[w189,w209,w363,w445,w552,w611,w678],[w189,w211,w348,w363,w445,w552,w678],[w189,w211,w348,w445,w552,w611,w678],[w189,w211,w348,w445,w552,w678],[w189,w214,w348,w363,w445,w552,w678],[w189,w223,w348,w363,w445,w552,w678],[w189,w249,w348,w445,w552,w611,w678],[w189,w265,w348,w518,w552,w611,w678],[w189,w272,w330,w348,w363,w552,w678],[w189,w272,w348,w363,w519,w552,w678],[w189,w272,w348,w363,w545,w552,w611],[w189,w272,w348,w370,w552,w611,w678],[w189,w272,w348,w518,w552,w611,w678],[w189,w272,w348,w552,w611,w664,w678],[w189,w274,w348,w363,w552,w611,w678],[w189,w285,w348,w363,w552,w611,w678],[w189,w303,w348,w363,w445,w611,w678],[w189,w316,w348,w363,w445,w611,w678],[w189,w323,w348,w363,w493,w552,w678],[w189,w323,w348,w445,w552,w664,w678],[w189,w323,w363,w445,w552,w655,w678],[w189,w327,w348,w363,w445,w552,w678],[w189,w339,w348,w445,w552,w611,w678],[w189,w339,w348,w445,w552,w678],[w189,w344,w363,w445,w552,w611,w678],[w189,w348,w358,w445,w552,w611,w678],[w189,w348,w361,w445,w552,w611,w678],[w189,w348,w363,w400,w445,w552,w678],[w189,w348,w363,w427,w552,w611,w678],[w189,w348,w363,w427,w552,w678],[w189,w348,w363,w431,w552,w611,w678],[w189,w348,w363,w431,w552,w678],[w189,w348,w363,w437,w552,w611,w678],[w189,w348,w363,w440,w552,w611,w678],[w189,w348,w363,w441,w552,w611,w678],[w189,w348,w363,w443,w552,w611,w678],[w189,w348,w363,w445,w520,w552,w678],[w189,w348,w363,w445,w532,w611,w678],[w189,w348,w363,w445,w547,w611,w678],[w189,w348,w363,w445,w549,w611,w678],[w189,w348,w363,w445,w550,w611,w678],[w189,w348,w363,w445,w552,w601,w681],[w189,w348,w363,w445,w552,w603,w678],[w189,w348,w363,w445,w552,w605,w678],[w189,w348,w363,w445,w552,w606,w678],[w189,w348,w363,w445,w552,w611,w649],[w189,w348,w363,w445,w552,w613,w678],[w189,w348,w363,w445,w552,w614,w678],[w189,w348,w363,w445,w552,w615,w678],[w189,w348,w363,w445,w552,w631,w678],[w189,w348,w363,w445,w552,w639,w678],[w189,w348,w363,w493,w519,w552,w678]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 461) (nx := stop_x_5) (decHints stop_P 865 [0xb57bf7b1613eb11d,0x2e18b2df7b2dfebe,0x1e10e0351df991e0,0x1e30bf010e0351df,0xdb30db2e07eeb1e0,0x10210f0fdb4dbdb4,0xe6cbcb100ddc42df,0x11cb1268bf653df2,0x82df61a22dfbd0df,0xfeb2df252df02203,0x2df61abf9bf0752d,0xbf610e6652df66fb,0xf42df02c62df206a,0xf6c2df2b2bbbf2b0,0xdf152df6abab092d,0x42df6abf82df17c2,0x2892df20152df66f,0xb0e1e0f16e92df60,0x8c1e1e0f111f2df1,0x3df2080f7f2df1b,0xdf02903df20dc022,0xbab0eb0668e06352,0xcccc0e0a0301dfa,0xf0e0cc0cc00633df,0xe1b33df60e171f28,0x1e030d1f10e6daf2,0xb9f0e0a0f00c33df,0xc021043df20e0b9f,0x5c0e1f33df60e165,0xe1000e11e01100e6,0x6100110e0110d9f0,0xdf09bf20252df4e0,0xdf1063f0e090f652,0xf0e083e030602192,0x162bbbf2b0b9fb9,0x22e6cbcb100852df,0xdf852df0e1cb0e12,0x212061b22df971,0x62b000e1482df62b,0x4b4b00612e02e12e,0x1b2e060c42dfcbcb,0xdf0d52df02e609d0,0x60038f1e1b3bf952,0xb606f16f6c52df1b,0x4fe52df38f064f01,0x4f5b4fb4fc52df6b,0x9f1e011b4fe52dfb,0xa22007f0df7f0df8,0xf111e7f0df1e011a,0xdf18d0e11e405f05,0xf8d1e1cb10022551,0xf6f1551df18d8d4b,0xdf21011ac2021013,0xc4e60011e9c20e42,0x2200229c1b66113,0x10e00c0162df011e,0xea1e0c2026f262df,0x6592df3661aa3e61,0x2dfcbf581dfb62df,0xb06d2dfabcf1df46,0xfcb0cd2df2462dfc,0xd60ccac0df00562d,0x9b2762df09b2dbf1,0x62dfcb002cbfe4f6,0x62df302a62df1029,0xe62df6ebcd2dfebb,0xdf08c13ebf021011,0x66110e9ebf2e1b23,0xf172df6beb1172df,0xe94d1e1fbf10472d,0xfbf01672df661e10,0xf80ad2df025672df,0x9f2df10e0210ad2d,0x2df9b2772dfe03df,0xf8b02dcaf2dfab8d,0xf177f02103dcbf2d,0x1af7a2df06164a2d,0xb2bda2df0c006110,0xdf2b2df9af119af2,0x2df362df972dfe72,0xff72df33f3b2dfea,0xdf16a3fb72df872d,0x2b27b2df8b2df052,0xdfcb4c4c922df2b0,0xb8f0df0d22df1382,0xfab48f342df60cfa,0xf6462df781df5d2d,0x2e22df6cb0248fc7,0xf8f0df2e22df1cb0,0xafcb002110028f0d,0xbf2df1131b8c18c2,0x11b9f2df1baf2df1,0xcdc0a135f0822df2,0x2b0012b02b02101d,0x11d2df86b6b10e6,0x12b00210101021,0x7f103e61662b12b,0x82df10af0010af00,0xf0823df301e61669,0xdf1010723df1049,0xf01402df023010de,0xdf6b6b02f0cc5f0d,0xf6b772df3d2df923,0x1bdaf6b6b882df08,0xdf8af0a0f301131b,0x165c6b6b0e10882,0x381df10104f0df1,0x1df011252df01011,0xababa81dffa0df28,0xa82df442df5f2df]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w189,w348,w363,w493,w545,w552,w611],[w189,w348,w363,w493,w552,w601,w678],[w189,w348,w369,w445,w552,w611,w678],[w189,w348,w411,w518,w552,w611,w678],[w189,w348,w420,w518,w552,w611,w678],[w189,w348,w420,w518,w552,w678],[w189,w348,w435,w518,w552,w611,w678],[w189,w348,w445,w518,w519,w552,w678],[w189,w348,w445,w518,w545,w552,w611],[w189,w348,w445,w519,w552,w664,w678],[w189,w348,w445,w545,w552,w611,w664],[w189,w348,w445,w552,w601,w664,w678],[w189,w348,w445,w552,w611,w623,w678],[w189,w348,w445,w552,w623,w678],[w189,w348,w458,w552,w611,w678],[w189,w352,w363,w445,w552,w611,w678],[w189,w363,w445,w507,w552,w611,w678],[w189,w363,w445,w519,w552,w655,w678],[w189,w363,w445,w545,w552,w611,w655],[w189,w363,w445,w552,w580,w611,w678],[w189,w363,w445,w552,w601,w655,w678],[w189,w363,w445,w552,w611,w653,w678],[w189,w363,w493,w552,w611,w655,w678],[w190,w348,w363,w445,w552,w611,w678],[w191,w348,w363,w445,w552,w611,w678],[w192,w348,w363,w445,w552,w611,w678],[w193,w271,w348,w363,w552,w611,w678],[w193,w348,w354,w445,w552,w611,w678],[w193,w348,w363,w445,w519,w552,w678],[w193,w348,w363,w445,w545,w552,w611],[w193,w348,w363,w494,w552,w611,w678],[w193,w348,w445,w518,w552,w611,w678],[w193,w348,w445,w552,w611,w664,w678],[w194,w348,w363,w445,w552,w611,w678],[w195,w348,w363,w445,w552,w611,w678],[w196,w348,w445,w552,w611,w623,w678],[w197,w343,w348,w445,w552,w611,w678],[w197,w348,w445,w552,w611,w678],[w200,w348,w363,w445,w552,w611,w678],[w202,w363,w445,w538,w611,w675,w678],[w204,w303,w348,w445,w611,w664,w678],[w204,w327,w348,w445,w552,w664,w678],[w204,w343,w348,w445,w552,w611,w664],[w204,w348,w363,w445,w532,w611,w678],[w204,w348,w363,w445,w549,w611],[w204,w348,w445,w519,w552,w664,w678],[w204,w348,w445,w545,w552,w611,w664],[w204,w348,w445,w552,w611,w623,w678],[w204,w348,w445,w552,w639,w664,w678],[w204,w348,w445,w571,w611,w664,w678],[w204,w348,w458,w552,w611,w678],[w205,w348,w445,w518,w552,w611,w678],[w205,w348,w445,w552,w611,w664,w678],[w206,w348,w363,w445,w552,w611],[w207,w264,w552,w611,w675,w678],[w207,w340,w445,w552,w611,w675,w678],[w207,w427,w552,w611,w675,w678],[w207,w445,w545,w552,w611,w675],[w209,w323,w363,w445,w552,w611,w678],[w209,w348,w363,w445,w552,w611,w678],[w209,w348,w363,w445,w552,w655,w678],[w209,w348,w363,w445,w552,w678],[w209,w363,w445,w552,w611,w678],[w211,w323,w348,w445,w552,w611,w678],[w211,w348,w445,w552,w611,w678],[w221,w363,w445,w552,w611,w675],[w222,w348,w445,w552,w611,w664,w678],[w223,w348,w363,w445,w552,w611,w678],[w229,w303,w348,w363,w445,w611,w678],[w229,w348,w363,w445,w552,w611,w678],[w230,w348,w363,w445,w552,w611,w678],[w239,w348,w552,w611,w678],[w242,w348,w363,w445,w552,w611,w678],[w243,w348,w363,w445,w545,w611],[w243,w348,w518,w552,w611,w678],[w248,w348,w363,w445,w519,w552,w678],[w248,w348,w363,w445,w545,w552,w611],[w248,w348,w518,w552,w611,w678],[w249,w348,w445,w552,w611,w678],[w251,w348,w518,w552,w611,w678],[w255,w348,w363,w445,w552,w611,w678],[w260,w348,w363,w445,w552,w611,w678],[w265,w348,w363,w445,w519,w545,w611],[w265,w348,w518,w519,w552,w611,w678],[w265,w348,w518,w545,w552,w611],[w265,w363,w445,w552,w580,w611,w678],[w266,w348,w363,w445,w552,w611,w678],[w267,w348,w363,w445,w552,w611,w678],[w270,w348,w445,w552,w611,w678],[w272,w306,w348,w363,w552,w611,w678],[w272,w315,w348,w363,w552,w611,w678],[w272,w348,w363,w519,w552,w611,w678],[w272,w348,w363,w545,w552,w611],[w272,w348,w363,w552,w611,w678,w681],[w272,w348,w552,w611,w664,w678],[w277,w358,w363,w552,w611,w675,w678],[w278,w363,w550,w611,w675,w678],[w288,w348,w445,w552,w611,w664,w678],[w289,w303,w348,w363,w445,w611,w678],[w289,w348,w363,w445,w552,w611,w678],[w290,w348,w363,w445,w552,w611,w678],[w292,w305,w363,w445,w611,w675],[w297,w303,w348,w363,w445,w611],[w297,w348,w363,w445,w519,w611,w678],[w297,w348,w445,w552,w611,w664,w678],[w302,w348,w352,w363,w445,w611,w678],[w302,w348,w363,w445,w611,w678],[w303,w327,w348,w363,w445,w611,w678],[w303,w343,w348,w363,w445,w611],[w303,w348,w356,w363,w445,w611],[w303,w348,w363,w445,w611,w639,w678],[w303,w348,w363,w445,w611,w642,w678],[w303,w348,w363,w445,w611,w655,w678],[w303,w348,w445,w518,w552,w611,w678],[w303,w348,w445,w518,w611,w678],[w303,w348,w445,w552,w611,w664,w678],[w303,w348,w445,w611,w664,w678],[w304,w348,w363,w445,w532,w611,w678],[w307,w356,w363,w445,w611,w675],[w312,w363,w374,w445,w611,w678],[w313,w348,w363,w445,w552,w611,w678],[w315,w348,w363,w493,w552,w611,w678],[w315,w348,w445,w518,w552,w611,w678],[w315,w348,w445,w552,w611,w664,w678],[w316,w348,w363,w445,w552,w611,w678],[w316,w348,w363,w445,w611,w678],[w322,w348,w445,w552,w611,w664,w678],[w323,w348,w363,w445,w519,w545,w611],[w323,w348,w363,w445,w532,w611,w678],[w323,w348,w363,w445,w532,w655,w678],[w323,w348,w363,w445,w550,w611,w678],[w323,w348,w445,w519,w552,w664,w678],[w323,w348,w445,w545,w552,w611,w664],[w323,w348,w445,w552,w611,w623,w678],[w323,w348,w445,w552,w664,w678,w689],[w323,w348,w458,w552,w611,w678],[w323,w348,w462,w552,w611,w678],[w323,w352,w363,w445,w552,w611,w678],[w323,w363,w445,w545,w552,w611,w655],[w323,w363,w445,w552,w580,w611,w678],[w324,w348,w445,w552,w611,w664,w678],[w325,w348,w363,w445,w552,w611,w678],[w327,w343,w348,w363,w445,w552,w611],[w327,w348,w356,w363,w445,w552,w611],[w327,w348,w363,w445,w545,w552,w611],[w327,w348,w363,w445,w552,w655,w678],[w327,w348,w363,w445,w571,w611,w678],[w327,w348,w366,w445,w552,w611,w678],[w327,w348,w445,w518,w552,w611,w678],[w327,w348,w445,w552,w611,w664,w678]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 461) (nx := stop_x_5) (decHints stop_P 931 [0xafabcbf6881df05f,0xb2b001bf5ca82df7,0xf6cb00abb82df2bc,0xf0852dfcb002f22d,0x11e2b0018f2b952d,0xf2b62b2e6b82df2b,0xb00853df6610e63b,0x42df60eab132df1c,0xf71df8b6abd82df8,0xfd82df5bf66962df,0x6f2df8b8b0cffa0d,0xdf5d2df05fe82df9,0xf6b1e82dfebebb62,0xfbbf1e2b0e0102c6,0x2f72f117f2dfc62d,0x1e2b0e056ff82df7,0x62dfbd2df2b782df,0x12d2d1998f2df99d,0xf292df2b2b010100,0x4f3011b6f392df87,0xf542dfebf1fcbcb9,0x2df1df4febeb492d,0xdf97feb6d2dfeb49,0xf851df0e1e2f1592,0x1021021025f851d,0x3df0aaf0d2df0221,0xf1abab8b10d2dfb0,0x16ebf6abdbdb792d,0x12df0b03df2792df,0x2332df6a23df0021,0x10020110e0210110,0xa92df3c0e02b2b02,0xba92df3e0b1e3c20,0x8b102100b0b0e1d0,0xdf01cfde2df2f2df,0xf1cf02cfde2df303,0x29f32e133a92df2c,0xdf1dcf6611003df1,0x2dffe2df8b3cfd33,0xdf933df0f2df8bb9,0x1f2dfabb92df103,0xc2f2df243df203df,0xe1303df243df8cd,0xf3f2df10eab11022,0xf4e1403df0014f2d,0x63329f30e10a0273,0xc82f1a2df00119f6,0xdf05f96f2a2df000,0x77fa02101a1e41a2,0xe1df164cf177f011,0x1e61665a2df177fb,0xdf4e0aa2df0b0b00,0xc0035f00c0b1f8a2,0xf0e0c35fca2df3e0,0x32dfe7f35f002b2d,0x6f4b2dfa2f1b2dfe,0xc18c8b2dfdc0044d,0x3102109b2df131b8,0x2df1e210210ab2df,0x2e6031f012e060db,0xeb2df1e1382df00,0x644fb2f6fb2df160,0x2df5cf0122069f01,0xe12e90c2df1e10c,0x51df1c51df6658f6,0x1165cf00abab226c,0xb432df0eab11cbcb,0x2df8b8b6658f160a,0x60c2df618b6cf14c,0xdf1e0226cf15c2df,0x11aa110e05cfbd2,0x2df04c2df532df1e,0xb0e01e2b011d0f5c,0xf7c2df06c2df0e02,0xdf18c2df11c122a1,0x32df1c11cb0e19c2,0x8c2df300ed11c1c6,0xdfdcdc9c2df02101,0x3df0c2df523df631,0xfbc2dfcc2df6cf41,0xf0eb2dffb0dffb0d,0xdf01dc2df4c2df5c,0xfab0e1bc2dfab942,0xc2df658f62e1fb2d,0x61732dfab1e1ab65,0xcc2dfdc2df6bc2df,0x1fc2df2101ec2df3,0x4f9100110e00e20e,0x642df066d2dfa6f3,0x221df2e62d2df0cf,0xf61bf7f5d2df660e,0xb00663d2df62d2d,0xcd5d2df0e00cf0b,0xb2df1e400ad2df1e,0x3ed2dfdd2df1313c,0xb4e413fd2df3cf13,0xf114e33efb0df448,0x2df66119b2dfdd2d,0x2df1d34e2df0312e,0x2e39e2df0e320f4e,0xdf39e2df0e31e2df,0xbafce2df352dfbe2,0xe31de2df133ae2df,0xe8c3e13111cf665,0xc1bb2df3312f2df1,0x91f1b8c1b6203118,0x1b8c1b1191f68c1b,0x832df8c118c1b10e,0xffe2df6b03cf8c8c,0xfed2df81f0f2df6b,0xdf81f2e2df8c8c67,0x18c8c51f1cf8cc71,0x1441e04e3eb8c8c1,0xf4afabc5f0e70e41,0x2df023f2092f5f2d,0xe130f130f13d5f6f,0x2df0e1bf2df1b1b1,0x4d4d6f0df6f0df5b,0xa51dfacf2dfef2df,0xbdf2dfaa51df4cfa,0xf2df021dfe7ffbf8,0x2df1b2df672df8bc,0x8b2df4b2df2b2bcf,0x2b2e90220e0df2df,0xa220e191100102e1,0xf611aa1a2e12b2e6,0x21df6b51df18a2d,0xf0b13ba2df0ef2df,0x3dffd2df13dc02c,0xdc1303df131dc11,0x1dcdca22]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w327,w348,w445,w552,w664,w678],[w335,w348,w431,w552,w611,w678],[w335,w348,w451,w552,w611,w678],[w338,w348,w445,w552,w611,w623,w678],[w339,w348,w445,w552,w655,w678],[w343,w348,w351,w363,w445,w552,w611],[w343,w348,w352,w363,w445,w552,w611],[w343,w348,w363,w445,w519,w545,w611],[w343,w348,w363,w445,w531,w611,w678],[w343,w348,w363,w445,w532,w611,w678],[w343,w348,w363,w445,w552,w602,w611],[w343,w348,w445,w519,w552,w664,w678],[w343,w348,w445,w545,w552,w611,w664],[w343,w348,w445,w552,w601,w611,w664],[w343,w348,w445,w552,w611,w623,w678],[w343,w348,w445,w552,w611,w664,w683],[w343,w348,w458,w552,w611,w678],[w343,w363,w445,w552,w580,w611,w678],[w344,w348,w445,w552,w611,w664,w678],[w347,w348,w445,w552,w611,w664,w678],[w348,w352,w356,w363,w445,w552,w611],[w348,w352,w445,w518,w552,w611,w678],[w348,w352,w445,w552,w611,w664,w678],[w348,w356,w363,w445,w532,w611,w678],[w348,w356,w363,w445,w538,w611,w678],[w348,w358,w420,w445,w552,w611,w678],[w348,w358,w445,w552,w611,w655,w678],[w348,w363,w371,w445,w552,w611,w678],[w348,w363,w375,w493,w552,w611,w678],[w348,w363,w385,w445,w552,w611,w678],[w348,w363,w392,w445,w552,w611,w678],[w348,w363,w400,w445,w519,w552,w678],[w348,w363,w400,w445,w545,w552,w611],[w348,w363,w427,w552,w655,w678],[w348,w363,w431,w519,w552,w611,w678],[w348,w363,w431,w545,w552,w611],[w348,w363,w431,w552,w655,w678],[w348,w363,w445,w481,w552,w611,w678],[w348,w363,w445,w481,w552,w678],[w348,w363,w445,w490,w552,w611,w678],[w348,w363,w445,w519,w552,w611,w649],[w348,w363,w445,w519,w552,w631,w678],[w348,w363,w445,w519,w552,w640,w678],[w348,w363,w445,w519,w552,w649,w655],[w348,w363,w445,w519,w552,w654,w678],[w348,w363,w445,w520,w552,w655,w678],[w348,w363,w445,w522,w552,w611,w678],[w348,w363,w445,w524,w552,w611,w678],[w348,w363,w445,w526,w552,w611,w678],[w348,w363,w445,w529,w532,w611],[w348,w363,w445,w529,w532,w611,w655],[w348,w363,w445,w529,w532,w611,w678],[w348,w363,w445,w529,w552,w611],[w348,w363,w445,w529,w552,w611,w655],[w348,w363,w445,w531,w552,w611,w678],[w348,w363,w445,w531,w611,w678],[w348,w363,w445,w532,w552,w611,w649],[w348,w363,w445,w532,w601,w611,w678],[w348,w363,w445,w532,w601,w655,w678],[w348,w363,w445,w532,w611,w649],[w348,w363,w445,w532,w611,w649,w678],[w348,w363,w445,w532,w611,w678,w683],[w348,w363,w445,w532,w611,w678,w688],[w348,w363,w445,w534,w552,w611,w678],[w348,w363,w445,w534,w611,w678],[w348,w363,w445,w538,w611,w675,w678],[w348,w363,w445,w538,w611,w678],[w348,w363,w445,w545,w552,w611,w631],[w348,w363,w445,w545,w552,w611,w639],[w348,w363,w445,w545,w552,w611,w640],[w348,w363,w445,w545,w552,w611,w654],[w348,w363,w445,w546,w552,w611,w655],[w348,w363,w445,w549,w601,w611],[w348,w363,w445,w549,w611,w655,w678],[w348,w363,w445,w550,w601,w611],[w348,w363,w445,w552,w574,w611,w678],[w348,w363,w445,w552,w579,w611,w678],[w348,w363,w445,w552,w601,w613],[w348,w363,w445,w552,w605,w655,w678],[w348,w363,w445,w552,w606,w655,w678],[w348,w363,w445,w552,w611,w651,w678],[w348,w363,w445,w552,w611,w652,w678],[w348,w363,w445,w552,w611,w659,w678],[w348,w363,w445,w552,w618,w678],[w348,w363,w445,w571,w611,w639,w678],[w348,w363,w493,w552,w611,w678,w681],[w348,w375,w445,w552,w611,w664,w678],[w348,w377,w445,w552,w611,w664,w678],[w348,w420,w518,w552,w655,w678],[w348,w431,w552,w611,w664,w678],[w348,w437,w552,w611,w664,w678],[w348,w441,w552,w611,w664,w678],[w348,w445,w452,w552,w611,w678],[w348,w445,w506,w552,w611,w678],[w348,w445,w515,w552,w611,w678],[w348,w445,w516,w552,w611,w678],[w348,w445,w518,w519,w552,w655,w678],[w348,w445,w518,w532,w611,w678],[w348,w445,w518,w549,w611,w678],[w348,w445,w518,w550,w611,w678],[w348,w445,w518,w552,w606,w611,w678],[w348,w445,w518,w552,w606,w678],[w348,w445,w518,w552,w611,w649],[w348,w445,w518,w552,w613,w678],[w348,w445,w525,w552,w611,w664,w678],[w348,w445,w532,w582,w611,w678],[w348,w445,w549,w611,w664,w678],[w348,w445,w550,w611,w664,w678],[w348,w445,w552,w601,w611,w623,w678],[w348,w445,w552,w606,w611,w664,w678],[w348,w445,w552,w606,w664,w678],[w348,w445,w552,w607,w611,w664,w678],[w348,w445,w552,w611,w619,w623,w678],[w348,w445,w552,w611,w620,w678],[w348,w445,w552,w611,w623,w678,w683],[w348,w445,w552,w611,w624,w678],[w348,w445,w552,w611,w638,w664,w678],[w348,w445,w552,w611,w649,w661],[w348,w445,w552,w611,w653,w664,w678],[w348,w445,w552,w611,w658,w678],[w348,w445,w552,w611,w660,w678],[w348,w445,w552,w611,w663,w678],[w348,w445,w552,w613,w664,w678],[w348,w445,w552,w623,w655,w678],[w348,w445,w552,w623,w678,w689],[w348,w445,w552,w639,w664,w678],[w348,w458,w552,w601,w611,w678],[w348,w458,w552,w611,w635,w678],[w348,w458,w552,w611,w655,w678],[w348,w458,w552,w611,w678,w679],[w348,w458,w552,w611,w678,w683],[w348,w458,w552,w611,w678,w689],[w348,w460,w552,w601,w611,w678],[w353,w363,w445,w533,w611,w678],[w358,w374,w445,w552,w611,w678],[w363,w374,w437,w552,w611,w678],[w363,w374,w445,w548,w611,w678],[w363,w374,w445,w550,w611,w678],[w363,w374,w445,w552,w606,w678],[w363,w401,w445,w550,w675,w678],[w363,w403,w445,w550,w611,w678],[w363,w403,w445,w552,w604,w611,w678],[w363,w420,w515,w552,w611,w675,w678],[w363,w420,w550,w670,w675,w678],[w363,w426,w552,w605,w611,w675,w678],[w363,w427,w550,w611,w675,w678],[w363,w427,w551,w611,w675,w678],[w363,w427,w552,w605,w611,w675,w678],[w363,w429,w552,w611,w675,w678],[w363,w430,w552,w611,w675,w678]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 461) (nx := stop_x_5) (decHints stop_P 1042 [0xcf0b0b11472df3cf,0x52f103df1edc50f2,0x1e26112e010dcdc,0xe01002b2b06110e,0xe2df308e2df30061,0xf513dfebf623df39,0xdb603df703df792d,0xb4e2dfeb3e2df3db,0x72df8b8b603df0b8,0x422df0b0603df1d1,0x9f0b79f0b0892df0,0x92df002e90220e11,0xb3703dfe6f194e19,0xdfa220ae2df000e0,0xdc8bce2df0b06be2,0x313c03df0e00e201,0xba53df122b23df10,0xf03df18bf03df8b8,0x23df10e0614e00e1,0xe23df663e1013dfd,0x14e00e16013df611,0x5c215c10653df006,0x65c15c668bf62e16,0xb10662110853df0e,0x313df8b9bf113dfe,0x213dfeb1413df8b1,0xf101513df8b8b1eb,0x13df10813df55f7c,0x3dfdbfc13dfebeb9,0x8cf242df65f28ff2,0x6dbd712df433dfeb,0xb433dfcafeb113df,0xdb0eb213dfa42dfe,0xfeb11eb1e1b1e1bd,0x13df3ebeb1eb113d,0x2fe13df110ebf0f2,0xfa13df00db0e0aac,0xf0c4ff0f3110e062,0xf811df45f811df2b,0xf1df0e0eb0e0aae1,0xf1316d3db06df0f1,0xe00ea84f11e01184,0xdf00ad323df007c0,0x37cf313df118b652,0xf18b13813df933df,0x1dbdb13913df413d,0xdb17f3e13df513df,0x13f13df613df31db,0xe311a33df1e1b3e,0xe3113d13df6b6b1,0xf101e300122df0e0,0xe1623df010523d,0x13023df11e30010e,0xe10313123df6b6b,0x3df00e133d13df10,0xdf00611e01103342,0x5cab923df15f243,0x660d52df0e06aa1,0x1df0af0e0661e010,0x3df0e0d23df0e0d7,0xb0b00fcf0e074fe2,0x1e07c7c007c7c000,0x7c7c007c7c000b0b,0x111e02001e11e0,0x10066006e624f1,0xacaccbcb8ac2df66,0xacac8c23dfacac82,0xdf0e616e6acac00,0xfab0ac1b660011bd,0xcc06e0df8b8ba31d,0xdfcccc0e0cc0e0aa,0x11e3ff23df0cc742,0xdaf0e610e61d0df6,0xac1b66f8f1d0df11,0xf0e0ac0e0aaa0f0,0x5c620e0acac0a0fa,0xe5c61109f5cccf5c,0x6668f5c115c0e60,0x10e04f0df0e0aa1,0xe0aa1047f1b1b0e,0xdf08b00660010066,0xfebeb0e0072df1c0,0xcf6b0b0b1e0f3f8c,0x1d0df7c7cdafdafd,0xa33df117c7c1d0df,0xf2df1d0df1d0df6b,0xc007c7c1e00b0b0d,0x1188000e6b0e07c7,0x5c5c7c7c5c5c0b0b,0xb080bb5c5c117c7c,0xf072f010e076f4e1,0xf0033df000b0192d,0xe072f0e0e5f833d,0xb0b1100e9f10011,0x110e06b6b1221e10,0xf7c7c22d92df6b20,0xbe33df102e7c733d,0x7c7c000b06b75f6,0x7c000b0b1e07c7c0,0xe02b5e07c7c007c,0x1df00633df0533df,0xc9f72f2e0121df12,0xf1e380df00e92df0,0xe0380df380dfc33d,0xf0e0b71df72f72f1,0x1e036f933df0e055,0xef11df91002026e1,0x91002029e10e0811,0x11e0880146f19d4f,0xd0df09cf4e02b0e0,0x2edd0df00b43df0d,0xf2d00153df101100,0x4e2d202004e1099,0x3e2d2024e1008801,0xf92df000e102d01,0xab1e2deaf1e2d1e,0x1e3b26e12d2d1e01,0xdf1181b8f197bf91,0xe0440044000e1553,0x41e01e41e0b33441,0xdf1e044001e4111e,0x2df2c23df009c001,0xe40e0b00444e0f5,0xb7b3e0fb741df4e0,0x57b511007b7b1e07,0xfb]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w363,w431,w552,w611,w647,w678],[w363,w432,w540,w611,w675,w678],[w363,w436,w552,w611,w647,w678],[w363,w437,w540,w611,w675,w678],[w363,w437,w552,w611,w647,w678],[w363,w438,w540,w611,w675,w678],[w363,w445,w480,w550,w675,w678],[w363,w445,w510,w550,w611,w678],[w363,w445,w519,w552,w624,w675,w678],[w363,w445,w528,w552,w611,w647,w678],[w363,w445,w528,w611,w647,w678],[w363,w445,w535,w538,w611,w675],[w363,w445,w535,w540,w611,w675,w676],[w363,w445,w535,w540,w611,w675,w677],[w363,w445,w538,w601,w611,w675],[w363,w445,w538,w611,w657,w675],[w363,w445,w539,w611,w675,w678],[w363,w445,w542,w611,w675,w678],[w363,w445,w543,w611,w675,w678],[w363,w445,w545,w552,w611,w624,w675],[w363,w445,w550,w611,w627,w675],[w363,w445,w550,w611,w635,w675],[w363,w445,w550,w611,w647,w678],[w363,w445,w550,w611,w657,w675],[w363,w445,w550,w611,w668,w675],[w363,w445,w550,w623,w675,w678],[w363,w445,w550,w630,w675,w678],[w363,w445,w551,w611,w635,w675],[w363,w445,w552,w611,w636,w675],[w363,w445,w552,w613,w647,w678],[w363,w453,w552,w611,w675,w678],[w363,w455,w552,w611,w675,w678],[w363,w458,w550,w611,w675,w678],[w363,w458,w551,w611,w675,w678],[w363,w460,w552,w601,w611,w675,w689],[w363,w487,w552,w611,w675,w678],[w363,w488,w550,w611,w675,w678]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 461) (nx := stop_x_5) (decHints stop_P 173 [0x6600441e01e600,0x443e0441e0660044,0xdf005c0df5e0df00,0x61153f76b53df033,0x4e437f323df6653f,0x4001e4008b4b42df,0x1e4001e40044001e,0x40034b53df3833df,0x1e0dbdb001e4001e,0xac33dfa01e4001e4,0xf4e0f01df111dfa,0xfbf21dffbaa0e0a,0xe0660044001e41e,0xdfa0f2ff2faa89fa,0xaaeafa07b7baa743,0xbaae8fa0e0f2ff2f,0xfc53df553df007b7,0x4002e43e01e400fa,0xe]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ (stop_d_6_2 ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5)))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5)))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 787 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w49,w348,w445,w552,w611,w678],[w0,w363,w427,w552,w611,w675,w678],[w0,w363,w445,w552,w611,w635,w675],[w0,w363,w458,w552,w611,w675,w678],[w2,w189,w348,w363,w445,w552,w611,w678],[w4,w219,w363,w445,w552,w611,w675],[w5,w49,w348,w445,w552,w611,w678],[w5,w114,w348,w445,w552,w611,w678],[w5,w189,w348,w363,w445,w552,w611,w678],[w5,w204,w348,w363,w445,w552,w611],[w5,w348,w363,w445,w552,w601,w611],[w5,w348,w363,w445,w552,w611,w655,w678],[w5,w348,w445,w518,w552,w611,w678],[w5,w348,w445,w552,w611,w664,w678],[w6,w49,w348,w445,w552,w611,w678],[w6,w189,w348,w363,w445,w552,w611,w678],[w6,w204,w348,w363,w445,w552,w611],[w6,w219,w363,w445,w552,w611,w675],[w6,w348,w363,w445,w552,w601,w611],[w6,w348,w363,w445,w552,w611,w655,w678],[w6,w363,w427,w552,w611,w675,w678],[w6,w363,w445,w552,w611,w627,w675],[w6,w363,w445,w552,w611,w635,w675],[w7,w363,w374,w445,w552,w611,w678],[w8,w363,w403,w445,w552,w611,w678],[w9,w49,w348,w445,w552,w611,w678],[w9,w189,w348,w363,w445,w552,w611,w678],[w12,w363,w445,w540,w611,w675],[w12,w363,w445,w540,w611,w675,w678],[w13,w265,w348,w363,w445,w552,w611],[w13,w265,w348,w363,w445,w552,w611,w678],[w13,w323,w348,w363,w445,w552,w611],[w13,w323,w348,w363,w445,w552,w611,w678],[w13,w343,w348,w363,w445,w552,w611],[w14,w42,w348,w363,w445,w552,w611,w678],[w14,w46,w363,w445,w552,w611,w675],[w14,w49,w348,w363,w445,w552,w611,w678],[w14,w49,w348,w445,w552,w611,w678],[w14,w49,w356,w363,w445,w552,w611,w675],[w14,w49,w363,w427,w552,w611,w675,w678],[w14,w49,w363,w458,w552,w611,w675,w678],[w14,w61,w114,w363,w552,w611,w675,w678],[w14,w61,w348,w363,w445,w552,w611,w678],[w14,w66,w363,w445,w552,w611,w675,w678],[w14,w74,w131,w363,w445,w552,w675],[w14,w74,w348,w363,w445,w552,w611],[w14,w74,w363,w445,w552,w670,w675],[w14,w114,w348,w445,w552,w611,w678],[w14,w120,w363,w445,w552,w611,w675,w678],[w14,w138,w363,w445,w552,w611,w675],[w14,w153,w348,w363,w445,w552,w611,w678],[w14,w189,w348,w363,w445,w552,w611,w678],[w14,w219,w363,w445,w552,w611,w675],[w14,w265,w348,w363,w445,w552,w611,w678],[w14,w278,w363,w552,w611,w675,w678],[w14,w323,w348,w363,w445,w552,w611,w678],[w14,w330,w348,w363,w445,w552,w611,w678],[w14,w332,w363,w445,w552,w611,w675],[w14,w339,w363,w445,w552,w611,w675,w678],[w14,w343,w348,w363,w445,w552,w611],[w14,w348,w356,w363,w445,w552,w611],[w14,w348,w363,w420,w445,w552,w611,w678],[w14,w348,w363,w445,w552,w611,w655,w678],[w14,w348,w445,w518,w552,w611,w678],[w14,w348,w445,w552,w611,w664,w678],[w14,w363,w374,w445,w552,w611,w678],[w14,w363,w379,w445,w552,w611,w675],[w14,w363,w401,w445,w552,w675,w678],[w14,w363,w403,w445,w552,w611,w678],[w14,w363,w405,w445,w552,w611,w675],[w14,w363,w420,w518,w552,w611,w675,w678],[w14,w363,w420,w552,w670,w675,w678],[w14,w363,w427,w552,w611,w675,w678],[w14,w363,w445,w464,w552,w611,w675],[w14,w363,w445,w480,w552,w675,w678],[w14,w363,w445,w510,w552,w611,w678],[w14,w363,w445,w514,w552,w611,w675],[w14,w363,w445,w540,w611,w675,w678],[w14,w363,w445,w552,w611,w623,w675,w678],[w14,w363,w445,w552,w611,w630,w675,w678],[w14,w363,w445,w552,w611,w647,w678],[w14,w363,w445,w552,w611,w657,w675],[w14,w363,w445,w552,w611,w662,w675],[w14,w363,w445,w552,w623,w675,w678],[w14,w363,w445,w552,w630,w675,w678],[w14,w363,w458,w552,w611,w675,w678],[w14,w363,w488,w552,w611,w675,w678],[w15,w363,w445,w552,w611,w623,w675,w678],[w16,w363,w445,w552,w611,w630,w675,w678],[w17,w363,w445,w552,w611,w647,w678],[w18,w348,w363,w445,w552,w611],[w18,w348,w363,w445,w552,w611,w655],[w18,w348,w363,w445,w552,w611,w655,w678],[w26,w363,w445,w552,w611,w675,w678],[w30,w348,w363,w445,w552,w611,w678],[w31,w363,w445,w552,w611,w647,w678],[w32,w49,w348,w445,w552,w611,w678],[w33,w363,w445,w552,w611,w675,w678],[w34,w348,w363,w445,w552,w611,w678],[w37,w363,w445,w540,w611,w675,w678],[w38,w308,w363,w445,w611,w675,w678],[w39,w49,w363,w445,w552,w611,w675,w678],[w41,w348,w363,w445,w552,w611,w678],[w42,w114,w348,w445,w552,w611,w678],[w42,w189,w348,w363,w445,w552,w611,w678],[w42,w189,w348,w363,w445,w552,w678],[w42,w189,w363,w445,w552,w611,w678],[w42,w323,w363,w445,w552,w611,w678],[w42,w335,w348,w445,w552,w611,w678],[w42,w348,w363,w431,w552,w611,w678],[w42,w348,w363,w445,w552,w655,w678],[w42,w348,w363,w451,w552,w611,w678],[w42,w348,w445,w518,w552,w611,w678],[w42,w348,w445,w552,w611,w664,w678],[w42,w363,w445,w552,w611,w647,w678],[w43,w353,w363,w445,w552,w611,w678],[w44,w348,w363,w445,w552,w611,w678],[w46,w49,w348,w445,w552,w611,w678],[w46,w348,w363,w445,w552,w611,w678],[w46,w363,w445,w552,w611,w675,w679],[w46,w363,w458,w552,w611,w675,w678],[w48,w363,w445,w552,w611,w675,w678],[w49,w56,w363,w445,w552,w611,w675,w678],[w49,w61,w348,w445,w552,w611,w678],[w49,w74,w348,w445,w552,w611,w678],[w49,w132,w363,w445,w552,w675,w678],[w49,w153,w348,w445,w552,w611,w678],[w49,w182,w427,w552,w611,w675,w678],[w49,w184,w363,w445,w552,w611,w675,w678],[w49,w184,w363,w445,w552,w675,w678],[w49,w189,w348,w363,w445,w552,w611,w678],[w49,w189,w348,w363,w445,w552,w678],[w49,w189,w348,w445,w552,w611,w678],[w49,w189,w348,w445,w552,w678],[w49,w204,w348,w445,w552,w611,w678],[w49,w207,w445,w552,w611,w675,w678],[w49,w265,w348,w445,w552,w611,w678],[w49,w323,w348,w445,w552,w611,w678],[w49,w330,w348,w445,w552,w611,w678],[w49,w330,w427,w552,w611,w675,w678],[w49,w330,w458,w552,w611,w675,w678],[w49,w332,w445,w552,w611,w675,w678],[w49,w339,w445,w552,w611,w675,w678],[w49,w343,w348,w445,w552,w611,w678],[w49,w348,w356,w445,w552,w611,w678],[w49,w348,w363,w427,w552,w611,w678],[w49,w348,w363,w445,w552,w655,w678],[w49,w348,w420,w445,w552,w611,w678],[w49,w348,w427,w445,w552,w611,w678],[w49,w348,w427,w552,w611,w678]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 787) (nx := stop_x_6) (decHints stop_P 2945 [0xf00472df000e25e1,0x2df09b72df900e12,0x91e14e09d01e1018,0xb00efd00c74df3e0,0x7b7e7007ba74df7,0x94df70e0994df46e,0x7b0051e00eec2e7a,0x4df7b0251df251df,0x7b0e79d4e7007bf9,0xdf2b6c2b163df100,0x6b31f50f6b6b1143,0x404393df4433f51f,0xdf0e1acf110e05e,0x1372df010e21e10e,0x9972df9112f12f91,0x72dfd72df109af09,0xd0dfb3fbd0df2e1e,0xb0e1bb196e16b11b,0x4b010e21e12114b4,0x661e2df610eab11,0xe2df3e2df106e2df,0xbd0df4e183f62e14,0x41df373dfd1f10e6,0x3df89f4d043df2bc,0x1bde0df6b6b9cfc4,0xdf1e1783df1e131b,0x13e3e73df32e1171,0xe1ad661161f140f3,0x3034df32e1901df2,0x1e1b4e10534df011,0x4cc11df0e31171f,0xdf734df0134dfa4f,0x6311341f6b6b1934,0x44df75f64b66222e,0x6a44df668b8b0e67,0xdfc44df60f44df06,0x12e1b75f1e1b6d44,0x62f75f11bd0df0e6,0xe26b03c6bac1b66,0x8b8b0e7c344df06b,0xdf07c7c254df7c7c,0x654df554df6b0264,0xb6b6b064df75f6b,0xfbd0df6bad6b6b0b,0x7c75f75f7c7cbd0d,0x75f75f6b71f117c,0xf010e26e1170df11,0xf10182df03e9272d,0x196e12110e22e135,0x3df2b6c1473df1bb,0xf212b943dfeaff3,0x3f1bd316e3ae1317,0xe00e44e710e1c114,0x10e0334e1000e0b0,0xc0e3113b112e3b3e,0x834df001634df004,0x4df51e731136d121,0xb74df002e7b1e5d7,0x44502e7fb57bae7,0x1e03e7b33fb4e71e,0x8b8b3e64e7335e7b,0x471df066074df66,0xb330b0b274df0b0b,0x50e25e70b0b663e0,0xb1e7574df002e60e,0x992df0e09c564e1,0xe10962df068f0e,0xe01e23321e01e01f,0xf001f01f20e0b0f1,0x33df2bc13df0b63d,0xf0232b843dfe8f8,0x4d8f2e7dc0f2e8bb,0xfe7d0edb2e48b60f,0xbdb41e8b86f2e40e,0x571df8b42e8bc8fd,0xb4e4384df041e7d0,0x60f48b8b47e7d4ed,0x9116392f30edb5e4,0xf6d6f4e6501df1e,0x16681f61e91e7d62,0xf038a3df067d97d1,0xf31c5f91f336501d,0xe66f0df1e9116384,0xf116699c2f2e94d6,0x336bb13fd3df1952,0x32f3df3110e631cd,0xf6e6f2e630f3e62e,0xdf924f11660e96a1,0x8af80b007f10732,0x4e4a92df44ce1df0,0x10013b1e0a1e41e0,0xbbbbc9f80008f802,0x1bba62dfbbdcfccf,0x1f172df0bb0e2bb0,0x825f837f330012e0,0xfe1f1f1df008899f,0x3b101e01f88bb27,0x802e92dfc9f40580,0x7f00503b3b99f008,0x3b3b57f4e9f203b3,0x3b857fb7f803b4cf,0xb008e4f9f00803b,0x3e306c2df032e01e,0x3f3e02e30e0c7f00,0xe5041df0e03f00,0x41e0aa0e0041df1e,0x809e2df0d1f2a00e,0x1e801d1fdd2df10e,0x330012eb9f4b0d1f,0xfd9f0e897ff4f0e8,0x101eb9f57f8d1fc4,0xe0847f3445022002,0xf0b4e40b2e450440,0x67f6d0df6d0df5d4,0x3af2df044d2f450b,0xaf94f38029f2df00,0xdf1100f3d9f02f36,0xb733df2b633df163,0x3e4f86b6b1e33df2,0x4e400e4e1f402df,0x39a3df2e00b1e40,0x51e80df1df2c0210,0x41e82e0b4e41e80e,0xd3df133b0df10b4e,0xf1dfbbbb60c10c1b,0xbbbb02101001a7fc,0xe0df0e06e160df80,0x273b3b0e83e03e4,0x3ee3dfde3df3b7f8,0xc4f2af33004e315e,0xe8033cf3df27f49f,0xc9f0e8005e313e31,0x47f8020220104df0,0xc204df0867f38f1f,0xd7f6b6b1f1df1104,0x866acdf3df637af3,0x4df8ac2e84b0ac1e,0x8df1df001b2eac64,0x1facac88ac2af89c,0x1eac88f9f8acac8f,0xf3df6bef3df6b1b0,0x244df06b0e26b6ba,0xf54df86b3b2e7c,0xb49f0b0bce1dfa7f,0xbb7c7c887c7c1e86,0x4df744e86b06b6b8,0x64df040e22e0b7e6,0x3e40e0b440e85e4f,0xb2e40e84e41e0,0xb4e41e81e40443e5,0xc0e51e866aa61e80,0x53e80055761df669,0x50442e0500e9c59c,0xdf0029c4e40e82e4,0x42e8d4fe9ff1f674,0x40e2c0e45e80051e,0xb070070b0e4d2f1e,0x61df66fb0e522fbf,0xdf08f88006aa0e75,0x5500efb52efb5661,0x8a1e46e04e41e8fb,0xe81e0b0e4220e42e,0xb05c0df6e80b5e44,0x21df665c0df1e2c4,0x21df2c2c1e80077d,0x5c0df5c0dfd21dfd,0x2e40e85e41e80070,0xb4e4184df046e82c,0x4f702db4e41e82ed,0x6b6e81e05855020f,0x6aa772edb284df0,0xb112df701edb1e80,0xe80e6b6e40e56e86,0x45e025e40e6b6e45,0xdf3e80402e4aaf1e,0xa77c21dff01dff01,0xdf882c2c97f2c81e,0xe02c2c44c21dfc21,0x55861dffb50efb0,0xefb0e58585853e80,0x4df0f2f6e8fb5500,0x8000e2c772ef2fc9,0xef2f1e82c2c25f2c,0x4e45046e82c2c701,0x24e0b2e44e83e0b,0x1e5020e0212df488,0x84df660e23e70e0,0x5f85f60b94df03e6,0xdfe3770e6b764e78,0x1e303f0df3f0df00,0x39f00712df00caf,0xf0401df001e304af,0x5f01e31e00e3003a,0xf24dfc3f0122df1,0x17faa22f045f2bf,0xe0f7f4e0712df0e,0xb12df4e01e401df,0xf0e0303001bf00bf,0xb6bbaf11004cc11d,0x24e045f02bf3e2f6,0x1f6e7001e7b05002,0xe32e04e17b0e7c,0x2f10e0824df724df,0xaa5e1cf5f11e0112,0xa884df784dfa0e8b,0xe12001e766f1e74e,0xe24e1201e9012f02,0xe50e21e79111e00,0xf1e17bae74002e7b,0x6604b00220e0271d,0xe0df00613e04e100,0xe40f74df00220e0e,0x8b01e45e00e41ea1,0xc6e06e477334e02e,0xb44ec518f7b7b1ee,0x8a0df1e172f0df7,0xe1001e604b00220e,0x2004b4b2e0611e02,0x1e604b000e21e1,0xdf610e02e10e03e1,0x7f10c33df2b0bd83,0xfd13df115bf01a00,0x60e1d11df1e1f83d,0xf15bf0010e6d33df,0xe13df01e6166132d,0x32df0e6c5e0093df,0x93f332df3e01104,0x200612e00e13e021,0xe3df0e0ae3df01e1,0x13e05e110f01e609,0x602019e3df1e1610,0x12e05e10c04df01e,0xc04df1e010f1e16,0xe100614e02e12066,0x1e604b01ae3df1,0x221e60612e05e1,0xb001e60544df004b,0x100661e060e03e1,0x4df00220e00c0660,0x31e0054df8b8b014,0x5bf00c54df6b6b0,0xc0df1c0df006c06c,0xe01c0df1c0df001,0x220e010f1e0ce1df,0x5e7001e60e74df00,0x1e61e04e7600e6,0x10a01df1e16605e7,0x1331003e64b010e2,0x632df6611532df6e,0x72df000e25e1611,0xf8f01e1048f01e90,0xe25e10093e12e0,0x12e02e1001e904b0,0xdf0e7007b7b4e091,0x74df1e00e40e7a94,0xe7f8f4e7001e7b0c,0x1e7b0500224e07b0,0xb447b0e768f6e700,0x2ccf0e0200e92df3,0x62df1e01e29b9b5e,0xe0131df990e010b,0x2e02087f0201bbbb,0xf04e1131df131df2,0xf991e01e14e04c2d,0x141df1e10e0141d,0x2e02e704055e010e,0xf0e0961df7aa6bfa,0x9b9b0d70df00cf2d,0x62df990e021e01e2,0xaf00e211bbbb2e0c,0x11dfa11df20e020f,0x82dfa8e0a83df00a,0x583b151df151df8,0xe7513df7542df402,0x442df80e72e7b552,0x33df2b000c7b7b88,0x12b2b100a021001a,0x91b33df66e1f13df,0x42df2b12e2b10019,0xf91e12e90e2b0e17,0xc0293df023df062d,0xb063df2b752df0e6,0x2df0e02b2bf42df2,0x362df0942df0e295,0xbbb199dbf99342df,0xbabf0138f028f11b,0x32df9152df2b87f2,0x652df1a8f352df9e,0xdf162df642df1e1f,0xf2b852df2b2e1123,0xf0e12e9052dfe42d,0xf2b7bfcd0df38f28,0xdfa42df842df2b3b,0x3f9bf1b42df99242,0xe12e9faf2b2b113,0xbb0f2b12b99c42df,0x1998fd3f9252df12,0x11c111c483df1c4e,0x2df10e12f110220e,0x6e1cbf001562df46,0xb8b0a83df004e2dd,0x4e040b0b1ea0e048,0x9b0e0e0ff52dfa,0x90e021e00e21e19b,0x262df0e0282df02e,0x70df910011e01e10,0xc110c9d3df0c14ed,0xe16c6c2e90220e00,0xe12009110762df02,0x2e90e02e10e00e20,0x2001e7b6e294e10,0xb6e02001e7b0772e,0x72e04e2007b7b4e0,0xe131031101e7b01e,0xe13c113c8f3df3c1,0xf10482df03e90222,0x7f196e1d52dfc52d,0xe12110e21e132e12,0x2df1048f03e90e2a,0x204e1c9f190e154,0xe23e90e05e1001e9,0x90904df06e192e11,0x203e92e02e1201e,0x29b9b0091001e10e,0xabf00201fbf1e04e,0xbbb0e0231df990e0,0xb231df231df1e01b,0x1df02e20e0200cbc,0xe0e42df0022001e6,0x201bbbb2e012f990,0x1012f12f2022e020,0xe20e901e210e78f,0xbf02e901d62df2e1,0x1e1052dff42df0e,0xf10e62df2e012f99,0x99f017e12]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w49,w348,w435,w445,w552,w611,w678],[w49,w348,w445,w552,w601,w611,w678],[w49,w348,w445,w552,w611,w635,w678],[w49,w348,w445,w552,w611,w655,w678],[w49,w348,w445,w552,w611,w678,w679],[w49,w348,w445,w552,w611,w678,w683],[w49,w348,w445,w552,w611,w678,w689],[w49,w348,w445,w552,w655,w678],[w49,w348,w458,w552,w611,w678],[w49,w362,w445,w552,w611,w675,w678],[w49,w363,w427,w552,w611,w675,w678],[w49,w363,w427,w552,w611,w675,w678,w686],[w49,w363,w428,w552,w611,w675,w678],[w49,w363,w437,w552,w611,w675,w678],[w49,w363,w440,w552,w611,w675,w678],[w49,w363,w444,w552,w611,w675,w678],[w49,w363,w445,w550,w611,w675,w678],[w49,w363,w445,w551,w611,w675,w678],[w49,w363,w445,w552,w605,w611,w675,w678],[w49,w363,w445,w552,w605,w675,w678],[w49,w363,w445,w552,w614,w675,w678],[w49,w363,w445,w552,w662,w675,w678],[w49,w363,w445,w552,w669,w675,w678],[w49,w374,w445,w552,w611,w678],[w51,w363,w445,w552,w611,w675,w678],[w53,w182,w445,w552,w611,w675,w678],[w53,w330,w445,w552,w611,w675,w678],[w53,w348,w363,w445,w552,w611,w678],[w53,w348,w445,w552,w601,w611,w678],[w53,w348,w445,w552,w611,w678],[w53,w363,w426,w552,w611,w675,w678],[w53,w363,w445,w552,w601,w611,w675,w689],[w53,w363,w445,w552,w605,w611,w675,w678],[w53,w363,w460,w552,w611,w675,w678],[w54,w363,w445,w552,w611,w675,w678],[w56,w363,w445,w552,w601,w611,w675,w678],[w56,w363,w445,w552,w611,w675,w678],[w58,w323,w348,w445,w552,w611,w678],[w60,w363,w403,w445,w552,w611,w678],[w61,w114,w348,w552,w611,w678],[w61,w189,w348,w363,w445,w552,w611,w678],[w61,w189,w348,w363,w445,w552,w678],[w61,w348,w363,w445,w552,w655,w678],[w61,w358,w363,w445,w552,w611,w675,w678],[w61,w363,w422,w552,w611,w675,w678],[w61,w363,w445,w550,w611,w675,w678],[w61,w363,w445,w552,w605,w611,w675,w678],[w61,w363,w480,w552,w611,w675,w678],[w62,w363,w445,w552,w605,w611,w675,w678],[w63,w363,w445,w552,w611,w675,w678],[w64,w363,w445,w552,w611,w675,w678],[w66,w348,w445,w552,w611,w678],[w66,w363,w420,w552,w611,w675,w678],[w66,w363,w435,w552,w611,w675,w678],[w66,w363,w445,w552,w601,w611,w675,w678],[w66,w363,w445,w552,w611,w617,w675,w678],[w66,w363,w445,w552,w611,w675,w678,w680],[w68,w363,w445,w552,w611,w675,w678],[w69,w323,w348,w363,w445,w552,w611,w678],[w69,w343,w348,w363,w445,w552,w611,w678],[w74,w78,w363,w445,w552,w611,w675],[w74,w114,w348,w445,w552,w611,w678],[w74,w189,w348,w363,w445,w552,w611,w678],[w74,w189,w348,w363,w445,w552,w678],[w74,w348,w363,w445,w552,w601,w611],[w74,w348,w363,w445,w552,w655,w678],[w74,w348,w445,w518,w552,w611,w678],[w74,w348,w445,w552,w611,w664,w678],[w74,w363,w373,w445,w552,w611,w678],[w74,w363,w374,w445,w552,w611,w678],[w74,w363,w445,w510,w552,w611,w678],[w74,w363,w445,w540,w611,w675,w678],[w74,w363,w445,w552,w611,w647,w678],[w74,w363,w458,w552,w611,w675,w678],[w74,w363,w488,w552,w611,w675,w678],[w75,w348,w363,w445,w552,w611,w678],[w78,w363,w445,w552,w601,w611,w675],[w78,w363,w445,w552,w611,w675],[w108,w363,w445,w552,w611,w675,w678],[w111,w363,w445,w552,w611,w675,w678],[w112,w363,w445,w552,w611,w675,w678],[w113,w348,w363,w445,w552,w611,w678],[w114,w153,w348,w552,w611,w678],[w114,w189,w348,w445,w552,w611,w678],[w114,w204,w348,w445,w552,w611,w678],[w114,w323,w348,w445,w552,w611,w678],[w114,w343,w348,w445,w552,w611,w678],[w114,w348,w445,w552,w601,w611,w678],[w114,w348,w445,w552,w611,w655,w678],[w114,w348,w445,w552,w611,w678,w683],[w114,w348,w445,w552,w611,w678,w689],[w114,w363,w445,w550,w611,w675,w678],[w115,w348,w445,w552,w611,w678],[w116,w363,w445,w552,w611,w675,w678],[w119,w348,w363,w445,w552,w611,w678],[w120,w330,w445,w552,w611,w675,w678],[w120,w348,w445,w552,w611,w678],[w122,w363,w552,w611,w675,w678],[w123,w363,w445,w552,w611,w675,w678],[w131,w363,w445,w550,w611,w675,w678],[w132,w330,w363,w445,w552,w675,w678],[w132,w348,w363,w445,w552,w611,w678],[w132,w363,w518,w552,w611,w675,w678],[w132,w363,w552,w611,w670,w675,w678],[w136,w363,w552,w611,w675,w678],[w138,w348,w363,w445,w552,w611,w678],[w138,w363,w518,w552,w611,w675,w678],[w138,w363,w552,w611,w670,w675,w678],[w139,w363,w445,w552,w611,w675,w678],[w147,w363,w445,w552,w611,w675,w678],[w148,w189,w348,w363,w445,w552,w611,w678],[w150,w363,w445,w550,w611,w675,w678],[w151,w358,w363,w445,w552,w611,w675,w678],[w152,w363,w445,w552,w611,w675,w678],[w153,w189,w348,w363,w445,w552,w611,w678],[w167,w189,w348,w363,w445,w552,w611,w678],[w167,w348,w363,w445,w552,w611,w678],[w173,w348,w363,w445,w552,w611,w678],[w175,w348,w363,w445,w552,w611,w678],[w180,w348,w363,w445,w552,w611,w678],[w182,w358,w445,w552,w611,w675,w678],[w182,w363,w437,w552,w611,w675,w678],[w182,w363,w445,w550,w611,w675,w678],[w183,w363,w445,w552,w611,w675,w678],[w184,w277,w363,w552,w611,w675,w678],[w184,w330,w363,w445,w552,w675,w678],[w184,w348,w356,w363,w445,w552,w611,w678],[w184,w348,w363,w445,w552,w611,w678],[w184,w358,w363,w445,w552,w611,w675,w678],[w184,w363,w489,w552,w611,w675,w678],[w186,w189,w348,w363,w445,w552,w611,w678],[w186,w348,w363,w445,w552,w611,w678],[w187,w353,w363,w445,w552,w611,w678],[w189,w204,w348,w363,w445,w552,w611,w678],[w189,w265,w348,w363,w445,w552,w611,w678],[w189,w272,w348,w363,w445,w552,w611,w678],[w189,w272,w348,w363,w552,w611,w678],[w189,w323,w348,w363,w445,w552,w611,w678],[w189,w323,w348,w363,w445,w552,w678],[w189,w330,w348,w363,w445,w552,w611,w678],[w189,w330,w348,w363,w445,w552,w678],[w189,w343,w348,w363,w445,w552,w611,w678],[w189,w348,w356,w363,w445,w552,w611,w678],[w189,w348,w363,w375,w445,w552,w611,w678],[w189,w348,w363,w420,w445,w552,w611,w678],[w189,w348,w363,w420,w445,w552,w678],[w189,w348,w363,w435,w445,w552,w611,w678],[w189,w348,w363,w445,w552,w601,w611,w678],[w189,w348,w363,w445,w552,w601,w678],[w189,w348,w363,w445,w552,w611,w655,w678]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 787) (nx := stop_x_6) (decHints stop_P 3024 [0x211c1f11444df2e1,0x41df99005e11e00e,0x2206bf0e0bbf0e09,0xf3b0e1941df1e100,0xb1f54df0e13b664d,0x1e211df912028e13,0x764df3b3e10e0bb1,0xdf91202ce13b113b,0xe0bb012f0df19f22,0x864df0e00ecd0df3,0xf0762df0130024e0,0x672df6e06c38f028,0x900772df0a4f900,0x1f1df01000ea4f,0xe103afbb00f72df1,0x2ce18118964df80,0xe10e0bb0104e01f2,0xe16b110da64df0d0,0x110bb013e01f202a,0x52df8e0b64df0033,0xe01f3e0e52df0016,0x1012f1e01fa72df1,0xdfcd0df10bbbb1e0,0x782df01762df1cd0,0xe1200201e90ebf00,0x8f6c28f1e904c4c2,0x104c2e04c9901e13,0xdf17ea4f872dfa4f,0x70df00f7fbaf0382,0xf0212f09d3df12ef,0xdf1f8f00e24e040d,0xe21764df19d1964,0xf752df0782df02e9,0xe040df9e21e1852d,0x5e44e020e037f017,0x55fb3d0cfefd1e40,0x20e022e0e62df202,0x2dfa007e7001e7b0,0xc94df2e07b7baa07,0x4ebb0e0433050e0,0xecec1ea172dfa2e,0x1e7b050e0d94df2e,0xbaa272dfa007e700,0x1e7b020e022e07b7,0xbaa472dfa007e700,0xdf0e0e94df2e07b7,0x405ebb0e04330974,0xaa72dfa1e04394df,0xe0f94df4e0ecec1e,0xebb001e7b0a74df0,0x2dfa1e04994df405,0x74df3b007b7baab7,0x2e6b4e7b35f488b,0xbb1e7b2e07b7b110,0xb7baa182dfa3e04e,0x6e720e044055e07,0x55e07b7b1ea48fa0,0xbbfa004e720e0440,0xf1e21e70e31df7aa,0x1e700e20e7b0882d,0x9e22e0b002e7b0e2,0x2e01e42e601df2e4,0x5e71e01e7b050022,0xdf7b7baa982dfa00,0x42e3bd82df3b4092,0xe3b4477892df71e,0xe25e1448e0b1e70,0xe3b6e13002e94b01,0xe192e13b13b2e90,0x3b2111b1bc64df1b,0xb12e170df1e1b9e1,0x113132e1292df11b,0xdf1b2123b692df3b,0x92df213b3b2e9192,0x492df1e91e1b2e13,0xf82dfe82df9592df,0x1b3b1b3b991b0e19,0xbbb8e170df1e1b3b,0x4df002e7b250e71b,0x92df77d82df6e787,0xdf0400a4df7b2e71,0xdf3b0af792df4292,0x5392df440e73b874,0xb3b6e73b222e7b2e,0x24e07b2e7692df73,0x4ebb1e01eec0e02,0x53b0eec0ea992dfa,0xdf6e3b0b92df3440,0x2ebb002eec53bd92,0xdcfbb3b441e3b0e0,0xbbb00eec3b3bbbbb,0xc66ad3df62e1211b,0xaa2e16c6c5e61e10,0x60500221e62e0611,0xb066aa1e02e7001e,0xb6ed2df600f2df24,0x2e6be22e4b025e4,0x1b1a2df19f02a2df,0x57f01b7e7c0df1e,0x9b9b2b433df2b0c,0x223df6687f2b19f0,0xb0012e6533df12e6,0xe62b661e2ba61df2,0xb1b0e61a2df2b2b1,0xce3df0e0110e061,0xe0660aa10201e60e,0x1b001e60e02a2df2,0xf520787880e06600,0x1e40e1b2e4be24c,0x400e32ea0e04334e,0x4aa1e0444e0294df,0xe4be20800fb721df,0xb4020e404401e0b2,0x33640044334556e3,0x53b50b53b54e3b66,0x44330e46e3bfb0e,0xb51e46e3b6633640,0x2df0fb50fbfb0e53,0x5e21afcb0e41dfba,0x2770df8b8b0ca2df,0x8a2df05af0e7f00e,0xdf01af1e770df1e2,0xa2df77f5a2df02b2,0xf07a2df62f1b2dfa,0x3e20ca2df02e770d,0xf7e770df1e2da2df,0x2dfa9e20f9f0ea2d,0xfaa0e0331df0eaca,0xe0331df331df4a2d,0xfa2e0331e0c94df1,0xb2e0031df0eada2d,0x87031df031df0e9,0x5af003720ea2df0,0x556e3b20e7f40082,0xb207733640044334,0xb53b3b3b2df1b1e3,0x4da4d80f51e73b53,0x31310304df0bb2df,0xe0440cb2df9b2df0,0xf661e06e11e0ce35,0x1e10e01e10e0241d,0x93df10e0241df100,0x3df0e16cf008d105,0x1b243df1b1b2e132,0x11e1b58f16cf001b,0xeef0df2e190f0e1b,0xdf10010e01e1001,0xe0514df004e101ef,0xe0461df14e02e131,0x62e04b00224e1b10,0xb001e1b0e0b21df6,0x1df0010e08d001b1,0x4df01b0e0b21dfb2,0xf8b8b2e0ed3df0f3,0xb0b6cf03b4e0ff0d,0xf00ff0dfff0df000,0x6b2e0ff0dfff0d,0x12e02e0b661e06e1,0x4e45e1b2e02e0b1,0x1df661e76e04e42e,0xe0641df1e70e064,0x3e40041ea3e46e07,0x5e70e0441df666e0,0xb7b6e071ea0441df,0xc2df4e70e0341df7,0x6e070e0341df0e74,0x6e15e4002e0b3e4,0x3741e31e0108e31e,0x5035c2df00af047e,0x3040b00b0046e31e,0xc2df31e01e31e0be,0xe56e8ce32e05e36,0xe72e42e85e0b4e4,0xe044008e74e455e0,0x1e45e04e0b4e457,0xf03e632e6cbcb110,0xe04dfd04df10b34d,0xf66fc2df60e106e1,0xb200e6de0df1de0d,0x4b0ee24b4b993df4,0xdf002e64e4b29f2e,0xf16001d2df1e10d2,0x9f01606f16f62d2d,0xb20a3df423df020d,0xe2b201df201df0e2,0x2b2bf53dfe53df0,0x2df4b2b0cf1e2b0e,0xfd1f166bd2df663d,0x2b01010d2df2b1d1,0xf5d2df1a2df19f0e,0xb6e126f6d2df4b2d,0xab110221e1183df1,0x1ad2df9d2df10e,0x3f1b1b1c5e1cd2df,0x3df61e12124b0e1a,0xb2e64b010e22e17d,0x30e10e60c1004e12,0x22e16f3df61e1212,0x7d2df002e64b010e,0xb0e1c4f10e63c5e1,0x4df0211954df10e3,0xb3b24b102129e145,0xe0811e411df61b1,0xe0364df01e4c00e1,0xe0104c0200b11df2,0x20e02a2df2e02b0,0x301df0fd2df04b0,0xe301df06003cf,0xafd1f005e2df1011,0xdae1a54df1b0e104,0xd1f012eb9f3e1b0,0x3e0464df01e3d011,0x9f3e08d2df00103d,0xab1eb9f2e2df1eb,0x3041e0d1fd1f1e01,0x484df0e0794df1e0,0x21df3e0304030a0f,0xe21dfe21df2e2dfe,0x1100dc0dfbf0df00,0xf02e94b3e20ecb13,0xe64b6e20c1f0b54d,0x4b5e21e18e2df002,0xe0d1f017e6c0df3e,0x2e802e2c2e030458,0xdf1e02c2c9e2df2c,0xcbcb11008b0df8b0,0x6e1221003e64b2e6,0xce2df61be2df0e10,0x3e20e607f107f66,0xecb1311441e0b8e,0xe22e12e22e94b3e2,0x2df0fe2df02e64b1,0xf3e4b5e21e11cfde,0xdf2e047f017e9c0d,0x51e9b2e0b4f0ec2,0x9b0f2df9b7e2021f,0xbb4f001f2df1e22e,0xfb6fb4f2f2df51e9,0xb0e9f051e9bb4f56,0x3e0ae0b3045e01e9,0x4e0b4e43e00e0b5,0xe022000e4002e47e,0xdc2df0145e70e4a,0xf33e0aa3df00221e,0x8aa8802001e8d0d,0x6bf3e03f2df0011,0xdf3e0111e8d0df1e,0x7000f0df0f0dfc94,0x2e2c3f2df2c2e01e,0x4001e71e0f0df0e0,0xb02e42e02e0b502e,0x2e0b31df041e01e0,0x2e400fe200b041ea,0x473f444f2df40e9b,0xdf3310226e18e0b4,0xf2df1b8e12002a41,0xdf1e1b8d18d1b1b5,0x41df51e8d67f1a41,0x775f2df7152e722b,0x41df51e8d4a2df8d,0xe0b423e40b4d4f5b,0xd2f440e52e41e8d2,0x3e04e0b6e45e00b4,0x4e0b4e40e56e81e4,0xdf2b263df21e488,0xbcb0933dfca0dfca,0xdf0044332e07bf02,0xe300374df0e0894,0xf2e02efba474dfa0,0x9cc31df0e9c0e0a0,0x4556e88f2df70200,0x851e85e9c4004433,0xc2b20209c51e9c85,0xf09b9b0933dfecf6,0x2b563df36faf0d2d,0xf703df6d23df2b6c,0xdf4d2cf403dfe11d,0x3dfef2df242df103,0x3dfac0dfac0df80,0x11df0ac0dfac0df6,0x3df0e2303df00ee,0x331664d103df4b00,0xdefcae230df0b0b1,0xfcc03df5efc504df,0x606a03df3e65e32e,0x99013df113e65e36,0xe93f03df33e03df1,0x64e933160e4d3e65,0x213df699413df116,0x6e46b466313df166,0xa4df2e03e4e64df7,0x4df600e35e450e01,0xdf2e01e41e03e4f6,0x34e402b3df0e02a4,0xe03e0b174df0b00e,0x224e00e4002e43,0xe81e40e05e0b4e45,0x5e0b4e41b3df0040,0xb0b613df442df45,0xe400441e80e1b1e4,0x212041e74e7b0e81,0x8116c10f2e131b1b,0x613df1e80387cf1e,0x8800e11ead0df4b8,0x88542df2e8110b0b,0x3df8440111ead0df,0xe40e51e87cf0e71b,0x30e0b2e42e85e0b4,0xc23df2b6c2b763df,0xdf1f0f8cff23df4d,0x23e11b913df1ba13,0x3114b010e2103112,0xdf1fc3dfec3df10e,0x1e1f0f1b1b3e13b0,0xe2b03342e2b0082f,0x406442b2b7e45041,0x4d131b1c11c03314,0x4c18cf053dfe23df,0x23df11f41df0214c,0x1df0e2bcbcb02615,0x42df0cfa23df61f4,0xb23dfcb000e2b668,0xcf0eca0df00b3df0,0xa3df1b66ca3df662,0xae2df923df1b31ff,0x23df06060b0b1b1b,0x942df742dfb23df6,0xf5b2df723dfa42df,0xf10f01b1b96f823d,0x155f165f6c060c10,0xf155f165f0ed11df,0xe12e66c11e6033d,0x6c0e02101011e6,0xb10e2b0011e2b12b,0x991616c3e1623df2,0xdf934df912b2b0e1,0xb31b1b3cc11dfc11,0xb21216ca34df2e10,0xdf31e34df1e131b1,0xcb01e151f1b1b404,0xe2df263df02022cb,0x2b653dfde2df2b0b,0xbb61df2b0062babf,0x15e60b660e2b11e2,0x62b2b8bf2b2b1cf6,0x2dff04df1106612e,0x53df8e2df2b021dc,0xb1b3b85f85f60e18,0x532df763df131331,0x53dfe82df2b663df,0xf1d53df1663df11d,0xdf1331b9cf1b353d,0x82df111e1b8e1743,0xf1bdb2df1b1b0e1f,0xfa104c10f01b1bb1,0xd343df0b2b28f065,0x712dfb43df14]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w189,w348,w363,w445,w552,w611,w678,w681],[w189,w348,w363,w445,w552,w611,w678,w683],[w189,w348,w363,w445,w552,w611,w678,w689],[w189,w348,w363,w493,w552,w611,w678],[w189,w348,w445,w518,w552,w611,w678],[w189,w348,w445,w552,w611,w664,w678],[w189,w363,w445,w552,w611,w655,w678],[w193,w343,w348,w363,w445,w552,w611,w678],[w193,w348,w363,w445,w552,w611,w678],[w198,w363,w374,w445,w552,w611,w678],[w204,w303,w348,w363,w445,w552,w611,w678],[w204,w303,w348,w363,w445,w611,w678],[w204,w327,w348,w363,w445,w552,w611,w678],[w204,w343,w348,w363,w445,w552,w611],[w204,w348,w356,w363,w445,w552,w611],[w204,w348,w363,w445,w552,w611,w639,w678],[w204,w348,w363,w445,w552,w611,w655,w678],[w204,w348,w363,w445,w571,w611,w678],[w204,w348,w445,w518,w552,w611,w678],[w204,w348,w445,w552,w611,w664,w678],[w205,w348,w363,w445,w552,w611,w678],[w207,w330,w445,w552,w611,w675,w678],[w207,w445,w552,w611,w675,w678],[w219,w348,w363,w445,w552,w611,w678],[w220,w363,w445,w552,w611,w675,w678],[w222,w348,w363,w445,w552,w611,w678],[w243,w348,w363,w445,w552,w611,w678],[w248,w348,w363,w445,w552,w611,w678],[w251,w348,w363,w445,w552,w611,w678],[w262,w363,w445,w552,w611,w675,w678],[w265,w348,w363,w445,w519,w552,w611,w678],[w265,w348,w363,w445,w545,w552,w611],[w265,w348,w518,w552,w611,w678],[w268,w363,w445,w550,w611,w675,w678],[w270,w363,w445,w552,w611,w675,w678],[w272,w348,w363,w552,w611,w678],[w278,w363,w552,w611,w675,w678,w689],[w288,w348,w363,w445,w552,w611,w678],[w292,w308,w363,w445,w611,w675,w678],[w297,w348,w363,w445,w552,w611,w678],[w303,w348,w363,w445,w552,w611,w678],[w303,w348,w363,w445,w611,w678],[w305,w308,w363,w445,w611,w675],[w322,w348,w363,w445,w552,w611,w678],[w323,w348,w363,w445,w519,w552,w611,w678],[w323,w348,w363,w445,w545,w552,w611],[w323,w348,w363,w445,w552,w611,w655,w678],[w323,w348,w363,w445,w552,w611,w678,w689],[w323,w348,w363,w445,w552,w655,w678],[w323,w348,w445,w518,w552,w611,w678],[w323,w348,w445,w552,w611,w664,w678],[w323,w363,w374,w445,w552,w611,w678],[w323,w363,w445,w552,w611,w655,w678],[w324,w348,w363,w445,w552,w611,w678],[w326,w353,w363,w445,w552,w611,w678],[w327,w348,w363,w445,w552,w611,w678],[w328,w348,w363,w445,w552,w611,w678],[w328,w363,w445,w552,w611,w675,w682],[w329,w363,w445,w552,w611,w675,w678],[w330,w348,w363,w445,w552,w655,w678],[w330,w358,w445,w552,w611,w675,w678],[w330,w363,w427,w552,w611,w675,w678],[w330,w363,w437,w552,w611,w675,w678],[w330,w363,w440,w552,w611,w675,w678],[w330,w363,w442,w552,w611,w675,w678],[w330,w363,w445,w550,w611,w675,w678],[w330,w363,w445,w552,w605,w675,w678],[w330,w363,w445,w552,w614,w675,w678],[w330,w363,w445,w552,w662,w675,w678],[w330,w363,w445,w552,w669,w675,w678],[w331,w363,w445,w552,w611,w675,w678],[w332,w348,w363,w445,w552,w611,w678],[w332,w363,w445,w552,w601,w611,w675],[w332,w445,w552,w611,w664,w675,w678],[w333,w363,w445,w552,w611,w675,w678],[w338,w348,w363,w445,w552,w611,w678],[w339,w348,w445,w552,w611,w678],[w341,w363,w445,w552,w611,w675,w678],[w343,w348,w363,w445,w519,w552,w611,w678],[w343,w348,w363,w445,w545,w552,w611],[w343,w348,w363,w445,w552,w601,w611],[w343,w348,w363,w445,w552,w611,w654,w678],[w343,w348,w363,w445,w552,w611,w655,w678],[w343,w348,w363,w445,w552,w611,w683],[w343,w348,w445,w518,w552,w611,w678],[w343,w348,w445,w552,w611,w664,w678],[w344,w348,w363,w445,w552,w611,w678],[w346,w348,w363,w445,w552,w611,w678],[w347,w348,w363,w445,w552,w611,w678],[w348,w349,w363,w445,w552,w611,w678],[w348,w352,w363,w445,w552,w611,w678],[w348,w356,w363,w445,w552,w601,w611],[w348,w356,w363,w445,w552,w611,w655,w678],[w348,w356,w363,w445,w552,w611,w662,w678],[w348,w356,w363,w445,w552,w611,w683],[w348,w358,w363,w445,w552,w611,w678],[w348,w358,w445,w552,w611,w678],[w348,w361,w445,w552,w611,w678],[w348,w362,w363,w445,w552,w611,w678],[w348,w363,w367,w445,w552,w611,w678],[w348,w363,w375,w445,w552,w611,w678],[w348,w363,w377,w445,w552,w611,w678],[w348,w363,w394,w445,w552,w611,w678],[w348,w363,w400,w445,w552,w611,w678],[w348,w363,w404,w445,w552,w611,w678],[w348,w363,w420,w445,w552,w655,w678],[w348,w363,w427,w552,w611,w678],[w348,w363,w431,w552,w611,w678],[w348,w363,w437,w552,w611,w678],[w348,w363,w440,w552,w611,w678],[w348,w363,w441,w552,w611,w678],[w348,w363,w445,w507,w552,w611,w678],[w348,w363,w445,w513,w552,w611,w678],[w348,w363,w445,w525,w552,w611,w678],[w348,w363,w445,w532,w611,w655,w678],[w348,w363,w445,w532,w611,w678],[w348,w363,w445,w549,w611,w678],[w348,w363,w445,w550,w611,w678],[w348,w363,w445,w552,w601,w611,w655,w678],[w348,w363,w445,w552,w601,w611,w689],[w348,w363,w445,w552,w601,w655,w678],[w348,w363,w445,w552,w603,w611,w678],[w348,w363,w445,w552,w605,w611,w678],[w348,w363,w445,w552,w606,w611,w678],[w348,w363,w445,w552,w606,w678],[w348,w363,w445,w552,w607,w611,w678],[w348,w363,w445,w552,w611,w613,w678],[w348,w363,w445,w552,w611,w614,w678],[w348,w363,w445,w552,w611,w615,w678],[w348,w363,w445,w552,w611,w627,w678],[w348,w363,w445,w552,w611,w631,w678],[w348,w363,w445,w552,w611,w635,w678],[w348,w363,w445,w552,w611,w638,w678],[w348,w363,w445,w552,w611,w639,w678],[w348,w363,w445,w552,w611,w640,w678],[w348,w363,w445,w552,w611,w649],[w348,w363,w445,w552,w611,w649,w655],[w348,w363,w445,w552,w611,w649,w655,w678],[w348,w363,w445,w552,w611,w649,w678],[w348,w363,w445,w552,w611,w653,w678],[w348,w363,w445,w552,w611,w654,w678],[w348,w363,w445,w552,w611,w655,w678,w683],[w348,w363,w445,w552,w611,w662,w678],[w348,w363,w445,w552,w611,w669,w678],[w348,w363,w445,w552,w613,w678],[w348,w420,w518,w552,w611,w678],[w348,w435,w518,w552,w611,w678],[w348,w445,w518,w552,w601,w611,w678],[w348,w445,w518,w552,w611,w655,w678],[w348,w445,w518,w552,w611,w678,w683]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 787) (nx := stop_x_6) (decHints stop_P 3503 [0xdffa3dfd34df6b6b,0x4d443df9bf16b913,0xb0d6b6b19cf743df,0xf103d301e1301131,0x63df14d643df652d,0xdf0e531df2e2b4c8,0xabab403df4b2bca0,0x13df0c033dfbc3df,0xb404df50fd34dfa,0x32df863df033df0b,0xf952df2e2b432df1,0x6b2df153df2b2b3b,0x58f353dfa2f253df,0x4b2ba23df1e2b0e0,0xe41df2b453df2e2b,0x1b66cc3df66503df,0x1df2b523df1bacac,0x53df2b2b06062b20,0xb2b8bf653df2b2b5,0xf5a2df1e2b853df2,0x53df7b2df953df77,0xf1e2b0e01b1b44fa,0x703df0b3df2bb23d,0xdf0c55fdc3df8b8b,0xf0fb11dfb11df201,0x5bf055fe34df6b6b,0xdfb53df1e2b0b0b0,0xcb2fc53df2b2b8b2,0xb2b6cfd53df6c2b6,0x863df0e431df002,0xe038f3e0202b065f,0xf463df0e0363df3,0x3c13c1e0663df00d,0xf112b02e10b31b1b,0xf031d63df0e2273d,0xf4b0c63df0e2073d,0x300e1ac3df33a03d,0xd2df173df110b0b1,0x2dfc52df1273df17,0xdf9b2dfe63df66d5,0xe40224e711a1ff63,0x13e49c3df448b8b0,0xe3ed5efc43e70e41,0xf1b0c3df1e1b0e14,0xd1beb3df1b1bdb3d,0x1a73df1b1b2e11be,0xf11db3df4e3df00e,0xe12e3b73df130e3d,0x1e10e3df1eb3df60,0x222e1c73df661e93,0x11e3df1fb3df95e1,0x3dfc34df10e1c96e,0x4f283df3b0df110c,0x30013e3df02c3dfa,0xbefc313d73df11c1,0x7efc4e3dffcc34df,0xb222e1b2efc383df,0xe8b1b1b1e1c4b1b1,0x1b4c3df3c3df1b0,0x2e1b1c2e1b6e3df0,0x2df1c111c1b1c1b1,0x6b6b54f1b1c1c7a,0xe8b383dfc03df022,0x6c3df5c3dfa73df0,0xf0564df0283dff0f,0x1c8e3df7e3dfb73d,0x1cf61df3cc73df1e,0xf1c1c6bad6bc73df,0x3df1c1cab2dff73d,0x1e3001c1c1134f08,0x2e311002b1e30220,0xdf8d2df583df3300,0xe49e01e3e52df683,0x883df2e2444e0b4,0x983dfaa1e0448b8b,0xbaa2e4ce2440b0b0,0xb44a6f44b83df48,0xd41df331e06e18e,0xe0d41df13e02e12e,0x6e11e4006e0b5e48,0xdf0016b3df331022,0x1493df1b1b5e13b0,0x9cf1df1bcd0e1b0e,0x331606a93df3e65e,0x1df1166c93df65e9,0xf16066051df00905,0x9b004e2b0266b93d,0x10e030a93df4b3e0,0x93df001102baa030,0x93df1e0262df3e0f,0x228e120fe93df0d,0x3a3df0012a3df331,0x1b1b1a3df1b4e100,0x91f1e1b1c0e11c,0x8e0b2e7b550e21e7,0x31df0e0b50b0b3e7,0x4dfa93df0334df06,0x3df17a3dfd93df21,0xf0fa0dffa0df105a,0x31df1e14a3dffa0d,0x6b93df610e35e1b6,0x1b116e93df6d24df,0xf105f666a3df614e,0x1e264a3df61b1b05,0x3df1e4b0993df24b,0xf2e4bf93df2e4bc9,0xdf002e6cbcb21a3d,0xe28a2df5e21e1523,0x66a3df16005a3df2,0xe0df1df01681fc5f,0xe04331ea1e044333,0xe0224e0fb9e0df5,0xa007706e71e01e7b,0xfe4b7b7b1eaaa3df,0xca0df002e60ecb04,0xdf0e060ba3df1e1b,0x70f01b0362df00b3,0xea3df1b600da3df0,0xe0e4f01b623fd5f6,0xb8b1e42b3df1e48,0x14d4e66f0df1e19e,0x8b006113b3df665e,0xe40220d61df742e,0x8b4400e8b1e47733,0xefa0df447b3df48b,0x1893df004e631e15,0x39b3df1ab3df665e,0x5b3dfbefc3130f2e,0x117fefc793dffcfc,0x8c8c1b18c8c133fc,0x22df1c3df4b3df1b,0xefc8b3df1b693dfd,0xf1b2c3df2e1b0e31,0xf1b1beb3df1be23d,0xf8c4c3df8c1b1b40,0xf16c3df8c18cad2d,0xbd11fb3df18c562d,0x1332e1b8c1b8c1b1,0xb7b3df6e8b9e53e3,0xf1e173345e504fe8,0x3df663e100f6e6ac,0xd4d3316f0df6110d,0xc1dd3df4d213df4,0xdf1e11d3df5d3df1,0x13df610e37e1b6f0,0x6611cd3df4e14d63,0xfa61d3df6116d3df,0x10f110f65f0ad83d,0xdfacaf162d3df10f,0x64d3df8d3df593,0x83df66100cd0df11,0x65f0e60e16f83dfe,0xe63d3df10f10f66,0x6022124b010017f1,0x4e1b2b2e6df2df0c,0xc110c0e61660060c,0xb3df0220e0661af0,0xf2b55f413df8b8b3,0xd3df293df0c193d,0x10f10f493df6b6b,0x5d3df0c0c0b0b55f,0x2f6d3df0c0cbb2df,0x40c0ca7f8d3df115,0x43e0b112e48e66c7,0x3df0c83df065faa4,0x62e0762df3e009,0xdf113e0c2fcd3df,0xe63e12b13307e60e,0x611ed3df660e1000,0xe77e45e0c00c7f1,0x25e3df103310e400,0xdf02206c1f92df0e,0x1300e1113df335b3,0xe3df8cf3e3df0b0b,0xdccd2df6e3df61f0,0xfdccbf8e3df7e3df,0x2e3dfdcdc43f1e3d,0x90220170df5e174f,0xe7b9110e3b3e182e,0x3e04400393df4402,0xcd0df3e147e74e4,0xe0916e02e10e010,0xe00e4003e73e40e3,0x7b7b5e05e702e7b3,0x445e04e0b4e43e0,0xb7b3e06e0b2e7b3e,0x442e05e74e43e07,0xb1e45e04e0b4e43e,0x44110e45e70e32e7,0xe0b5e7000e7b00,0xe41e03e44e72e41e,0xae0b2e7b3e045e72,0x2e90e04e17b7b00,0x41e090e11e05e10e,0xe05361df5007e0b4,0xe0541df541df1ea2,0x5e0b2e03047e0554,0x160df160df40e0,0x12b10e26e6cbcb11,0x116110c66100104e,0x12e22e92e20ecb13,0x33df0ce3df05e62e,0xc0df9e21e1533df4,0xe76e44e0b7f017e8,0xdf1434df13441e04,0xdf414df39b3dfa03,0xf3df13c19f3dfe63,0x4e1b31e1fe3df313,0x1e03df310e31e133,0x665e1f63df1e24df,0x3fe3df313114f3df,0x22f11f03df131e1,0x5f3df1e1b6e10011,0xf116b31eb2df11,0x16b31130f3df13c1,0x31f3df13c1373df1,0x61e1783df115e311,0x4b1e6313117f3df6,0x2e6bf2df3c602212,0xe1b3c2e1b173df00,0xaa2df3c113c0e612,0xf02206b6b2af1b66,0x3df013df8b8bab3d,0x3c673df273df000d,0x41df1cc73df773df,0x73df6b6b7f3df3cc,0xccb2df3f3df3c3cc,0x3df1124f4f3df3c3,0x6e631e13c3c49f5f,0x33df14e300f00f00,0x100311af3df66116,0x4e1a63df006e631,0xe6311003113c6611,0xdf6611003e12b006,0xe31ecb0031311bf3,0xc3e1bc13df006e67,0xdfbd3df7e3962df1,0xf02208e3ee3df163,0xdf2e3cb3df3bb3d,0xf1e301ee3df1003b,0xdfef3dfdd2dfdf3d,0xdf8e12e3cf3dfa62,0x1e3b100100212841,0xe131841df113b11,0x3ff3df121813df00,0x4df1218116b311,0xd1b1b1998e13113,0x2e90226e13133e1,0x18182e91e8000e80,0x2e99f2df8814e32e,0x81e19733df9204df,0xcf21882e98f2df1e,0xe384cf8104df5e37,0x2e1833df006e606f,0x68f0164df02e92e2,0x2e90e06e1be3de20,0xcb003112e01e10e0,0xb0ecb2e2b001e61e,0xbb62df2bed2df1e2,0x662e1b2b005e61e4,0xdf1b1b9e160e1b2b,0xb03df33102211e34,0x2df176f0e100f001,0x1b3e1001d1d1e140,0xf33102211f34df1b,0xbe5f2e12b001903d,0x71df6601013e6cbc,0x6604df3e6a11df3,0xaa4e560df0013316,0x20e0933df02001,0x10e030604df6e06c,0x804df0704df0e030,0x110e3c9e16af036f,0xdf0016f2df331022,0xaa02f146f11e07f2,0xdf00fe2df2e01e60,0x663e0100664e0044,0x904df05e60ecb200,0xe22e1b33dfa33df0,0x4b2e212f5e24b4b0,0xcb1008f017e12f9e,0x33df0c04df05e60e,0xe91e4b02e1d33dfc,0xb1e1078f0144df02,0x4df1600a04df9e4,0x308af016b8f53f6b,0x2e1be33df006e60e,0x244df001e31e4b0,0x2ee32e05e30172df,0x22e1f33df006e633,0xe2272df5e24b4b0e,0x3df006e6ee39e4b2,0xdf02e91e4b02e104,0x2e05e30372df0344,0xe6263df63ecbee3,0x4cfbf4c0ecb0e4c0,0xe162e1b2002e61e,0xd03112102e1b0e0,0x62e1dc2df005e611,0xe691c0df3e9667e9,0xdf1600133130033,0xdf0e03d3dfaa0e4b,0xdf1e0ac0df1e0343,0x4e01e190df0e0872,0x3fa14df0ea4f088f,0xf424df00224df00e,0xdf01bfe2f00324d,0xf0e88f0cccc00e5f,0x3df088f2d3df203d,0xf41f524df1f3df34,0x3cf0944df00d73d,0xac0df154df07c3df,0xdf0190df0e0ac0df,0xcc006d0ff3df0772,0x8f88fcc0cc2e0cc0,0xf914dfb14dfa4f08,0xfcc2df14ff3f624d,0xf6e60e30d7f0124d,0x73df1e3689f6134d,0x2df1a44df1d0df1e,0x254df1d0df2e961e,0xf65e31d0df972df1,0xe3034dfce3daf6da,0xd3df1e30a0fa0f04,0x4df001e3643df004,0xdf001e302e2df0b4,0x2e05e30a72df0354,0x663df1e3234dfbe3,0x85f85f185f492df0,0xe310732df3124df,0x1e31e0292df0e011,0xdf35c2df1e3234df,0xb11663df2e1006c2,0x85f85f592df111e1,0xf224df101df100e1,0xf1e1832df10e101d,0xf0c13df0010e312b,0x982df0022e0843d,0xdf6c110f100fe36e,0x92df4e3b943df634,0xb35f3b3b10170df3,0xdf12b10100fe31e3,0xe2dfc44df9cf1734,0xfa82df12554df013,0x654df554df5c10ac,0x205ce72dfd72df1,0xf6e605fe35c65c62,0xdf5c1e169cf6734d,0xc2e95c4e2df5cd44,0xe35cb82df1654df5,0xb7e100fe35c65c65,0x754df06c112100e1,0x43df001de32021e1,0x264df2e02b001c,0xe00e0df0021e09af,0x3300534df109e36,0xf3e06c001eaf05e3,0x1e0330e020e0182d,0x1e8f05e3030e07e3,0x68f0024e0963df00,0x5e10e3b7e1ee35e0,0x88011ece0df33e1b,0x1ecf007f0aa1e0,0x6c0022e029f1e02,0x1e4b2e007f07f0,0x614df0114df07f,0x194f0e063fb24df3,0xdf3e10e3b7e1030,0xe2f0df312023e117,0xf1b1b7e11e088011,0x22df312025e1c54d,0xf0aa2e030164f13e,0x564df1e03001053d,0xc24df300714df9e0,0xe1aa0302e1f6f,0x20e0282df3e02b,0x814df0214df4e09b,0x302e1d6fd24df300,0xfebeb1e1b0ebeb10,0x2e1b43df001d03d,0x10105e2df0e44df,0xdf110f72df022f0e,0xdfebeb01c6f1d54,0x14df0e1b2e04f,0xfa22dfebc14df1eb,0x1aa07af01eb922d,0x382df4e0b43df0e,0x4e01e22f0e0422df,0xb22dfd14df0314df,0xeb00324df0024df,0xb013045f1e17c2df,0xc2df424df22f22f6,0xb1b7e1045f031e18,0x1b3e131121e122f1,0x1eb69feb134bf35e,0xdf0e10e07af01030,0x1e54df1b1b3e1763,0xdf312021e131121e,0x2f11030179f13822,0x3e02b000e1aa1e12,0xf4e030020e0482df,0xf14df0e14df0414d,0xe0e6fe24df30300,0xb6b1030022f10e01,0xa030130e13524df6,0xe048f3e06c000e1a,0xe1f0df3e06b1e020,0x1f0df0300a24df00,0xa8800220e010e00e,0xbf3e0873df000e1a,0xdf4e0c1f0020e0b,0x6e60e38802e15e9d,0xf44df02e1c43df00,0x264df02e906e2df0,0xdfbe32e05e3009f0,0xce2df0e4b01e3534,0x44df02e6cbcb24b,0x4b01e1b8bf653df0,0xeb0df1e4b00f2df2,0x5e25f2df1e4b00e2,0xb7eeb0df2e2ca2df,0xfc2df0e4b00f1f01,0x53df002e6cbcb24b,0xdf1e4b024b01e18,0x4b4b3f2df1e4b0db,0xdb0df2e2da2df6e2,0xe1b3b1b110ac017e,0x212024b13b3b1b16,0xb2df1b2e3b113b1b,0x1b3b3bea2df3b1b3,0xb0e0acac1e511df6,0xe02b0e06aa4c00e1,0x4b1e0044df04c4c1,0x2b2df01e4c021e0,0xdf0844df0cb0020e,0x6e0df00944df06e0,0xe44df1b01b1b002e,0x71df1b11039fac00,0x110d1bacac14e1b0,0x1b2df0d212024b10,0x660ac01b3eac3e0d]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w348,w445,w518,w552,w611,w678,w689],[w348,w445,w552,w601,w611,w661,w678],[w348,w445,w552,w601,w611,w664,w678],[w348,w445,w552,w611,w623,w678],[w348,w445,w552,w611,w664,w678,w683],[w348,w445,w552,w611,w664,w678,w689],[w348,w458,w552,w611,w678],[w353,w363,w445,w552,w611,w656,w678],[w356,w363,w365,w445,w552,w611,w675],[w356,w363,w445,w538,w611,w675,w678],[w358,w363,w420,w445,w552,w611,w675,w678],[w362,w363,w445,w552,w601,w611,w675],[w362,w445,w552,w611,w664,w675,w678],[w363,w372,w374,w445,w552,w611,w678],[w363,w374,w445,w552,w601,w611,w678],[w363,w374,w445,w552,w611,w678,w685],[w363,w374,w445,w552,w611,w678,w689],[w363,w380,w445,w552,w611,w675,w678],[w363,w399,w403,w445,w552,w611,w678],[w363,w401,w445,w552,w675,w678,w689],[w363,w403,w445,w552,w611,w678,w689],[w363,w406,w445,w552,w611,w675,w678],[w363,w420,w445,w550,w611,w675,w678],[w363,w420,w552,w670,w675,w678,w689],[w363,w421,w445,w552,w611,w675,w678],[w363,w427,w552,w611,w675,w678,w679],[w363,w427,w552,w611,w675,w678,w689],[w363,w437,w552,w611,w664,w675,w678],[w363,w445,w452,w552,w611,w675,w678],[w363,w445,w479,w552,w611,w675,w678],[w363,w445,w480,w552,w675,w678,w689],[w363,w445,w497,w552,w611,w675,w678],[w363,w445,w505,w552,w611,w675,w678],[w363,w445,w509,w552,w611,w675,w678],[w363,w445,w510,w552,w601,w611,w678],[w363,w445,w510,w552,w611,w678,w689],[w363,w445,w515,w552,w611,w675,w678],[w363,w445,w517,w552,w611,w675,w678],[w363,w445,w518,w550,w611,w675,w678],[w363,w445,w535,w540,w611,w675],[w363,w445,w535,w540,w611,w675,w678],[w363,w445,w538,w611,w662,w675,w678],[w363,w445,w538,w611,w675,w678],[w363,w445,w540,w601,w611,w675,w678],[w363,w445,w540,w611,w675,w678,w689],[w363,w445,w550,w601,w611,w675],[w363,w445,w550,w611,w664,w675,w678],[w363,w445,w550,w611,w670,w675,w678],[w363,w445,w552,w601,w609,w611,w675],[w363,w445,w552,w601,w611,w614,w675],[w363,w445,w552,w601,w611,w623,w675,w678],[w363,w445,w552,w601,w611,w646,w678],[w363,w445,w552,w601,w611,w647,w678],[w363,w445,w552,w601,w611,w662,w675],[w363,w445,w552,w611,w619,w623,w675,w678],[w363,w445,w552,w611,w620,w675,w678],[w363,w445,w552,w611,w624,w675,w678],[w363,w445,w552,w611,w627,w675,w689],[w363,w445,w552,w611,w635,w675,w689],[w363,w445,w552,w611,w645,w647,w678],[w363,w445,w552,w611,w647,w678,w689],[w363,w445,w552,w611,w647,w678,w690],[w363,w445,w552,w611,w657,w662,w675],[w363,w445,w552,w611,w657,w675,w689],[w363,w445,w552,w611,w658,w675,w678],[w363,w445,w552,w611,w663,w675,w678],[w363,w445,w552,w611,w665,w675,w678],[w363,w445,w552,w611,w668,w675,w689],[w363,w445,w552,w611,w671,w675,w678],[w363,w445,w552,w611,w672,w675,w678],[w363,w445,w552,w623,w675,w678,w689],[w363,w445,w552,w630,w675,w678,w689],[w363,w458,w552,w601,w611,w675,w678],[w363,w458,w552,w611,w635,w675,w678],[w363,w458,w552,w611,w675,w678,w679],[w363,w458,w552,w611,w675,w678,w689],[w363,w460,w552,w601,w611,w675,w678],[w363,w488,w552,w601,w611,w675,w678],[w363,w488,w552,w611,w675,w678,w689]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 787) (nx := stop_x_6) (decHints stop_P 1344 [0xe0583df006aa3d0,0x21e04b03d3d0e03d,0x1eacb44df1eac3e0,0x8e1acac000eac08b,0x1811e311df8b3e1b,0xf2e1013b00170df1,0xf632dfe54df0d3d,0x3df0b0bd53df85ff,0xdf3b3b202071f5f,0xdf7d0df3b3b3e7d,0xdcf3bb92df6b6b7d,0xe23b3b06b6b01100,0xdf07d3df1e670df1,0xdff53dfe53df0364,0xf573df0b11df0be3,0x3fa54df6f3df201d,0x670df02fe2183df8,0x464df0454df0e2de,0x2df0854df097ff4f,0xe6b7f3df0b0b021,0xd0d7c7c3e0d6b1c,0xd06b0754df113e7c,0xb0b08d3df6b6b3e0,0x5e0683df00bf3df0,0xc354df1e7c007c7c,0xb5e00e6b0e08b1e7,0x3df1e040df1e26b6,0x63dff70df864df9d,0xdfb3fa64df8f3df0,0x4df7e040df9e2483,0x4c2df25fb64df66,0x64df045e0440e060,0xe0fcfc61df30300d,0xf44e03e303300550,0xa0fa0f0db2e48c3d,0xf4400973dfaa6e40,0x2204e40522df004d,0x4e400104df4020,0xe41ea1e01e4000e4,0x5e61e74e3c335e00,0x92df44e3b1e46e0b,0xb33ce4027e71e48,0x3e0b3e1d202ae70b,0x4df1e41e01e0b5e0,0x6e49e05e48b1e417,0xe7a8e65e0c006e1d,0xf0e44e51e00e6002,0x9c55ea5e01e4374d,0x1df00474df0001df,0x48e05000e9c00e00,0xb3e4ae01e44e9c6e,0x1e400774df004e0,0x4df1e42e0b00444e,0x55ae8d440e00e477,0xe70e0b5ae0b44334,0x5006fb67fb73efb7,0x741dffb5be06e750,0xefb0fd0600974df0,0x244dfa5e051ea000,0xb00184df00edb3ea,0x3300284df60e02ed,0x44dfa5e033005500,0x44330e72e022ea4,0x43e02ae0a9f5e71e,0x8e00e404405e0b3e,0xe00e4044484df4e4,0x458e02e477335e4c,0xe00e0b55e0b2e030,0x64e79e3b45e76e47,0xe70e0871e911df,0xf00e5e0df9b0067e,0xdf00e5e0df00584d,0xc0df5c0df000e5c0,0xf0e2c644df2c4e85,0xa40dfa40df821e13,0x3ea40df0e2c674df,0x40dfa40df006e2c4,0x4e05e40406e47e0a,0xf0d0dfb44df0d0df,0xa0f0e0a0f0e00d0d,0xf0d0df3e030413f0,0x1e13f2e0d0df584d,0x4fe05f0013f801df,0x4a84df2e48b60f41,0x630df630df4ac2df,0x5f5cf4b84df44e8b,0x4bc2dfaa4e400fe0,0x1dfd01df3e460f5e,0x4002e431e4be04d0,0xf0e4d84df40ea01e,0x4df2e0db041e04aa,0xb04059fa0a24df92,0xb1ea1e0440a0f00d,0xdf49c2dfaa3e4dbd,0xdf40404404f44984,0x3b0edb44aaf44c84,0xf4e4811dfaa6e49e,0x40032f1e47e0811d,0xe31e00e4004e48b4,0x34df32e0792df041,0x31e01e011df05e32,0x5ea354dfa4e00afe,0x2edb0032f00edb,0xea494dfa00e6b0ea,0xe03300594df40030,0xf4aa2e0774df0049,0x3f5b0df300405b0d,0xf42ea0e03f0ea000,0xe09e34e03300694d,0x19e3b88454dfee33,0x1817e1df16fb2df6,0x11df679e3b2e105e,0xe02e705e76b6b1e7,0x92df3e4c84df3e43,0xe03080854df00e4a,0x40e02e7954df74,0xe06e71e078e1df77,0xa684df3eab54dfa4,0xe09e1df194df3004,0x220042eaf01dfaa0,0xe06e4294df1e44e0,0x92df5e4394df1e42,0xf706b04e67e3c04a,0xdf1edb7e05e7112d,0xe6b08b1edb494,0xedb2024e76b6b1ea,0x4df3e4be04e72ea3,0x400e404e48b1e4d8,0x8b1e4594df1e48e0,0xdf3e70e4000e41e0,0xe06edb2022e7f54,0x164dfa4e03e723e7,0xb00e84df00edb3ea,0xe08800222ea002ed,0x6e431e4f84df447,0xf1e43e04400220ea,0x408e48e06e4694d,0xe4094df1e4be01e4,0x220ea01e4002e431,0x1e0aa464dfa04400,0xe0794df00e111df,0xd5e02c2c00221e04,0xf21df501e5aa0e03,0x40e0894df0f21df,0x7664df3e7050221e,0xe611df7b7002022e,0xdf8e703e7f2ff2f1,0x8f7b7002022e7764,0x7008807ae1df77b1,0x2006e7964df715e,0x5e7883b3b04ef2f2,0xef2f5e0aab64dfa0,0x40df1ef2fe94df1,0x2ff2f1ea000ef2f0,0xe3b22e7c64df3e7f,0xe1df57b0c2df7b51,0x3b2e70a4df3e785b,0xf3e4be08e0b8e49e,0xbe0b8b1e42a4d]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ (stop_d_7_2 ++ stop_d_7_3)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 (LevelN_append stop_l_7_2 stop_l_7_3)))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 529 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w49,w363,w445,w552,w611,w675,w678],[w4,w330,w363,w445,w552,w611,w675,w678],[w5,w348,w363,w445,w552,w611,w678],[w6,w49,w363,w445,w552,w611,w675,w678],[w6,w61,w363,w445,w552,w611,w675,w678],[w6,w330,w363,w445,w552,w611,w675,w678],[w6,w348,w363,w445,w552,w611,w678],[w6,w363,w420,w445,w552,w611,w675,w678],[w6,w363,w445,w552,w601,w611,w675],[w9,w49,w363,w445,w552,w611,w675,w678],[w9,w330,w363,w445,w552,w611,w675,w678],[w9,w348,w363,w445,w552,w611,w678],[w14,w49,w363,w445,w552,w611,w675,w678],[w14,w61,w363,w445,w552,w611,w675,w678],[w14,w74,w363,w445,w552,w611,w675],[w14,w114,w363,w445,w552,w611,w675,w678],[w14,w131,w363,w445,w552,w611,w675,w678],[w14,w150,w363,w445,w552,w611,w675,w678],[w14,w182,w363,w445,w552,w611,w675,w678],[w14,w268,w363,w445,w552,w611,w675,w678],[w14,w330,w363,w445,w552,w611,w675,w678],[w14,w348,w363,w445,w552,w611,w678],[w14,w356,w363,w445,w552,w611,w675],[w14,w363,w420,w445,w552,w611,w675,w678],[w14,w363,w445,w518,w552,w611,w675,w678],[w14,w363,w445,w552,w611,w664,w675,w678],[w14,w363,w445,w552,w611,w670,w675,w678],[w19,w363,w445,w552,w611,w675],[w32,w49,w363,w445,w552,w611,w675,w678],[w42,w348,w363,w445,w552,w611,w678],[w46,w49,w363,w445,w552,w611,w675,w678],[w46,w363,w445,w552,w611,w675,w678],[w49,w61,w363,w445,w552,w611,w675,w678],[w49,w74,w363,w445,w552,w611,w675,w678],[w49,w182,w445,w552,w611,w675,w678],[w49,w330,w363,w445,w552,w611,w675,w678],[w49,w330,w445,w552,w611,w675,w678],[w49,w348,w363,w445,w552,w611,w678],[w49,w348,w445,w552,w611,w678],[w49,w356,w363,w445,w552,w611,w675,w678],[w49,w363,w420,w445,w552,w611,w675,w678],[w49,w363,w427,w445,w552,w611,w675,w678],[w49,w363,w427,w552,w611,w675,w678],[w49,w363,w435,w445,w552,w611,w675,w678],[w49,w363,w445,w552,w601,w611,w675,w678],[w49,w363,w445,w552,w611,w635,w675,w678],[w49,w363,w445,w552,w611,w675,w678,w679],[w49,w363,w445,w552,w611,w675,w678,w689],[w49,w363,w458,w552,w611,w675,w678],[w53,w363,w445,w552,w601,w611,w675,w678],[w53,w363,w445,w552,w611,w675,w678],[w61,w114,w363,w552,w611,w675,w678],[w61,w131,w363,w552,w611,w675,w678],[w61,w135,w363,w552,w611,w675,w678],[w61,w330,w363,w445,w552,w611,w675,w678],[w61,w348,w363,w445,w552,w611,w678],[w61,w363,w445,w552,w611,w675,w678,w689],[w66,w363,w445,w552,w611,w675,w678],[w74,w114,w363,w445,w552,w611,w675,w678],[w74,w131,w363,w445,w552,w611,w675,w678],[w74,w182,w363,w445,w552,w611,w675,w678],[w74,w330,w363,w445,w552,w611,w675,w678],[w74,w332,w363,w445,w552,w611,w675,w678],[w74,w348,w363,w445,w552,w611,w678],[w74,w363,w381,w445,w552,w611,w675,w678],[w74,w363,w445,w518,w552,w611,w675,w678],[w74,w363,w445,w552,w601,w611,w675],[w74,w363,w445,w552,w611,w664,w675,w678],[w74,w363,w445,w552,w611,w670,w675,w678],[w76,w363,w445,w552,w611,w675,w678],[w77,w363,w445,w552,w611,w675,w678],[w114,w348,w445,w552,w611,w678],[w114,w363,w445,w552,w601,w611,w675,w678],[w114,w363,w445,w552,w611,w675,w678,w689],[w115,w363,w445,w552,w611,w675,w678],[w120,w363,w445,w552,w611,w675,w678],[w131,w363,w445,w552,w601,w611,w675,w678],[w131,w363,w445,w552,w611,w675,w678,w689],[w132,w363,w445,w552,w611,w675,w678],[w138,w363,w445,w552,w611,w675,w678],[w150,w363,w445,w552,w611,w675,w678,w689],[w153,w348,w363,w445,w552,w611,w678],[w157,w330,w363,w445,w552,w611,w675,w678],[w182,w363,w445,w552,w601,w611,w675,w678],[w182,w363,w445,w552,w611,w675,w678,w689],[w184,w356,w363,w445,w552,w611,w675,w678],[w184,w363,w445,w552,w611,w675,w678],[w189,w348,w363,w445,w552,w611,w678],[w204,w348,w363,w445,w552,w611,w678],[w219,w330,w363,w445,w552,w611,w675,w678],[w219,w363,w445,w552,w611,w675,w678],[w261,w330,w363,w445,w552,w611,w675,w678],[w265,w348,w363,w445,w552,w611,w678],[w268,w363,w445,w552,w611,w675,w678,w689],[w278,w363,w552,w611,w675,w678],[w308,w363,w445,w611,w675,w678],[w323,w348,w363,w445,w552,w611,w678],[w328,w330,w363,w445,w552,w611,w675,w678],[w328,w363,w445,w552,w611,w675,w678],[w330,w348,w363,w445,w552,w611,w678],[w330,w356,w363,w445,w552,w611,w675,w678],[w330,w363,w420,w445,w552,w611,w675,w678],[w330,w363,w435,w445,w552,w611,w675,w678],[w330,w363,w445,w552,w601,w611,w675,w678],[w330,w363,w445,w552,w611,w675,w678,w682],[w330,w363,w445,w552,w611,w675,w678,w689],[w330,w445,w552,w611,w664,w675,w678],[w332,w363,w445,w552,w611,w675,w678],[w334,w363,w445,w552,w611,w675,w678],[w339,w363,w445,w552,w611,w675,w678],[w343,w348,w363,w445,w552,w611,w678],[w348,w356,w363,w445,w552,w611,w678],[w348,w363,w420,w445,w552,w611,w678],[w348,w363,w435,w445,w552,w611,w678],[w348,w363,w445,w552,w601,w611,w678],[w348,w363,w445,w552,w611,w655,w678],[w348,w363,w445,w552,w611,w678,w683],[w348,w363,w445,w552,w611,w678,w689],[w348,w445,w518,w552,w611,w678],[w348,w445,w552,w611,w664,w678],[w353,w363,w445,w552,w611,w678],[w356,w363,w445,w552,w601,w611,w675],[w356,w363,w445,w552,w611,w662,w675,w678],[w358,w363,w445,w552,w611,w675,w678],[w361,w363,w445,w552,w611,w675,w678],[w362,w363,w445,w552,w611,w675,w678],[w363,w374,w445,w552,w611,w678],[w363,w379,w445,w552,w611,w675,w678],[w363,w401,w445,w552,w611,w675,w678],[w363,w403,w445,w552,w611,w678],[w363,w405,w445,w552,w611,w675,w678],[w363,w420,w445,w552,w611,w675,w678,w689],[w363,w420,w518,w552,w611,w675,w678],[w363,w420,w552,w611,w670,w675,w678],[w363,w422,w445,w552,w611,w675,w678],[w363,w427,w552,w611,w675,w678],[w363,w435,w518,w552,w611,w675,w678],[w363,w435,w552,w611,w670,w675,w678],[w363,w437,w552,w611,w675,w678],[w363,w440,w552,w611,w675,w678],[w363,w445,w464,w552,w611,w675,w678],[w363,w445,w480,w552,w611,w675,w678],[w363,w445,w496,w552,w611,w675,w678],[w363,w445,w504,w552,w611,w675,w678],[w363,w445,w510,w552,w611,w678],[w363,w445,w514,w552,w611,w675,w678],[w363,w445,w518,w552,w601,w611,w675,w678],[w363,w445,w518,w552,w611,w675,w678,w689],[w363,w445,w540,w611,w675,w678],[w363,w445,w550,w611,w675,w678]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 529) (nx := stop_x_7) (decHints stop_P 6584 [0x220e0f22df00500,0xf7b00efd00532df0,0xf06e7009f07b732d,0xb001e7b021f0e031,0x9da000e733f704eb,0x2df74544007b7baa,0xe4cf2df040e2778f,0xe4fb885e74ef2df3,0x110e4750f4033e74,0x342f42f3142f3144,0xe3a23df4b1e3221e,0xdf1e3033df2e3fc2,0x733df1e3c43dfa33,0xf671f6e63e3833df,0x3f75f1361f1e3640,0xf1b3f75f2e96ad18,0xf6de0df65e375f62,0xebb1e341fce3de0d,0xe21e7501ebb95f71,0x9f03e7b432df070,0xe27e7f8f832df70,0x776ebb22e7b14f27,0xb4e770f7220e7f3f,0x752dffbfb0e5bb77,0xfb0e51e23e53fbfb,0xa628f00fb161df66,0x2d01df330e53e26a,0x5e3f553355773352,0x52520e52520050e2,0x7a5f77377fb5fb0e,0x2df070e21e757737,0xf0b0b02cf03e7bbf,0xb2e7b2e24e0bef2d,0xb6e7226d50335e0,0x23242f0e3bc0e30e,0x33df8e3923df237e,0x91e23e3633df0e3b,0x243f1e39bd904f2e,0x8e3be21e32270fbe,0x3df0b0b2e51e3b0f,0xe51e21e530b0ba6,0x20044e27e0b44664,0x227e0bd01df330e5,0x3dfae31e50e0b0e5,0x1e3b6e3383df3328,0x30b73b72772771e3,0xe30b53b2e55e3b0f,0x500842df005000bf,0xb1e01eec4e0d7f00,0xec330500222e02eb,0xeac0fa2e04ebb0e0,0x603df00500ecec22,0xb7b4e06f2df00500,0xe160df2e07e0b447,0xdf160df26e07e0b1,0xdf0e3513df330160,0xd13df232e21e3313,0xe3c33df5e32e4b2,0xd8f006e63e3533df,0x1e3be2c0fae22e1b,0xba42df7afbbbe322,0x2df0bb0e2bb0700b,0xf5442ebb772eec33,0xec76f506f8fcf816,0x2ebbdd401ebb881e,0xbbbb80fbbe0f4884,0xebb01eec88bb90f,0x2df00fb852dffbfb,0x66fb0e522fbfb015,0x85006aa0e1bf51df,0xdf335854330e4cd8,0xdfa3f8826f2e5621,0xdf545544fbfb5621,0x3fb5500efb0e5621,0xfe3372df262df3,0x2e0a6f0e0dd01e35,0x73f31e01e31e0be3,0xe30b6f0082f005e3,0x4382df0dc0df0e8c,0xdf5b0dc0df9e830,0x32e8000e2c772e8b,0x36f48879f63f8443,0x96f2c1e855332e2c,0xe8b0df26f0e82c2c,0xe55b442442c2c501,0x83e0b4e45b046e83,0xe5f40333e0b3e43e,0xb0bb6f2e0b3e48e8,0xbfb792dffbfb0e50,0x61df669c0e59e83f,0x44332e82e9c0e1b0,0xe9c52f455e6f64f5,0x84f552e9cc2f9c52,0x9c51e9c85853e855,0x30df442449c5500e,0xe8e92df845e8344f,0x83e0b4e4f92df042,0xe34e48ed0e8a9f1e,0xf44330e0bd5f0b40,0x4405e1d3e8484430,0xe56e80e53e80e50b,0x6aa0e7af0df66fb0,0x45841eaf0df1e800,0xb556e81e51e701df,0x44244344fb5500ef,0x8f2df740e2445442,0xb4e4af2df040e240,0x3e0b4e45884bb3e0,0xb34f0e48d0f4033,0x3df0e30b4e4880b4,0x3221e3213df0e361,0x3221e3c13dff0f1e,0x3b5f7e3823df4b1e,0x54f1e344f88a1f3e,0x1e320f3b2fd3fc5f,0x34f1e3896f892f88,0x391f3880fe0f23f8,0xf01fe38a3f881f5e,0xee3233a53df0e373,0x469f442e32e54e35,0xf841e31e82e344dd,0xe345845e391f3890,0x42440e5c53df004d,0xb4e40e50e241e524,0x1f88574f8b1f83e0,0x33e0b3e41efb40b8,0xb6e424f45a2f443,0xe13f45b013f6e8,0xdf673df813f0e82,0x2c4e8001e2c52ea4,0xfa40df1e82c2c92f,0xa40df0e2c74fa40d,0x2c46f2c8856f843e,0xdf3388b8f48830e,0x6b6e82c2c502ea4,0xdf86b3b2edbd63df,0x3f6b2e8483e6b293,0x53f80edb5e86b6b2,0x6b01e6b8bb2edb88,0xbd6f482e6bf6f6b8,0xb03f5b003f6e84e6,0x1e2c2e5cc0dfaba,0x43e2c24f45449e80,0x52c2c555ecc0df4,0x2c1e03f1e2c82f50,0x9e30cfe206fe32c,0xe7b018f00e2f0020,0xe7b05000e28e7201,0x7baa99fa007e7001,0xbccf1df0bcd2f17b,0xdf02022a7f04b0bc,0xdf37f0723df4bdf1,0xfe4f0d23df61e1c0,0x43df13031c4f011,0xfe4f0d2f6e66c6c1,0xc7f02e1d4f67fe9,0x105d0b7f02e9047f,0xdf0e1b1e01e601e,0xf0030e0d3f017e4b,0xe7b05bf00220e01b,0xe08af06e7068f01,0xe708f2e7001e7b05,0x7b7baa6afa2e050,0x5502021e50a5f50e,0x990df40eec5505b,0xe0df50ebb55032f5,0x702f70e02e7b4e50,0xdf01fe50e0e0df7,0x22e5dd1e51eabe99,0x1df660500222e09e,0x2e25fbfb1ea0e0e0,0x1df7b7b0e0e2f00,0xa4e07bbbb1ea0e0e,0x1df2022e020ea94f,0x300200500e01dfe0,0x33050e0ebf2e0200,0x20e0550333e70e04,0x1df7b7b2e01bf002,0xaaf1fa005e70e052,0xf070e0521df521df,0x25f2e22d2df2712d,0xb0b1ea00e248b8b0,0x6c4e29b0df8e2440,0x40e6c2e402fe287f,0x2e29e0b2ecf0df,0x6e7201e7b09f2df,0x7b0e06e7202e7b0e,0x70df0e715f73e22e,0x1e27b2e7d70dfd,0x20e7b0b12df000bf,0xdf222e40e06e70e,0x2022e02022e43ed7,0xe0b6e9b0df3e4020,0x7e215f0bc12e5d09,0x20df0623df2122df,0xf1303102f00e24ef,0x2d70dfd70df1f33d,0xf212df039f02e91e,0x4ef20df5e22e13a,0x70f0e245f4e2015f,0xe0f017ef20dfbe2,0xe22df299f17f2e5d,0x2df422df22853df2,0xf6af0e21ef20df52,0x22caf822df9da22d,0x2df17f1ef20df97f,0xfbaff7f5dd22df92,0xdf4af62fb22df2b,0x259f294f2c6f1ef2,0xbfc1f7ef20df2c0f,0x330377550f1f80f4,0x2e7b5270e21e7577,0xb0e20e7577334e72,0x12dfaaf7068f03e7,0xe745f7221e723e71,0x5003e21e090f77b4,0x40b0b1ea0e04660,0x1df7b7b2eac6fa8e,0x1e07bbbb1ea0e092,0x21e0921df921df,0xb1ea0e0fd6603e25,0x2ea422dfaae05fbf,0x7bbbb1ea2e00efd,0xdfd20202022e0202,0xe209f2dfb12df0f,0x7504e78f00e25efd,0x7b1e05721f7b63df,0xdf725f1e2b12df2e,0x2e78f522df78f122,0xdf1ea2e00efd01e7,0x6f071eabefd7a132,0xe63df0051e01e700,0x5001e25500e1f00,0xa59fa00de70e0433,0xcf0e0f31df7b7b2e,0x20e02e70f4f0e0c,0x93df3b1e7f31df70,0xf771e3d0df5573ba,0x730e753e73b7293d,0xb72022e7c1f7145e,0x3e7bbbb1e3d0df7,0x45573bb93df3b6e7,0x3e70ebb3b3b4ecec,0xdf3e740e733f0e75,0xbd9f7b72022e7822,0xe70e0bb07e40df77,0xb63dffb78c93df89,0x737708f3e7881eec,0x7a22df710b0e750e,0xe7bb0704eec2026e,0x63df0e0d93df2e06,0xdf405ebb0e04330c,0x200300200500c83,0xf22df00aa4bfa2e,0xc632df1eec3e021e,0x3ebb000ebb0fd1ee,0xdf05b218f220bf0,0x4ef70df00e24ee3,0xdf731f7c93df78af,0xdf4e20bf5e27b93,0xe22ef70dfe22dff7,0xf071eabee30df02f,0xf1e5e93df55e7016,0x3e7473b40e3b1e95,0x714450e71e537755,0xf1e50e751e7242df,0x7542df3e7bb52e95,0xb23b742df3b2e52e,0xe95f5b5442df53b3,0x642df273b3bbbbb5,0xb0e51ebb555eacf3,0xf3b73b7bf2e7b0e3,0xcf342dfacffaf76b,0x50e95f550e7552ea,0x95f1e51eacf3b53b,0xb02e7bbbb2eacfbe,0x22e5b03e2782df25,0xf2e20a0df2e28e5b,0xf9b7e253e9b2e29b,0xbe0a0df1e22e9bab,0xb01e9b026f051e9b,0x22e5b03e2e82df25,0xb520e90df8e25e5b,0xbee90df00fe258e9,0xe523e51e22e59e0b,0x52df2e2c90df3e2c,0xdf00fe250e9b2e22,0x4e25e51e9bbec90,0x770b0b0e047b7b0e,0xe0df2e251e040b0b,0x7e0fb050a06001eb,0xe0dfbe0df2022e02,0xf0e4bf13df4b4b0b,0xdf24b2e21e4b703d,0x90df63032e4b2803,0xdf1b3034b4b00e24,0xe6220e4b0ecb2d33,0x2dfe42df0052df02,0xf6e2abf3e22e1bf4,0xe4b02e490df3e294,0xb7e490df21e4b222,0xea0e04335e0a3f01,0x5500b83df400e32,0xa1e0448e02055002,0xf0721dffb5204e5a,0xfb0721df0600352d,0x23bfee2051ea000e,0xdf508e9b4e350df0,0xfe25d52df303e52,0xf2e22e9b952df9b0,0xf9e9b03bf02e350d,0x1eabe350df1e9b38,0x1e9ba56fac52df,0x7e8d5500882df002,0x5e70e07e0df7b7b0,0x8e71e01e7e0df0,0x7e0df50077362df7,0xe46e0292df0050e0,0x4e0b4e42e03e0b3,0x6e00cf00b6f5e45e,0x72df1e03e0b3e4,0xb62df700e35e450e,0x2e401e41e02e47,0xe05e73e46e0363df,0x2003e42e05e74e40,0xe00ea5f3e50e0500,0xf0e00e7403df2e70,0xe0b0e500be0b1ea5,0x127f1123df1c4f02,0xdf0202102f11f2df,0xdf4b020204b0303,0xe3b5fdbf13305e96,0xf01960df331e1b00,0x1562df462df0762d,0x1010362df0cbf02e,0x1e10f1f0962df0e0,0x60df0e1b2e08d330,0x373f330dbf17e9,0x8b8b2e0a5f0e01e5,0x3e03043e53e06e0b,0xb2e5030e7a62df7,0x55005b00224e02e,0x8b8b0273df002002,0x51df9b9b0e08e0df,0x2e0cbf1b2e00e50e,0x1e8e0df0e70e08d,0x2e503300c62df72e,0x3df1e5050e08e0df,0x3302ea70df6e540,0xa70df1e0421df1e5,0xdf77dbf70e02e71e,0xdf02fe5421df421,0x220e05e0b0e37ea7,0xdf8b8b2e0503df00,0x30020020051e0fd0,0xa962dfa4e03b1ea0,0xd62df00efd0df3e,0x1ea0e00efd0df030,0x50030eae62dfa06b,0xb05b00225e033005,0x20551e0bc0dfaba,0x45e0551ea030020,0x52e05ebc0df4aa4e,0xde203300e52ea82f,0x20afe316fe209fe3,0xffe313fe209fe3de,0x9e2553df9e2bc220,0x72df1e180df872df,0x5f972df47fe72dfb,0xdfa72dfadf72df3,0xdf2e2abf1e21e18,0xf96f9afd72df7e18,0x505524332e3b362d,0x3df4550e3b2983df,0x72df73e3b8e74748,0x53b25b50e3b22e7d,0x3e7851eb01df7b5,0x93df1e03041e02e7,0x40303d073df0e08,0x3df0020030020e03,0xdf9af1e0df2e017,0xebf0df7e01e0df1e,0xf0df07b00182df00,0x1e0df000edc0df0b,0x1e50dc0dfdc0df1e,0x4ec60df70e5b3e2,0xdf0e1f0a83df0fbf,0x8fe24ea80df7f63,0xea80df282dfa80df,0xec60df7e5b9e2522,0xdc0df051ea80dfb,0xf70e5b3e21e501e7,0xec80df75e24ef60d,0x8f8e20e503730554,0x80dfbbfc80df3e24,0xef60df7e5b9e22ec,0xe70b1f051ec80dfb,0x33233022e44e3b1,0xce3b550334e0b1e5,0x8e0b7e40e54425b4,0xfe056e0b4e43e0,0xb31df1e4982df3e4,0x2df02020fbf0be0b,0xf44e5bd82df050ed,0xe080df45504ec40d,0xaf00203430554,0xa82df01ec40df5b,0xfb82df080df0f4f0,0x3e5b000b041e080d,0xdec40df9e5bd82df,0xb55440553e080df,0xe59d2df0e520e50e,0xe530e5c70df0e538,0x5821df50ecb0e520,0xec70df0e5092df2e,0xdf77f82df7478d41,0x192df7e5821df821,0xe52e0bbec70dfae5,0x44332e02e5a2f0,0x300563df0e0993df,0x9c04e5a663dfa00e,0xe03d8e0763df001e,0xf9c5201e5000e9c0,0x8b0600592df0c31d,0xdf9e23e9c000e9c0,0xdf63032e4b00e880,0xe4be33df4b4b6223,0xf1b3030e4b323df0,0x6221e4b0ecb2423d,0x3e22e1b892df002e,0xdf3e297f6e2872df,0x1e4b221e4b02e560,0x2044f01b7e560df2,0xb1e0447b7b0e04e,0xe051e040b0b770b,0x50a06001efe0df2,0xe0df2020e027e0fb,0xbf93df2e3bfe0dff,0x4433034423e450e3,0x47063df740e31e45,0xe46bf42e3b544334,0xe0ae0b8e45e3b470,0x4e403cf0e00a3df2,0xf3e0b263df0b00e3,0x9f3e4be00b0b363d,0x432f44be0b8b1e41,0x334e40e50e244322,0xe42e50b423441e57,0x70e40e00f550e452,0x72e42e5800f4a2df,0x55377f1e830e40e5,0x2a2df524287a2df8,0xf0e55ef30df5b5,0xdf0e80e51e1d555e,0x2dfaaf84cf41ef30,0x2e00f5a2df00f811,0x8550ef30df440b0b,0xf30df1e51e00f455,0xb550e4553e00fde,0xc6c11f58fbb2df0e,0xdf3ebcf22b5cf2b6,0xb22bfb2df2b4b492,0xf4bea2dfda2df2b2,0xdfa92df992dffd2d,0x2dfbce7f5af3e230,0xf351f3cb2df1af8a,0x2df0e6c023df5b2d,0x230df892df2b2bca,0x58fbb2dfe7f5af1e,0xdf3b2dfd4f67fe9f,0xf2b2bba2df40fdb2,0xdf2b972df2b0c2d,0x2b2b2df1b2df1e23,0xaff7f3af212df5cf,0xdf2bbd2b4b2df2bb,0xb7b2df6b2df1e230,0x2df2bf42dfe42df2,0x9e230df2bd8f2b8b,0xfeb2dfab2df9b2df,0x14e3562df462dfb2,0x14b1b1e1c4b1bc12,0xefc3dc2df3b92df,0xf4e2df7c2df6c2df,0x3dfbc2df1af15e2d,0x3f2df8c2df27f114,0x2e1b0e342f9c2df1,0xba2df1cc2df1fc33,0x1c1361f3319c2df1,0x311ca72df1cec2df,0xc4af1fc2df1c11c3,0xefc143f11ac2df11,0xefc1e1b1c1b1c1b1,0xe75e46e030013317,0xf40051e704e40e05,0xf02025501e45e050,0x20570df55038e5a5,0x1df5503550255030,0x70e02e570df4e5a2,0x21dfa21df773d2df,0xbe570dfee56d1e5a,0x2002e5d0f0e52e0b,0x28e722e40e048f00,0x444e07e74e45000e,0x63032e4b00e9b1e2,0xb243df4b4b66d2df,0x13030e4b7d2df0e4,0x64b2e20e9b18d2df,0xf0e22e1ca2df002e,0xe4bae2caf9e2cd2d,0x6bd2df1600ad2df3,0x33e0a1f016f5f66f,0x204e51ea1e0443,0xf9e0df52e0ae3d55,0xe0df00dd2df09e0d,0x2051ea000efb00e9,0xca0dfbeba0df14fe,0xeca0df55ed3cf51e,0x8bf9f8b2e2df5e20,0xdf6e2df51e5d0df,0x1e5d0df0efe21e97,0xf15dd2f10e355335,0x61e0c4b15d5db42d,0x2df631361e2df14b,0x129f1bcfe7f5afd9,0xe6bcbc15d2df1313,0xf2dfce2dfae2df5,0xc1e16e7f5afd2f6,0xe90cb72df0cde2df,0x61e10c17f11cf0c2,0x8e2df1e1b0c60c2e,0x8f69e2df16062df6,0x4154fbe2df1693f9,0xcf3e402277bf7434,0x2e74e453b3b5e744,0x4110e4750e75f2df,0xdf0e538e595f554,0xe530e5f30df55b9,0x473b2e7b4e5a01df,0x1dfa01df774f2df7,0xbbeb90df02fe5a0,0x5d215f05d03ebc9e,0xf10e24e090df15e2,0xc23d2df031314f2d,0x7f2df02e91e2bcb,0xae22e12b2df1b2df,0x17e090df00fe215f,0x50344330544034f0,0x333e74e40e20e75,0x3df4e40e20e755,0xe46e723e744cf0e4,0xe0b4e4500ce21e00,0xb3e49e048f01e25,0x3df0051e0441e04e,0x1e25500fbf0037,0x3df3e45e0be74e45,0xe02e74a82df0e410,0x53e453b3b0e72e40,0x334e71e3b0344330,0xe4777bf7720e7550,0x3e08e0b7e4022e70,0x3775f2df1e704e4,0xe00e400ae4de050e,0xe4de00cf6e0b4e43,0xb9b0df1e4df2df1,0x1d2df0e22e41e09e,0x22e42e10f42d2df2,0x41e10f2e22e401fe,0xb2d70df02eee0df,0x201e501e0b9e25e,0x203030205ea5f502,0x160df20555e8a0df,0x2e7b0e0550160df,0x303df701bf0503df,0x70558a0df8a0df77,0x8a0df2e00ea5f557,0xf2e0bbea5f0e500e,0x22e0ba6f0b0b403d,0xdf0e24e070df4de,0x500e160df0555e3b,0xe0bbe070df19fe25,0x78e5b0e0b5544052,0xb80df75e24ed60df,0xf9e20e503730554e,0xf803dfb80df0e2e2,0xd60df02fe22eb80d,0xe70cd051eb80dfbe,0xf14b61e3c4b14e31,0xf29f6dcf61e33e2d,0x6cfc4f6843dfd03d,0xe3fc9c2df14c2df,0xf13b2df6e03df6e6,0x3c19c2df10e3f03d,0xc2e93c35f3c013df,0x61e13c2bf1113df3,0xa03df1e1b3c63c2e,0xf33b03df33162df3,0x1120f33c03df13a8,0xdf2e91e24e30e42f,0xa13df194b2df9813,0xdf15e2331ac2df11,0x913df4f2df14ee80,0xa2df4a2df02f19cf,0xfbe232e245fde215,0x191f337cf17ee80d,0x4bb23df4b4b0ecb2,0xe64b0e21e4b482df,0x2df6b2df0523df02,0x4bbbf4b4e22e1b7b,0x3e2c6f9e2eaf221e,0xe2cb0df63032e4b,0xbf82df1b3034b4b0,0xb7ecb0df4e4b4e21,0xdf4b4b0332081f01,0xe21e4b772df4bc23,0x2e18b2df002e64b0,0x221e4b282df4b4e2,0x2e4b3e259f9e2e8f,0xdf4b4b0bb0df60e3,0x4b4bb82df0e4bb43,0xdf0e4b221e4b6e2,0x32e1b0e303017ebb,0x743df129f1260df3,0xdf65f11af1402df1,0xf1ab2df9b2df1433,0xecf3b1141f11c03d,0xf13b3313bd72df3b,0xfaf12353df214f2d,0xf3b121342df242df,0x117cf13bc1f1453d,0x3b4b11e260df1b0f,0x3b1b3b1b214b1b3b,0xf10e3ee260df2e1b,0xf10e38cf3960dfdb,0x88f04c4c00e10fdb,0xf2dfce2dfae2df1e,0x2df58fbb2dfe4f00,0x3dfe03df58fbcfbb,0x53df00cc2df71f94,0xdf01e88f0e72df00,0x922df39f011f07f2,0xdf206e11f00d22df,0xf00e88f0004f0813,0x4b00052df00523d,0xe88f4c04c0204b02,0xbe88ff23dfe23df5,0xf0433df65fe4f5d0,0x443df89f762df0c5,0xe1df30343df643df,0x27f0ae1df3be1dfc,0x943df10e32e1b0e3,0xc3e3f03df1db2df1,0x72df0d153df0d13f,0xf1653df0d11e30df,0xe311a13df10db22d,0x1b0d1b1e322e3bc0,0x5fe322e34b2e30d,0x3e3172df2e3933df,0xbe2df1e303d3d0,0x2e3413df2e3eb2df,0x9af0253df000d2df,0xe304bf08bf001e30,0xe00e3022e3e13df2,0xfae32330204b1e32,0xdf3e38cf3fc4e355,0xf2e2cd2df21e3960,0xe2df1ee70df2880d,0xdf0c2dfc7f053dfd,0xec2df83f153df013,0xe2eaf22ee70df1e2,0xf2e2952df9e2e8f2,0x2f253dfecf7ee70d,0xcf1ef80df1e2cbf9,0xf2bcf25cfb7f11f1,0xc2dfb3f653df113d,0x2e24ef80df00fe2f,0x453df25d23ef80df,0xdfde2962df23f8bf,0xf953df2f2df1e9a0,0x9fe255335aa2df49,0x50e353357e9a0df0,0xdf4e521e5a90df6e,0xdf1e5901df6e5783,0x473b42e52551ea90,0x901df901df777cf7,0x70e37ea90df02fe5,0x52e41e506b47332e,0x460dfaa400f0e41e,0xdf913df2320e700,0xe4b53df1e46e5046,0xe40e570e40e32f1,0x8570e323441e5733,0x788575e35692df1e,0x3e31e8de300f77f2,0xf3e92df8788f2df7,0xc53dfce3c13df3f0,0x8e5b10fe38152df8,0x393df06f2df05e3,0x3de2de31a2df0d7f,0x8fe39e2ce3d13df,0x205e350202050330,0xe31e0de3205032f0,0x30f22df0e53df001,0x8fe32e0be3e13df,0x87f00fe25e3d53df,0xffe2df1eaa0df6e2,0x3f163dff53df0ebc,0x7eaa0df9e25c2dfc,0x2dfd5f263df063df,0xf40e8b0e516fe2b6,0xf30df0e530e51a0d,0xfe2261df50e1d0e5,0xe52e0bbe1a0df01,0x50df416fe22e530f,0x554e3e0df40e24ed,0xed50dfee25503430,0xb52f0b563df3e0bd,0xf1eea0df0afe22e0,0xcb5cbc42dfcb463d,0xeea0df8e2cbcbc8f,0x16fe25c2f663df57,0xe52a0df40e8b0e5,0xe5392df0e5493df,0xf03fe2df0df50e9c,0x1e51edf0dfbe2a0d,0x6e0b3e4ee02e584f,0x43e0963df00292df,0xb390df1e4863df1e,0xe9beaf9b01fe29e0,0xe5b0782df25b2e22,0xf1e5b06e9b390df1,0xdf8e23bf5e2092d,0x9b074f051e9bbe39,0x60df1e5b00cfe21e,0xe9b0e82df25b1e2e,0xe60df192df1e5b02,0x963df3e0b55002fe,0xe21e0b5e20b24f0b,0xea60df42252df19f,0xe20e53434558e9b4,0xbea60df7e2252df6,0x5b0e0b550e452e0b,0xf2fd29f2df1efd1e,0x4f251e78f623df78,0x51e78fbefdde5b21,0x20e78f5576fc63df,0x2e22e9be8f9b01fe,0x5b0d90df1e5b025b,0x38f9e9b2e5b0af1e,0xe9bbed90df038e9b,0xcfe21e7013f051,0xdf1e5b0b60df1e5b,0xb60df7e9b5b5bd82,0x5e21e41ea55002fe,0x2df1e31e5b1e9b03,0x92df332dfd63dfaf,0xe39e5b9e3823df3f,0x2bf2df1e31e5b08f,0xb9e3923df32432df,0xce51efe208fe39e5,0x5503550f90df5503,0xe0bbef90df8e9b5b,0xf18fe22e5e5f0e52,0x50df07e29bf8e29b,0xf543034508e9b4ee,0x73df443e9bdee50d,0x20fe20e0b4436f40,0xf5503a0df5503ce5,0xb0e5672df0e5693d,0xe51e9bbe3a0df5e9,0xe9b5e660df28fe25,0xbe660df503430548,0xdf9e9b14fe29e0b,0x6f573df473df7e3c,0x8b0e528fe2c62df4,0x793df0e54a0df40e,0xf5e9b0e5472df0e5,0xb8f1e51e9bbe4a0d,0x3e3becf1b8e3b2e5,0x3b5252025b53b3b5,0x50e3b00e543341e7,0xc52df3b40e5f52df,0xb333b3473df73b3b,0xdf8b55333b0e53b3,0x31df9b9b5851ec01,0xf4e0d31df1e50e0d,0xdf0b0df253df0b0d,0x3d03d0e03d4e00b0,0xf3e030421e05b03d,0x2e0b0df573df0b0d,0x200773df001e13f,0x3df00e801df20030,0xe13f08b08b0087,0xe213f13f1e0b0df0,0x57fa50dfa50df14f,0x73df1e190dfa50df,0x8b86f60f8b973dfa,0x73dfd73df1e190df,0x1e190dfd62df53fe,0xf182df873dfdd2df,0x83dfdf2df1e3592d,0x9e355f319f632df0,0xf352df183df863df,0xe3f73df09fe3982d,0x5]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w363,w445,w552,w601,w611,w661,w675,w678],[w363,w445,w552,w601,w611,w664,w675,w678],[w363,w445,w552,w601,w611,w670,w675,w678],[w363,w445,w552,w601,w611,w675,w689],[w363,w445,w552,w603,w611,w675,w678],[w363,w445,w552,w605,w611,w675,w678],[w363,w445,w552,w608,w611,w675,w678],[w363,w445,w552,w610,w611,w675,w678],[w363,w445,w552,w611,w614,w675,w678],[w363,w445,w552,w611,w615,w675,w678],[w363,w445,w552,w611,w623,w675,w678],[w363,w445,w552,w611,w627,w675,w678],[w363,w445,w552,w611,w628,w675,w678],[w363,w445,w552,w611,w630,w675,w678],[w363,w445,w552,w611,w635,w675,w678],[w363,w445,w552,w611,w637,w675,w678],[w363,w445,w552,w611,w647,w678],[w363,w445,w552,w611,w657,w675],[w363,w445,w552,w611,w657,w675,w678],[w363,w445,w552,w611,w662,w675,w678],[w363,w445,w552,w611,w664,w675,w678,w689],[w363,w445,w552,w611,w668,w675,w678],[w363,w445,w552,w611,w669,w675,w678],[w363,w445,w552,w611,w670,w675,w678,w689],[w363,w445,w552,w611,w674,w678],[w363,w446,w552,w611,w675,w678],[w363,w448,w552,w611,w675,w678],[w363,w458,w552,w611,w675,w678],[w363,w488,w552,w611,w675,w678]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 529) (nx := stop_x_7) (decHints stop_P 932 [0x53df711e41e3b0e5,0xd0df8b57e3b51e73,0xb3b4e795f77855e4,0x730e7583df2e7073,0xb42e3b0e7377550e,0x5f85f453df85f2e3,0xdf3b4eab0df7e3b8,0xb1eab0df33b3bd73,0xfa42df3b942df6b6,0xb6b06b6b77001e85,0xb333b3683df73b06,0x5f85f4333b3553b3,0x53e3b5b4044be3b8,0xc0dfab0e53b50e45,0xaa5852df3b5857e0,0xdf0e505500ae0df,0x31e0ae0df2e51eae,0x8cf32e0542df041e,0xa1e505e3d53df2e3,0x2dfae3f73dfee38e,0x3e3552e3372df327,0xf0206f2df01e31e0,0x3533df31e020e32d,0xe3b27fe304fe5b9e,0xf642df3b3b541e31,0x32df3bef2df42495,0x49e3633df33bf8f8,0x3b4245652df3b3b5,0x328fe231fe33b28f,0xe025fe326fe225fe,0xf0009f002cf01e31,0xe3b33df3205020a5,0x18fe320502052e09,0xae3383dfce3383df,0x20203df2e01e31e0,0xb9e3c33df320d7f0,0xb06fe228fe305fe5,0xf0cfe22e9b553df9,0x83df6e9b06fe950d,0x9b079f63f893df04,0x37e1df305883df5e,0xfce0df41e51e9b50,0xf52554473b44ce0d,0xdf77d33df7551f1d,0xe5e3f1e5ec0dfec0,0xe1b0df43552e409f,0x1eec0df553420e5a,0xecb1e544b83df44,0xdfec0df4e5ec0df5,0x980df2e428fe2ec0,0x9b5440551ea0e2ee,0x20e9b5503430555e,0x22e5b0e21e5b11fe,0x5b221e5b225e5b0e,0xa0e206fe850df21e,0xe6f64f993df051e,0xe1df30554e2c0dfa,0xf1e50e2c0df55038,0x52554473b41ee40d,0xdf77f33df75595f,0xfe5f3f1e5fc0dffc,0x420e504fee40df07,0x83df441efc0df553,0xfc0df50ebb1e544c,0xfe2fc0dffc0df4e5,0xa0e2eed80df2e428,0x4e2e0df45440551e,0xe20ebb5500ebb055,0xf0e11fbeda0df14f,0xff6fe83df683df2a,0xdff83dfd83dfe62d,0x630df14fe2c9f9e1,0xe22f5d6f093df5be,0x506fe630df2cfe25,0x776b6b4553432f0e,0x6b2e5d6f5193df55,0xe22f0e50e222f50e,0x3df01e32f1e02,0xdf20302030068f0,0x6b02e460df9cf46,0x20500500500e32f0,0x5e32f0e51ea02050,0xfe32fc73dfb73df,0x83df43e460df5500,0x5e460df5469f4057,0x369f43022093df4,0xaa8bfa4e01e6b2,0xedb8e3d1e0e53df,0x83df4edb00e73df0,0xe6b0ea008b1edb0,0x40030eae83dfa0e0,0x32f0e03300193df,0x8fe23e6b20030020,0x5ae2b0df43552e42,0xdf441e9b55345b0e,0x41e0be9b1e544593,0xf00103df00e31df0,0xe1f020903df00cc,0x360dfb43df360df2,0x407fe5b0003f041e,0x60df55005fec50df,0x5e360df5440553e3,0x360df4200e03f055,0x2e0963df004ce00e,0x5b0df21e05b004aa,0xdf0ab00183df06e,0xea000e03f0ea005b,0x5b0e03300593df42,0x3f03f1ea1e500200,0x14fe208fe314fe20,0x208fe314fe208fe3,0xfe22e9b853df9bbe,0x3df1e9bbee30df02,0xe9bebffcfd93dfa9,0xe9bde590df14fe21,0xdfa9f0a3dff93df1,0x1e9b072]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 179 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w6,w363,w445,w552,w611,w675,w678],[w9,w363,w445,w552,w611,w675,w678],[w14,w363,w445,w552,w611,w675,w678],[w49,w363,w445,w552,w611,w675,w678],[w61,w363,w445,w552,w611,w675,w678],[w74,w363,w445,w552,w611,w675,w678],[w114,w363,w445,w552,w611,w675,w678],[w131,w363,w445,w552,w611,w675,w678],[w135,w363,w445,w552,w611,w675,w678],[w150,w363,w445,w552,w611,w675,w678],[w182,w363,w445,w552,w611,w675,w678],[w203,w363,w445,w552,w611,w675,w678],[w268,w363,w445,w552,w611,w675,w678],[w330,w363,w445,w552,w611,w675,w678],[w348,w363,w445,w552,w611,w678],[w356,w363,w445,w552,w611,w675,w678],[w363,w420,w445,w552,w611,w675,w678],[w363,w435,w445,w552,w611,w675,w678],[w363,w445,w518,w552,w611,w675,w678],[w363,w445,w552,w601,w611,w675,w678],[w363,w445,w552,w611,w664,w675,w678],[w363,w445,w552,w611,w670,w675,w678],[w363,w445,w552,w611,w675,w678,w684],[w363,w445,w552,w611,w675,w678,w687],[w363,w445,w552,w611,w675,w678,w689]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 179) (nx := stop_x_8) (decHints stop_P 1189 [0x33226bf21e342f33,0x3e22df8e3b12df5b,0x1e31e28e3b22df0e,0x26e362f3231f250f,0xf09fe3251f2ad2e3,0x5b33f1f30e28e340,0x2df0e3f22df5e31e,0xf241f1e31e28e3a2,0xe3be5b9e371f3261,0xbf21e394f0e320cf,0x3b5f7e315f5b1e37,0xf1e36dbdc8f04f8e,0x3e3f3b0f83fc0f14,0x3fd8fc3f5e3f3f2e,0xd4e370f0dfe343fb,0x2b1f25b60fbce0fd,0x2df5ba3f26f22faf,0x5e5d0e25e140df71,0x73f39d382f93f66f,0xd1e140df1e2432df,0xd80f5dd3f1e2e0fd,0x231f206f2e5d90f5,0xd298f216f1e140df,0x140df261f256f1e5,0xf83f96fb6f1e5dbe,0xf5b0e20e5b1e5da8,0xdf0e5b33e5bdf1d,0xf5b0e9b0e5b0e245,0x2df0e5b30e5b6a0d,0x450df5bb2f1e5b13,0x4f6a0df298f2ed1e,0xdf251f251e6a0df5,0x2e5bd0f3e5b3e450,0x50dfa1f2e5b6a0df,0x3f34f51e6a0dfbe4,0x3f93f50e6a0df55b,0x5255b5d2fc5f2522,0xf50e35e540df5b52,0x5f5b5f30f54e580d,0x2f81f1e540df5cdd,0xf92f580df91fa8f5,0xdf33553351e580d,0xdf33520f5c2f554,0x80dfbe540df1e558,0x2e370f0e330f51e5,0xf0e2890df0e236e2,0x35e9b0e21bf0e218,0x9b24f9bee2e2f0e2,0x890df6e2b2f9e22e,0xcdbde5f76f1e9bbe,0x680df0e23be21e9b,0x20bf0e238e9b5b22,0xe680df5e2d0f10fe,0xf43f53fb8f1e9bd,0x90df20e3be21e9b2,0xe24af0e25bf0e27,0xa1f0dfe25b5b4e9b,0x51e9bbe790df38e2,0xdf0e236e20e35533,0xaf0e2332df0e2470,0xf880df1e2bc31e2a,0x212df0e230e2112d,0xe5b22e470df08fe2,0x21e5b22e880df221,0xf51e880dfbe470df,0x5e20e880df556df6,0x230e227f2e2242df,0xc31e2bc22780df0e,0xe230e297fbcf1e2b,0xf08fe2d3fbe225f0,0x6f79f1ebcfde780d,0x3ce21ebcf91fb0fe,0xc9f970df1e2750df,0xcf1df0e2532df0e2,0xaf9f0df1e2bc31e2,0xfde2306fe242f228,0x3351e9f0dfbe970d,0x23225b5b4e20e355,0x5b225b5b225b5b0e,0x23225b5b0e23225b,0xfbe7a0df7e5b11fe,0xf5504fe1f51eed0d,0x140dfe0fdd0eed0d,0xf5b69f1e25bbe1df,0x1df5ebc0e25e340d,0x1df321f3e9f37f1f,0xe340df1e2ae1df9e,0xfbc22e0fddd4f221,0xdf250f2f9f1ebc57,0x1ebc2ed2d9f1e340,0xcbe340df241f2c4f,0xc81f14f67f47f1eb,0xdfd6f22ce1df4eb,0x1dff5f49f99f1e06,0x1df33f402dfe4f7e,0x60df224f202f228e,0x90f80f08f257f1e0,0x1e060df262f2a7f2,0x271f2b7f254f2c7f,0xe3f6af2af7e060df,0x55b51e25b50e392f,0x8f7af37f54e740df,0xe42f5a9ffcf93f5f,0xf2f9f1e740df4e24,0x221e42fa7f42f206,0x25251e740df220e3,0xfbe740df1e51e42f,0x355f3f33d7f51e42,0x1e5b46f5b20e5b0e,0x9f1e870df0e5bf7f,0xdfc7f370df216f2d,0xb33e5b2ad251e370,0x370df0e2870df0e5,0x5b64f0e5b30e5b5e,0xbe870df9e5bbaf3e,0x55c3f3af51e370df,0x6f5b20e5b0e370df,0x70df0e5bcaf1e5b3,0x7b0df256f2c4f1e2,0x5b23251e7b0dfb7f,0xb270df270df0e33e,0xe5b63f0e5bccf0e5,0xe27b0df7b0df0e30,0x20e36e5b17f3e5b0,0x51e7b0dfbe270df2,0x2f9b02fe20e35533,0x22e150df5e22e9b0,0xe9bcaf3e9b2e2f7f,0xf0e22bf24e150df2,0xdf2e9b45f9b1e2a6,0x230e2122df20e321,0xf39f1e9bbe150df2,0x39f51e9bd5fc8fc6,0xf37f51e050df576f,0x1f47f2544fa2f259,0xb5f2afb5f79fb6fc,0xf335540f33d7f51e,0xf5255b5255b5050d,0xe5b5f335b8f5822d,0xb5f0e303fe050df2,0x1eb5f540df30f55e,0x5f530f50e3922df3,0xf11f6e2d4f7e22eb,0x50df0afe22e11f08,0xdf32e2422df25ea,0xc1f1e11f25d29ea5,0x11f211f52fc0f09f,0x32df225e11f632df,0xf2286f31e2732df8,0x2e640df0ffe21e11,0xb17f3e9b5e2baf22,0xb5b206fe640df1e9,0xd8f87f822df1e9b5,0x230e9b68f6e9bc2f,0xfe23e302fe21e9b2,0x84f2e34bf0dfe308,0x332bc4e3e32df4e3,0xf0dfe3223e31afe2,0xe1fce374f2e3d22d,0xf67f1e3f6fe5fc6f,0xf6e36af3e6f96f09,0xf87f3af1e322e3f4,0xe322e35b6e353f34,0xe3750df4e3522dfe,0xe3540df3e3922df2,0xd]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 25 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w363,w445,w552,w611,w675,w678]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 25) (nx := stop_x_9) (decHints stop_P 40 [0x50df61f62fb0f83f,0xf41f31f14fb3f1e7,0xbd1e480df70f480d,0xf1e750df71f9df3f,0xe480dfad51fe3f43,0x50df40f21fc3f6d1,0xc8f04f1e480dfbe7,0x1e480df50f33f]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 8495196194883244014
def wit : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 12) (p2 := 44) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127560__k13

theorem PEqualNP.Outside.V_meta_127560__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8495196194883244014 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8495196194883244014 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127560__k13.upper, PEqualNP.Outside.V_meta_127560__k13.lower⟩
