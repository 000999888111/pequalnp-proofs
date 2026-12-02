import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128685__k13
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
def full : Nat := 0xffffffffffffffff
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
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000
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
  | 0 => 0x2222222222222222 | 1 => 0xc0c0c0c0c0c0c0c | 2 => 0xf000f000f000f0
  | 3 => 0xff000000ff00 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 0x4444444444444444 | 1 => 0x3030303030303030 | 2 => 0xf000f000f000f00
  | 3 => 0xff000000ff0000 | _ => 0xffff00000000
def keM : Nat → Nat
  | 0 => 0x9999999999999999 | 1 => 0xc3c3c3c3c3c3c3c3 | 2 => 0xf00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ff | _ => 0xffff00000000ffff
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
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
def SignedPair (w : Sig) (flip : Bool) (p n : Row) : Prop :=
  if flip then bit p w = false ∧ bit n w = true else bit p w = true ∧ bit n w = false
def HasSignedCover (T : Sig) (S : Finset Sig) : Prop :=
  ∃ sign : Sig → Bool, ∀ p n, bit p T = true → bit n T = false →
    ∃ w ∈ S, SignedPair w (sign w) p n
theorem signedGatePair {u d} (hd : allowed u d) (a b : Sig) (flip : Bool) (p n : Row)
    (h : SignedPair (bin d a b) flip p n) :
    SignedPair a (flip ^^ (d == 3)) p n ∨ SignedPair b (flip ^^ (d == 2)) p n := by
  rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    cases flip <;> cases hpa : bit p a <;> cases hpb : bit p b <;>
    cases hna : bit n a <;> cases hnb : bit n b <;>
    simp_all [SignedPair, bit_bin]
theorem signedTight {u T k S} (run : Live u T k S) (tight : S.card = k + 1) :
    HasSignedCover T S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    exact ⟨fun _ => false, fun p n hp hn => ⟨T, Finset.mem_singleton_self _, hp, hn⟩⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfr, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card = k + 1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨sg, covers⟩ := ih tail eq
    let fa := sg (bin d a b) ^^ (d == 3)
    let fb := sg (bin d a b) ^^ (d == 2)
    let s' := fun v : Sig => if v = a then fa else if v = b then fb else sg v
    refine ⟨s', ?_⟩
    intro p n hp hn
    obtain ⟨v, hv, cut⟩ := covers p n hp hn
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rcases signedGatePair hd a b (sg (bin d a b)) p n cut with ca | cb
      · exact ⟨a, Finset.mem_insert_self _ _, by simpa [s', fa] using ca⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          by simpa [s', fb, Ne.symm hab] using cb⟩
    · have nva : v ≠ a := fun e => ha (e ▸ hu)
      have nvb : v ≠ b := fun e => hb (e ▸ hu)
      exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),
        by simpa [s', nva, nvb] using cut⟩
def signedPairBits (w : Nat) (flip : Bool) (pair : Nat × Nat) : Bool :=
  if flip then !(w.testBit pair.1) && w.testBit pair.2
  else w.testBit pair.1 && !(w.testBit pair.2)
def blockedSigns : List Nat → List (Nat × Nat) → Bool
  | [], ps => !ps.isEmpty
  | w :: ws, ps =>
    if ps.isEmpty then false else
    let a := ps.filter fun q => !(signedPairBits w false q)
    let b := ps.filter fun q => !(signedPairBits w true q)
    if ps.all (fun q => !(signedPairBits w false q)) then blockedSigns ws b
    else if ps.all (fun q => !(signedPairBits w true q)) then blockedSigns ws a
    else blockedSigns ws a && blockedSigns ws b
theorem blockedSigns_sound (sign : Sig → Bool) {ws : List Nat} {pairs : List (Nat × Nat)}
    (h : blockedSigns ws pairs = true) :
    ∃ q ∈ pairs, ∀ w ∈ ws, signedPairBits w (sign (W w)) q = false := by
  induction ws generalizing pairs with
  | nil =>
    cases pairs with
    | nil => exact False.elim (Bool.noConfusion h)
    | cons q qs => exact ⟨q, List.mem_cons_self .., fun _ hm => nomatch hm⟩
  | cons w ws ih =>
    have extend (b : Bool) (hp : blockedSigns ws (pairs.filter fun q => !(signedPairBits w b q)) = true)
        (ok : ∀ q ∈ pairs, signedPairBits w b q = false → signedPairBits w (sign (W w)) q = false) :
        ∃ q ∈ pairs, ∀ v ∈ w :: ws, signedPairBits v (sign (W v)) q = false := by
      obtain ⟨q,hq,tail⟩ := ih hp
      obtain ⟨hm,miss⟩ := List.mem_filter.mp hq
      refine ⟨q, hm, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ok _ hm (by simpa using miss)
      · exact tail _ hv
    simp only [blockedSigns] at h
    split at h
    · exact False.elim (Bool.noConfusion h)
    · split at h
      next ha =>
        apply extend true h
        intro q hq hq'
        cases he : sign (W w)
        · simpa using (List.all_eq_true.mp ha q hq)
        · exact hq'
      next =>
        split at h
        next hb =>
          apply extend false h
          intro q hq hq'
          cases he : sign (W w)
          · exact hq'
          · simpa using (List.all_eq_true.mp hb q hq)
        next =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨ha,hb⟩ := h
          cases he : sign (W w)
          · exact extend false ha (fun _ _ miss => by simpa [he] using miss)
          · exact extend true hb (fun _ _ miss => by simpa [he] using miss)
def signedHint (T k : Nat) (ws : List Nat) (pairs : List (Nat × Nat)) : Bool :=
  Nat.beq ws.length (k + 1) &&
  pairs.all (fun q => decide (q.1 < 64) && decide (q.2 < 64) && T.testBit q.1 && !(T.testBit q.2)) &&
  blockedSigns ws pairs
theorem signedHint_sound {T k : Nat} {ws : List Nat} {pairs : List (Nat × Nat)}
    (nd : (ws.map W).Nodup) (ok : signedHint T k ws pairs = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  simp only [signedHint, Bool.and_eq_true] at ok
  have len := Nat.eq_of_beq_eq_true ok.1.1
  intro t ht run
  have sc := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at sc
  have tk : t = k := by omega
  subst t
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup nd, List.length_map, len]
  obtain ⟨sign, cover⟩ := signedTight run tight
  obtain ⟨⟨a, b⟩, member, missing⟩ := blockedSigns_sound sign ok.2
  have valid := List.all_eq_true.mp ok.1.2 (a,b) member
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at valid
  let p : Row := ⟨a, valid.1.1.1⟩
  let n : Row := ⟨b, valid.1.1.2⟩
  have hp : bit p (W T) = true := (bit_W p T).trans valid.1.2
  have hn : bit n (W T) = false := (bit_W n T).trans valid.2
  obtain ⟨w, hw, cut⟩ := cover p n hp hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  have miss := missing v hv
  cases eq : sign (W v) <;>
    simp [SignedPair, signedPairBits, eq, bit_W, p, n] at cut miss <;>
    simp [cut.1, cut.2] at miss
abbrev SignedD := Nat × List (Nat × Nat)
abbrev SignedM := SignedD
def mkSignedM (q : SignedD) : SignedM := q
def signedCfgOK (T : Nat) (q : SignedD) := Nat.beq q.1 T
abbrev Tabs := List CutV × List SignedD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List SignedD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if u then
      match get16 kwms (Nat.sub i n0) with
      | some q => signedHint q.1 k (kidRaw rest a b z ka kb) q.2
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
def suffEx : List (Nat × Nat × Nat × Nat) → List (Nat × Nat)
  | [] => [(0, 0)]
  | (_, _, _, kw) :: ws => match suffEx ws with
    | [] => [(kw, 0)]
    | (so, sd) :: sfs => (Nat.lor kw so, Nat.lor sd (Nat.land kw so)) :: (so, sd) :: sfs
def hasTwoPair1 (only uw kw : Nat) : Bool :=
  let own := Nat.land only kw
  let yes := Nat.land own uw
  !(Nat.beq yes 0) && !(Nat.beq own yes)
def hasTwoPairWI (only : Nat) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | (_, uw, _, kw) :: ws =>
    let own := Nat.land only kw
    let yes := Nat.land own uw
    if !(Nat.beq yes 0) && !(Nat.beq own yes) then true
    else hasTwoPairWI only ws
def fastAuto (u : Bool) (k rlen o oR dR o0 kz uz ua kaM ub kbM : Nat) (ja jb : Bool)
    (prefWI bsWI : List (Nat × Nat × Nat × Nat)) : Bool :=
  if !u || !(Nat.beq k (Nat.add rlen (Nat.add (bl ja) (bl jb)))) then false else
  let d0 := Nat.lor dR (Nat.land oR kz)
  let o1 := bif ja then Nat.lor o0 kaM else o0
  let d1 := bif ja then Nat.lor d0 (Nat.land o0 kaM) else d0
  let d := bif jb then Nat.lor d1 (Nat.land o1 kbM) else d1
  let only := Nat.xor o d
  hasTwoPair1 only uz kz ||
  (ja && hasTwoPair1 only ua kaM) ||
  (jb && hasTwoPair1 only ub kbM) ||
  hasTwoPairWI only prefWI ||
  hasTwoPairWI only bsWI
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat))
    (a b z uz kz ua kaM ub kbM oR dR o0 o : Nat) (ka kb : Bool) (hs : List Nat) : Option (List Nat) :=
  if !(Nat.beq o allM) then some hs
  else if fastAuto u k rlen o oR dR o0 kz uz ua kaM ub kbM ka kb prefWI bsWI then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a ua kaM b ub kbM z uz kz oR dR : Nat)
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat)) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k rlen then some hs else
  let o0 := Nat.lor oR kz
  if Nat.blt k (Nat.add rlen 1) then
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 o0 false false hs
  else
    let oA := Nat.lor o0 kaM
    match (if Nat.blt k (Nat.add rlen 2) then some hs
      else chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor oA kbM) true true hs) with
    | none => none
    | some hs1 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 oA true false hs1 with
    | none => none
    | some hs2 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor o0 kbM) false true hs2 with
    | none => none
    | some hs3 =>
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 o0 false false hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM oR dR : Nat)
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat)) (hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else
        let uz0 := Nat.land ua ub
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z0 uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else
        let uz1 := Nat.lor ua ub
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z1 uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else
        let uz2 := Nat.sub ua (Nat.land ua ub)
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z2 uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR prefWs bsWs prefWI bsWI hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else
      let uz3 := Nat.sub ub (Nat.land ub ua)
      chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z3 uz3 (Nat.xor uz3 (Nat.sub vb (Nat.land vb va))) oR dR prefWs bsWs prefWI bsWI hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z0 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z1 0 (Nat.land (Nat.lor ua ub) (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefO, prefD, hs =>
    let sf := match sfs with | x :: _ => x | [] => (0, 0)
    let oR := Nat.lor prefO sf.1
    let dR := Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM oR dR prefWs bsWs prefWI bs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) ((b, ub, vb, kbM) :: prefWI) bs bsWs sfs (Nat.lor prefO kbM) (Nat.lor prefD (Nat.land prefO kbM)) hs'
  | _, _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefO, prefD, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs prefWI as asWs sfs prefO prefD hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) ((a, ua, va, kaM) :: prefWI) as asWs sfs (Nat.lor prefO kaM) (Nat.lor prefD (Nat.land prefO kaM)) hs'
  | _, _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] [] winfo s (suffEx winfo) 0 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (signedCfgOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (signedCfgOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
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
      cases hu : u with
      | false => simp [hu] at hi
      | true =>
        simp only [hu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkSignedM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hcfg : signedCfgOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          have eqT : q.1 = T := Nat.eq_of_beq_eq_true hcfg
          rw [← kidRaw_fin]
          apply signedHint_sound (kidRaw_nd nk)
          simpa only [mkSignedM, eqT] using hi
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
def ExCov (u : Bool) (P Q : List Nat) (o d : Nat) (l : List (Nat × Nat × Nat × Nat)) : Prop :=
  (∀ x ∈ l, WInv u P Q x) ∧
  o < 2 ^ (P.length * Q.length) ∧
  d < 2 ^ (P.length * Q.length) ∧
  (∀ e < P.length * Q.length,
    (o.testBit e = false → ∀ x ∈ l, x.2.2.2.testBit e = false) ∧
    (o.testBit e = true → d.testBit e = false →
      ∀ x ∈ l, ∀ y ∈ l, x.2.2.2.testBit e = true → y.2.2.2.testBit e = true → x.1 = y.1))
theorem exCov_nil (u : Bool) (P Q : List Nat) : ExCov u P Q 0 0 [] :=
  ⟨fun _ h => (by cases h), Nat.two_pow_pos _, Nat.two_pow_pos _,
   fun _ _ => ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
theorem exCov_single {u P Q x} (hx : WInv u P Q x) : ExCov u P Q x.2.2.2 0 [x] := by
  refine ⟨fun y hy => by rw [List.mem_singleton.mp hy]; exact hx, hx.2.2.1, Nat.two_pow_pos _, fun e _ => ⟨?_, ?_⟩⟩
  · intro ho y hy; rw [List.mem_singleton.mp hy]; exact ho
  · intro _ _ y hy z hz _ _; rw [List.mem_singleton.mp hy, List.mem_singleton.mp hz]
theorem exCov_merge {u P Q o1 d1 o2 d2 l1 l2}
    (h1 : ExCov u P Q o1 d1 l1) (h2 : ExCov u P Q o2 d2 l2) :
    ExCov u P Q (Nat.lor o1 o2) (Nat.lor (Nat.lor d1 d2) (Nat.land o1 o2)) (l1 ++ l2) := by
  refine ⟨fun x hx => (List.mem_append.mp hx).elim (h1.1 x) (h2.1 x),
    Nat.or_lt_two_pow h1.2.1 h2.2.1,
    Nat.or_lt_two_pow (Nat.or_lt_two_pow h1.2.2.1 h2.2.2.1) (Nat.and_lt_two_pow _ h2.2.1),
    fun e he => ⟨?_, ?_⟩⟩
  · intro ho x hx
    rw [tb_lor, Bool.or_eq_false_iff] at ho
    rcases List.mem_append.mp hx with hx | hx
    · exact (h1.2.2.2 e he).1 ho.1 x hx
    · exact (h2.2.2.2 e he).1 ho.2 x hx
  · intro ho hd x hx y hy hxb hyb
    rw [tb_lor, Bool.or_eq_true] at ho
    rw [tb_lor, tb_lor, tb_land, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨hd1, hd2⟩, hdisj⟩ := hd
    rcases ho with ho1 | ho2
    · have ho2f : o2.testBit e = false := hdisj.resolve_left (by rw [ho1]; decide)
      have hx1 : x ∈ l1 := (List.mem_append.mp hx).resolve_right fun h => Bool.noConfusion (((h2.2.2.2 e he).1 ho2f x h).symm.trans hxb)
      have hy1 : y ∈ l1 := (List.mem_append.mp hy).resolve_right fun h => Bool.noConfusion (((h2.2.2.2 e he).1 ho2f y h).symm.trans hyb)
      exact (h1.2.2.2 e he).2 ho1 hd1 x hx1 y hy1 hxb hyb
    · have ho1f : o1.testBit e = false := hdisj.resolve_right (by rw [ho2]; decide)
      have hx2 : x ∈ l2 := (List.mem_append.mp hx).resolve_left fun h => Bool.noConfusion (((h1.2.2.2 e he).1 ho1f x h).symm.trans hxb)
      have hy2 : y ∈ l2 := (List.mem_append.mp hy).resolve_left fun h => Bool.noConfusion (((h1.2.2.2 e he).1 ho1f y h).symm.trans hyb)
      exact (h2.2.2.2 e he).2 ho2 hd2 x hx2 y hy2 hxb hyb
theorem exCov_snoc {u P Q o d l x} (hl : ExCov u P Q o d l) (hx : WInv u P Q x) :
    ExCov u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (l ++ [x]) := by
  have hm := exCov_merge hl (exCov_single hx)
  have hd0 : Nat.lor d 0 = d := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
  rwa [hd0] at hm
theorem exCov_cons {u P Q o d l x} (hx : WInv u P Q x) (hl : ExCov u P Q o d l) :
    ExCov u P Q (Nat.lor x.2.2.2 o) (Nat.lor d (Nat.land x.2.2.2 o)) (x :: l) := by
  have hm := exCov_merge (exCov_single hx) hl
  have hd0 : Nat.lor 0 d = d := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.false_or]
  rw [hd0, List.singleton_append] at hm; exact hm
theorem exCov_cons_comm {u P Q o d l x} (hx : WInv u P Q x) (hl : ExCov u P Q o d l) :
    ExCov u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (x :: l) := by
  have hm := exCov_cons hx hl
  rwa [show Nat.lor x.2.2.2 o = Nat.lor o x.2.2.2 from Nat.or_comm _ _,
       show Nat.land x.2.2.2 o = Nat.land o x.2.2.2 from Nat.and_comm _ _] at hm
theorem exCov_kmCov {u P Q o d l} (h : ExCov u P Q o d l) : KMaskCov u P Q o (l.map Prod.fst) := by
  refine ⟨h.2.1, fun i j hi hj w hw hm => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  have hlt : i * Q.length + j < P.length * Q.length := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  have h0 := (h.2.2.2 (i * Q.length + j) hlt).1 hm x hx
  have htb := ((h.1 x hx).2.2.2.2 i j hi hj).2.2
  rw [h0] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at htb; exact htb))
  · cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at htb; exact htb))
theorem suffEx_ne_nil : ∀ l : List (Nat × Nat × Nat × Nat), suffEx l ≠ []
  | [] => by decide
  | _ :: tl => by unfold suffEx; cases suffEx tl <;> exact List.cons_ne_nil _ _
theorem suffEx_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    ExCov u P Q ((suffEx ws).headD (0, 0)).1 ((suffEx ws).headD (0, 0)).2 ws
  | [], _ => exCov_nil u P Q
  | x :: xs, hxs => by
    have ih := suffEx_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := hxs x (List.mem_cons_self ..)
    unfold suffEx
    cases hs : suffEx xs with
    | nil => exact False.elim (suffEx_ne_nil xs hs)
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      exact exCov_cons hx ih
theorem exists_tb_of_ne_zero {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m 0 = false) :
    ∃ e < K, m.testBit e = true := by
  by_contra h
  have hm0 : m = 0 := Nat.eq_of_testBit_eq fun e => by
    rw [Nat.zero_testBit]
    by_cases he : e < K
    · cases hb : m.testBit e
      · rfl
      · exact False.elim (h ⟨e, he, hb⟩)
    · exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm0, Nat.beq_refl] at hne; exact Bool.noConfusion hne
theorem exists_tb_of_and_ne {K own uw : Nat} (ho : own < 2 ^ K)
    (hne : Nat.beq own (Nat.land own uw) = false) :
    ∃ e < K, own.testBit e = true ∧ uw.testBit e = false := by
  by_contra h
  have heq : own = Nat.land own uw := Nat.eq_of_testBit_eq fun e => by
    rw [tb_land]
    by_cases he : e < K
    · cases hb : own.testBit e
      · rfl
      · cases hu : uw.testBit e
        · exact False.elim (h ⟨e, he, hb, hu⟩)
        · rfl
    · have h0 : own.testBit e = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le ho (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0, Bool.false_and]
  rw [← heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
theorem hasTwoPair1_sound {T k o d : Nat} {P Q ws : List Nat} {l : List (Nat × Nat × Nat × Nat)} {x : Nat × Nat × Nat × Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hex : ExCov true P Q o d l) (hx : x ∈ l)
    (hnd : (ws.map W).Nodup) (hlen : ws.length = k + 1)
    (hfin : ((l.map Prod.fst).map W).toFinset = (ws.map W).toFinset)
    (hit : hasTwoPair1 (Nat.xor o d) x.2.1 x.2.2.2 = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  unfold hasTwoPair1 at hit
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hit
  obtain ⟨hyes_ne, hown_ne⟩ := hit
  have hxinv := hex.1 x hx
  set K := P.length * Q.length
  set own := Nat.land (Nat.xor o d) x.2.2.2
  have hown_lt : own < 2 ^ K := Nat.and_lt_two_pow _ hxinv.2.2.1
  have hyes_lt : Nat.land own x.2.1 < 2 ^ K := Nat.and_lt_two_pow _ hxinv.1
  obtain ⟨e1, he1, hyes1⟩ := exists_tb_of_ne_zero hyes_lt hyes_ne
  rw [tb_land, Bool.and_eq_true] at hyes1
  obtain ⟨e2, he2, hown2, huw2⟩ := exists_tb_of_and_ne hown_lt hown_ne
  intro t ht run
  have sc := live_size run
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen] at sc
  have tk : t = k := by omega
  subst t
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
  obtain ⟨sg, cover⟩ := signedTight run tight
  have forced : ∀ e, e < K → own.testBit e = true → sg (W x.1) = !(x.2.1.testBit e) := by
    intro e he hown
    have hown' := hown
    dsimp only [own] at hown'
    rw [tb_land, Bool.and_eq_true] at hown'
    obtain ⟨hxd, hkw⟩ := hown'
    have ho_t : o.testBit e = true := by
      cases ho0 : o.testBit e
      · exact False.elim (Bool.noConfusion (((hex.2.2.2 e he).1 ho0 x hx).symm.trans hkw))
      · rfl
    have hd_f : d.testBit e = false := by
      rw [tb_xor, ho_t] at hxd
      cases hd0 : d.testBit e
      · rfl
      · rw [hd0] at hxd; exact False.elim (Bool.noConfusion hxd)
    have hQpos : 0 < Q.length := by
      by_contra hq0
      have he0 : Q.length = 0 := by omega
      dsimp only [K] at he; rw [he0, Nat.mul_zero] at he; omega
    let i := e / Q.length
    let j := e % Q.length
    have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
    have hj : j < Q.length := Nat.mod_lt e hQpos
    have eidx : i * Q.length + j = e := by rw [Nat.mul_comm]; exact Nat.div_add_mod e Q.length
    have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
    have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
    let p : Row := ⟨P[i], hpi.1⟩
    let n : Row := ⟨Q[j], hqj.1⟩
    obtain ⟨v, hv, cut⟩ := cover p n ((bit_W p T).trans hpi.2) ((bit_W n T).trans hqj.2)
    rw [← hfin, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨w1, hw1, rfl⟩ := hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw1
    have hyinv := hex.1 y hy
    have hy_kw : y.2.2.2.testBit e = true := by
      rw [← eidx, (hyinv.2.2.2.2 i j hi hj).2.2]
      simp only [↓reduceIte]
      cases hs : sg (W y.1) <;> simp only [SignedPair, hs, ↓reduceIte, Bool.false_eq_true, bit_W, p, n] at cut <;> rw [cut.1, cut.2] <;> rfl
    have hyx : y.1 = x.1 := (hex.2.2.2 e he).2 ho_t hd_f y hy x hx hy_kw hkw
    rw [hyx] at cut
    have hxu : x.2.1.testBit e = x.1.testBit P[i] := by rw [← eidx]; exact (hxinv.2.2.2.2 i j hi hj).1
    rw [hxu]
    cases hs : sg (W x.1) <;> simp only [SignedPair, hs, ↓reduceIte, Bool.false_eq_true, bit_W, p, n] at cut <;> rw [cut.1] <;> rfl
  have f1 := forced e1 he1 hyes1.1
  have f2 := forced e2 he2 hown2
  rw [hyes1.2] at f1
  rw [huw2] at f2
  exact Bool.noConfusion (f1.symm.trans f2)
theorem hasTwoPairWI_mem {only : Nat} : ∀ {ws : List (Nat × Nat × Nat × Nat)},
    hasTwoPairWI only ws = true → ∃ x ∈ ws, hasTwoPair1 only x.2.1 x.2.2.2 = true
  | [], h => by cases h
  | x :: xs, h => by
    unfold hasTwoPairWI at h
    cases hc : !(Nat.beq (Nat.land (Nat.land only x.2.2.2) x.2.1) 0) && !(Nat.beq (Nat.land only x.2.2.2) (Nat.land (Nat.land only x.2.2.2) x.2.1))
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨y, hy, hit⟩ := hasTwoPairWI_mem h
      exact ⟨y, List.mem_cons_of_mem _ hy, hit⟩
    · exact ⟨x, List.mem_cons_self .., hc⟩
def lazyD (oR dR o0 kz kaM kbM : Nat) (ja jb : Bool) : Nat :=
  let d0 := Nat.lor dR (Nat.land oR kz)
  let o1 := bif ja then Nat.lor o0 kaM else o0
  let d1 := bif ja then Nat.lor d0 (Nat.land o0 kaM) else d0
  bif jb then Nat.lor d1 (Nat.land o1 kbM) else d1
theorem fastAuto_sound {u : Bool} {R : List Nat} {t : Tabs} {T k rlen o oR dR o0 a b z uz kz ua kaM ub kbM : Nat} {ja jb : Bool}
    {prefWs bsWs : List Nat} {prefWI bsWI kidWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T t)
    (nd : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup)
    (rlen_eq : rlen = (prefWs ++ bsWs).length)
    (hex : u = true → ExCov true t.mts t.xts o (lazyD oR dR o0 kz kaM kbM ja jb) kidWI)
    (hfin : ((kidWI.map Prod.fst).map W).toFinset = (kidW (prefWs ++ bsWs) a b z ja jb).toFinset)
    (hz_m : ∃ vz, (z, uz, vz, kz) ∈ kidWI)
    (ha_m : ja = true → ∃ va, (a, ua, va, kaM) ∈ kidWI)
    (hb_m : jb = true → ∃ vb, (b, ub, vb, kbM) ∈ kidWI)
    (hp_m : ∀ x ∈ prefWI, x ∈ kidWI)
    (hs_m : ∀ x ∈ bsWI, x ∈ kidWI)
    (h : fastAuto u k rlen o oR dR o0 kz uz ua kaM ub kbM ja jb prefWI bsWI = true) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b z ja jb).toFinset := by
  cases hu : u with
  | false => simp only [fastAuto, hu, Bool.not_false, Bool.true_or, ↓reduceIte] at h; cases h
  | true =>
    subst hu
    simp only [fastAuto, Bool.not_true, Bool.false_or] at h
    cases hlen_b : Nat.beq k (Nat.add rlen (Nat.add (bl ja) (bl jb)))
    · simp only [hlen_b, Bool.not_false, ↓reduceIte] at h; cases h
    · simp only [hlen_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hkeq : k = (prefWs ++ bsWs).length + (bl ja + bl jb) := by
        have e := Nat.eq_of_beq_eq_true hlen_b; rw [← rlen_eq]; exact e
      have hkid_len : (kidRaw (prefWs ++ bsWs) a b z ja jb).length = k + 1 := by
        cases ja <;> cases jb <;>
          simp only [kidRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons] at hkeq ⊢ <;> omega
      have hfin' : ((kidWI.map Prod.fst).map W).toFinset = ((kidRaw (prefWs ++ bsWs) a b z ja jb).map W).toFinset := by
        rw [hfin, kidRaw_fin]
      rw [← kidRaw_fin]
      have run1 : ∀ x ∈ kidWI, hasTwoPair1 (Nat.xor o (lazyD oR dR o0 kz kaM kbM ja jb)) x.2.1 x.2.2.2 = true →
          Impossible true (W T) k ((kidRaw (prefWs ++ bsWs) a b z ja jb).map W).toFinset :=
        fun x hx hit => hasTwoPair1_sound ht.2.2.2.1 ht.2.2.2.2 (hex rfl) hx (kidRaw_nd nd) hkid_len hfin' hit
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((hz | ⟨hja, ha⟩) | ⟨hjb, hb⟩) | hp) | hs
      · obtain ⟨vz, hzm⟩ := hz_m; exact run1 _ hzm hz
      · obtain ⟨va, ham⟩ := ha_m hja; exact run1 _ ham ha
      · obtain ⟨vb, hbm⟩ := hb_m hjb; exact run1 _ hbm hb
      · obtain ⟨x, hx, hit⟩ := hasTwoPairWI_mem hp; exact run1 x (hp_m x hx) hit
      · obtain ⟨x, hx, hit⟩ := hasTwoPairWI_mem hs; exact run1 x (hs_m x hx) hit
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o uz kz ua kaM ub kbM oR dR o0 oM : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs' : List Nat} {prefWI bsWI kidWI : List (Nat × Nat × Nat × Nat)} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length)
    (hmc : KMaskCov u t.mts t.xts oM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hex : u = true → ExCov true t.mts t.xts oM (lazyD oR dR o0 kz kaM kbM ja jb) kidWI)
    (hfinWI : u = true → ((kidWI.map Prod.fst).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hz_m : u = true → ∃ vz, (nb o a b, uz, vz, kz) ∈ kidWI)
    (ha_m : u = true → ja = true → ∃ va, (a, ua, va, kaM) ∈ kidWI)
    (hb_m : u = true → jb = true → ∃ vb, (b, ub, vb, kbM) ∈ kidWI)
    (hp_m : u = true → ∀ x ∈ prefWI, x ∈ kidWI)
    (hs_m : u = true → ∀ x ∈ bsWI, x ∈ kidWI)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      prefWs bsWs prefWI bsWI a b (nb o a b) uz kz ua kaM ub kbM oR dR o0 oM ja jb hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.beq oM (2 ^ (t.mts.length * t.xts.length) - 1)
  · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hc hmc.2
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hauto : fastAuto u k (s.length - 2) oM oR dR o0 kz uz ua kaM ub kbM ja jb prefWI bsWI with
    | true =>
      cases hu : u with
      | false => simp only [fastAuto, hu, Bool.not_false, Bool.true_or, ↓reduceIte] at hauto; cases hauto
      | true =>
        subst hu
        exact fastAuto_sound ht nk rlen_eq hex (hfinWI rfl) (hz_m rfl) (ha_m rfl) (hb_m rfl) (hp_m rfl) (hs_m rfl) hauto
    | false =>
      simp only [hauto, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hint_sound ht hn ho4 nk sub hi
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM o uz kz oR dR : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs' : List Nat} {prefWI bsWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_w : WInv u t.mts t.xts (a, ua, va, kaM)) (hb_w : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hfresh : W (nb o a b) ∉ s.map W)
    (hpWs : prefWs = prefWI.map Prod.fst) (hbWs : bsWs = bsWI.map Prod.fst)
    (hexR : ExCov u t.mts t.xts oR dR (prefWI ++ bsWI))
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hwz : u = true → ∃ vz, WInv true t.mts t.xts (nb o a b, uz, vz, kz))
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      a ua kaM b ub kbM (nb o a b) uz kz oR dR prefWs bsWs prefWI bsWI hs = some hs') :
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
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_w.2.2.2.1
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_w.2.2.2.1 hb_w.2.2.2.1 | exact Nat.xor_lt_two_pow ha_w.2.2.2.1 la | exact Nat.xor_lt_two_pow hb_w.2.2.2.1 la
    · exact ha_w.2.2.2.1
    · exact hb_w.2.2.2.1
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  have hkR : KMaskCov u t.mts t.xts oR (prefWs ++ bsWs) := by
    have h := exCov_kmCov hexR; rwa [List.map_append, ← hpWs, ← hbWs] at h
  have hka := kmCov_single ha_w
  have hkb := kmCov_single hb_w
  have hfstR : (prefWI ++ bsWI).map Prod.fst = prefWs ++ bsWs := by rw [List.map_append, hpWs, hbWs]
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  have mkFin : ∀ (ex : List (Nat × Nat × Nat × Nat)),
      (((prefWI ++ bsWI) ++ ex).map Prod.fst).map W = ((prefWs ++ bsWs) ++ ex.map Prod.fst).map W := by
    intro ex; rw [List.map_append, hfstR]
  have hblt0 : Nat.blt k (s.length - 2) = false := by
    rw [rlen_eq]; cases h0 : Nat.blt k (prefWs ++ bsWs).length
    · rfl
    · rw [Nat.blt_eq] at h0; omega
  unfold chkOpKill at hchk
  simp only [hblt0, Bool.false_eq_true, ↓reduceIte] at hchk
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkSignedM)
  set nx := toC16 next
  set o0 := Nat.lor oR kz
  have doFF : ∀ {hs0 hs1 : List Nat}, ja = false → jb = false →
      chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 o0 false false hs0 = some hs1 →
      Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b z ja jb).toFinset := by
    intro hs0 hs1 hja hjb hbr; subst hja hjb
    cases hu : u
    · subst hu
      exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false)
        (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
        (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
        (fun hh => Bool.noConfusion hh) hbr
    · subst hu
      obtain ⟨vz, hvz⟩ := hwz rfl
      let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
      exact chkBr_ok (kidWI := (prefWI ++ bsWI) ++ [zWI]) ht hn opk nk sub rlen_eq
        (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false)
        (fun _ => exCov_snoc hexR hvz)
        (fun _ => by rw [mkFin [zWI]]; exact kidW_append_fin (prefWs ++ bsWs) a b z false false)
        (fun _ => ⟨vz, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
        (fun _ hh => Bool.noConfusion hh) (fun _ hh => Bool.noConfusion hh)
        (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ hx))
        (fun _ x hx => List.mem_append_left _ (List.mem_append_right _ hx)) hbr
  cases hblt1 : Nat.blt k (Nat.add (s.length - 2) 1)
  · simp only [hblt1, Bool.false_eq_true, ↓reduceIte] at hchk
    set oA := Nat.lor o0 kaM
    cases h1 : (if Nat.blt k (Nat.add (s.length - 2) 2) = true then some hs
        else chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor oA kbM) true true hs) with
    | none => rw [h1] at hchk; cases hchk
    | some hs1 =>
      rw [h1] at hchk; dsimp only at hchk
      cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 oA true false hs1 with
      | none => rw [h2] at hchk; cases hchk
      | some hs2 =>
        rw [h2] at hchk; dsimp only at hchk
        cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor o0 kbM) false true hs2 with
        | none => rw [h3] at hchk; cases hchk
        | some hs3 =>
          rw [h3] at hchk; dsimp only at hchk
          cases ja <;> cases jb
          · exact doFF rfl rfl hchk
          · cases hu : u
            · subst hu
              exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z false true)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) h3
            · subst hu
              obtain ⟨vz, hvz⟩ := hwz rfl
              let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
              let bWI : Nat × Nat × Nat × Nat := (b, ub, vb, kbM)
              exact chkBr_ok (kidWI := ((prefWI ++ bsWI) ++ [zWI]) ++ [bWI]) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z false true)
                (fun _ => exCov_snoc (exCov_snoc hexR hvz) hb_w)
                (fun _ => by rw [List.append_assoc, mkFin ([zWI] ++ [bWI])]; exact kidW_append_fin (prefWs ++ bsWs) a b z false true)
                (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
                (fun _ hh => Bool.noConfusion hh)
                (fun _ _ => ⟨vb, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h3
          · cases hu : u
            · subst hu
              exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true false)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) h2
            · subst hu
              obtain ⟨vz, hvz⟩ := hwz rfl
              let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
              let aWI : Nat × Nat × Nat × Nat := (a, ua, va, kaM)
              exact chkBr_ok (kidWI := ((prefWI ++ bsWI) ++ [zWI]) ++ [aWI]) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true false)
                (fun _ => exCov_snoc (exCov_snoc hexR hvz) ha_w)
                (fun _ => by rw [List.append_assoc, mkFin ([zWI] ++ [aWI])]; exact kidW_append_fin (prefWs ++ bsWs) a b z true false)
                (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
                (fun _ _ => ⟨va, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
                (fun _ hh => Bool.noConfusion hh)
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h2
          · have hblt2 : Nat.blt k (Nat.add (s.length - 2) 2) = false := by
              rw [rlen_eq]; simp only [bl, Bool.cond_true] at hfit
              cases h2b : Nat.blt k (Nat.add (prefWs ++ bsWs).length 2)
              · rfl
              · rw [Nat.blt_eq] at h2b; change k < (prefWs ++ bsWs).length + 2 at h2b; omega
            simp only [hblt2, Bool.false_eq_true, ↓reduceIte] at h1
            cases hu : u
            · subst hu
              exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor (kmCov_lor hkR hkz) hka) hkb; rwa [List.append_assoc, List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true true)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) h1
            · subst hu
              obtain ⟨vz, hvz⟩ := hwz rfl
              let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
              let aWI : Nat × Nat × Nat × Nat := (a, ua, va, kaM)
              let bWI : Nat × Nat × Nat × Nat := (b, ub, vb, kbM)
              exact chkBr_ok (kidWI := (((prefWI ++ bsWI) ++ [zWI]) ++ [aWI]) ++ [bWI]) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor (kmCov_lor hkR hkz) hka) hkb; rwa [List.append_assoc, List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true true)
                (fun _ => exCov_snoc (exCov_snoc (exCov_snoc hexR hvz) ha_w) hb_w)
                (fun _ => by rw [List.append_assoc, List.append_assoc, mkFin ([zWI] ++ ([aWI] ++ [bWI]))]; exact kidW_append_fin (prefWs ++ bsWs) a b z true true)
                (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))⟩)
                (fun _ _ => ⟨va, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
                (fun _ _ => ⟨vb, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))) h1
  · simp only [hblt1, ↓reduceIte] at hchk
    rw [Nat.blt_eq, rlen_eq] at hblt1
    change k < (prefWs ++ bsWs).length + 1 at hblt1
    cases ja <;> cases jb
    · exact doFF rfl rfl hchk
    · simp only [bl, Bool.cond_false, Bool.cond_true] at hfit; omega
    · simp only [bl, Bool.cond_false, Bool.cond_true] at hfit; omega
    · simp only [bl, Bool.cond_true] at hfit; omega
theorem wInv_true_mk {P Q : List Nat} {z uz vz : Nat}
    (hz_lt : z < 2 ^ 64)
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    WInv true P Q (z, uz, vz, Nat.xor uz vz) := by
  refine ⟨hu_lt, hv_lt, Nat.xor_lt_two_pow hu_lt hv_lt, hz_lt, fun i j hi hj => ?_⟩
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  refine ⟨eu, by simp only [↓reduceIte]; exact ev, by simp only [↓reduceIte, tb_xor, eu, ev]⟩
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM oR dR o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat} {prefWI bsWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hpWs : prefWs = prefWI.map Prod.fst) (hbWs : bsWs = bsWI.map Prod.fst)
    (hexR : ExCov u t.mts t.xts oR dR (prefWI ++ bsWI))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM oR dR prefWs bsWs prefWI bsWI hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 uz kz hkz hwz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha hb hfresh hpWs hbWs hexR (uz := uz) (kz := kz) hkz hwz (hs := hs1) (hs' := hs2) hchk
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
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          a ua kaM b ub kbM (Nat.land a b) 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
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
          exact chk1 hs hs1 0 _ hkz (fun hh => Bool.noConfusion hh) hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out 0 _ hkz (fun hh => Bool.noConfusion hh) hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else
          let uz0 := Nat.land ua ub
          chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
            a ua kaM b ub kbM (Nat.land a b) uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else
            let uz1 := Nat.lor ua ub
            chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
              a ua kaM b ub kbM (Nat.lor a b) uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else
              let uz2 := Nat.sub ua (Nat.land ua ub)
              chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
                t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
                a ua kaM b ub kbM (Nat.xor a (Nat.land a b)) uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR prefWs bsWs prefWI bsWI hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.land ua ub).testBit (i * t.xts.length + j) = (nb 0 a b).testBit t.mts[i] ∧
                (Nat.land va vb).testBit (i * t.xts.length + j) = (nb 0 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [tb_land, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩
            have hw := wInv_true_mk (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) hbit
            exact chk1 hs hs1 (Nat.land ua ub) _ (kmCov_single hw) (fun _ => ⟨Nat.land va vb, hw⟩) hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.lor ua ub).testBit (i * t.xts.length + j) = (nb 1 a b).testBit t.mts[i] ∧
                (Nat.lor va vb).testBit (i * t.xts.length + j) = (nb 1 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [tb_lor, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩
            have hw := wInv_true_mk (Nat.or_lt_two_pow ha.2.2.2.1 hb.2.2.2.1) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) hbit
            exact chk1 hs1 hs2 (Nat.lor ua ub) _ (kmCov_single hw) (fun _ => ⟨Nat.lor va vb, hw⟩) hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.sub ua (Nat.land ua ub)).testBit (i * t.xts.length + j) = (nb 2 a b).testBit t.mts[i] ∧
                (Nat.sub va (Nat.land va vb)).testBit (i * t.xts.length + j) = (nb 2 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
            have hw := wInv_true_mk (Nat.xor_lt_two_pow ha.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) hbit
            exact chk1 hs2 hs3 (Nat.sub ua (Nat.land ua ub)) _ (kmCov_single hw) (fun _ => ⟨Nat.sub va (Nat.land va vb), hw⟩) hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.sub ub (Nat.land ub ua)).testBit (i * t.xts.length + j) = (nb 3 a b).testBit t.mts[i] ∧
                (Nat.sub vb (Nat.land vb va)).testBit (i * t.xts.length + j) = (nb 3 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
            have hw := wInv_true_mk (Nat.xor_lt_two_pow hb.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) hbit
            exact chk1 hs3 hs_out (Nat.sub ub (Nat.land ub ua)) _ (kmCov_single hw) (fun _ => ⟨Nat.sub vb (Nat.land vb va), hw⟩) hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat))
    (prefO prefD : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → prefWs = prefWI.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ExCov u P Q prefO prefD prefWI →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs prefWI ws wsWs (suffEx ws) prefO prefD hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
      ExCov u P Q oR dR (pWI ++ bWI) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffEx_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffEx tl with
      | nil => exact False.elim (suffEx_ne_nil tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffEx (hd :: tl) = (Nat.lor hd.2.2.2 sf.1, Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs := by
          unfold suffEx; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ExCov u P Q sf.1 sf.2 tl := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hexR := exCov_merge hexP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
            (Nat.lor prefO sf.1) (Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)) prefWs tlWs prefWI tl hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, prefWI, tl, Nat.lor prefO sf.1, Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1), hs, hs1, ?_, hpWs, htlWs, hexR, hpk_eq⟩
            rw [htlWs, List.map_cons]; exact List.perm_middle.symm
          · have hexP' := exCov_cons_comm hhd hexP
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) (hd :: prefWI) tl tlWs (suffEx tl)
                (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ :=
              ih tlWs (hd.1 :: prefWs) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons, hpWs]) htl hexP' hgo'' w hw
            refine ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat))
    (prefO prefD : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → prefWs = prefWI.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ExCov u P Q prefO prefD prefWI →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs prefWI ws wsWs (suffEx ws) prefO prefD hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
        ExCov u P Q oR dR (pWI ++ bWI) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
        ExCov u P Q oR dR (pWI ++ bWI) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffEx tl with
      | nil => exact False.elim (suffEx_ne_nil tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffEx (hd :: tl) = (Nat.lor hd.2.2.2 sf.1, Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs := by
          unfold suffEx; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs prefWI tl tlWs (sf :: sfs) prefO prefD hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs prefWI tl tlWs (suffEx tl) prefO prefD hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ := goBK_ok tl tlWs prefWs prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk y hy'
            refine Or.inl ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ := goBK_ok tl tlWs prefWs prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk x hx'
            refine Or.inr ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hexP' := exCov_cons_comm hhd hexP
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) (hd :: prefWI) tl tlWs (suffEx tl)
                (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons, hpWs]) htl hexP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ | ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩
            · exact Or.inl ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans hm, hp1, hb1, hex', hpk'⟩
            · exact Or.inr ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans hm, hp1, hb1, hex', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs = some hs_out) :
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
        s [] [] winfo s (suffEx winfo) 0 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] [] 0 0 hs hs_out hfst.symm rfl hwinfo (exCov_nil u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        pW = pWI.map Prod.fst → bW = bWI.map Prod.fst →
        ExCov u t.mts t.xts oR dR (pWI ++ bWI) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 oR dR pW bW pWI bWI hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb hp1 hp2 hperm hp1w hb1w hexR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hp1w hb1w hexR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hperm, hp1w, hb1w, hexR, hpk⟩ | ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hperm, hp1w, hb1w, hexR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hp1w hb1w hexR hpk hd (W_nb d a c) fits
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
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hp1w hb1w hexR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs with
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
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List SignedM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkSignedM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) := by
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
def onMap (m : Nat → Nat) (i : Nat) (f : Nat → Bool) : Bool :=
  (List.range 64).all (fun r => (xN i).testBit (m r % 64) == f r)
def axesOnMap (u : Bool) (m : Nat → Nat) (R' : List Nat) (i : Nat) : Bool :=
  onMap m i (fun _ => false) || onMap m i (fun _ => true) ||
  R'.any (fun j => onMap m i (fun r => (xN j).testBit r) ||
    (u && onMap m i (fun r => !((xN j).testBit r))))
def sliceMapChk (u : Bool) (m : Nat → Nat) (R : List Nat) (T : Nat) (R' : List Nat)
    (G d : Nat) (vs : List Nat) (flip : Bool) : Bool :=
  (!flip || u) && vs.all (fun v => R.contains v) && R.all (axesOnMap u m R') &&
  (List.range 64).all (fun r => d.testBit (m r % 64) && ((T.testBit (m r % 64) ^^ flip) == G.testBit r))
def mappedRow (m : Nat → Nat) (r : Row) : Row := ⟨m r.val % 64, Nat.mod_lt _ (by decide)⟩
theorem onMap_eq {m i g} (h : onMap m i g = true) :
    restrictRows (mappedRow m) (observe (W (xN i))) = fun r => g r.val := by
  funext r
  have e := List.all_eq_true.mp h r.val (List.mem_range.mpr r.isLt)
  change bit (mappedRow m r) (W (xN i)) = g r.val
  rw [bit_W]
  exact beq_iff_eq.mp e
theorem mapAvail {m i u R'} (h : axesOnMap u m R' i = true) :
    Available u ((rootsW R').map observe) (restrictRows (mappedRow m) (observe (W (xN i)))) := by
  simp only [axesOnMap, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨j,hj,hjv⟩
  · exact Or.inr (Or.inl ⟨false,onMap_eq h⟩)
  · exact Or.inr (Or.inl ⟨true,onMap_eq h⟩)
  · have hav : Available u ((rootsW R').map observe) (observe (W (xN j))) :=
      Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
    rcases hjv with pos | ⟨hu,neg⟩
    · have e : (fun r : Row => (xN j).testBit r.val) = observe (W (xN j)) := by
        funext r; exact (bit_W r _).symm
      rw [onMap_eq pos,e]; exact hav
    · have e : (fun r : Row => !((xN j).testBit r.val)) = inv (observe (W (xN j))) := by
        funext r; exact congrArg Bool.not (bit_W r _).symm
      rw [onMap_eq neg,e]; exact avail_inv hu hav
theorem mkMapSlice {u R T R' E' G d L vs flip} (m : Nat → Nat)
    (hB' : baseOK G R' E' = true) (hL : LowN u R' G L)
    (h : sliceMapChk u m R T R' G d vs flip = true) : SliceProp u R T (d,L,vs,flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceMapChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfu, hvs⟩, haxes⟩, hr⟩ := h
  let f := mappedRow m
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (m r.val % 64) := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact mapAvail (haxes i hi)
  refine ⟨⟨f,rootsW R',hdom,hav,?_,?_⟩,hvs⟩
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
def tieRow (vs : List Nat) (d j : Nat) (inv : Bool) (r : Nat) : Nat :=
  let w := rowOf vs 0 r
  Nat.lor w (if w.testBit j ^^ inv then 2^d else 0)
namespace Packed
abbrev BitStream := Nat × Nat × List Nat
def refill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1+63, ws)
def advance (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n,s.2.1-n,s.2.2)
def readHints (code : Nat → Nat × Nat) : Nat → Nat → BitStream → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | n+1, fresh, input, acc =>
    let s := refill input
    let a := code s.1
    let bits := s.1 >>> a.2
    if a.1 = 8192 then readHints code n fresh (advance s (a.2+13)) ((bits &&& 8191)::acc)
    else if a.1 = 8193 then readHints code n (fresh+1) (advance s a.2) (fresh::acc)
    else if a.1 = 8194 then readHints code n fresh (advance s (a.2+4)) (pushRep (acc.headD 0) ((bits &&& 15)+4) acc)
    else readHints code n fresh (advance s a.2) (a.1::acc)
def hints (code : Nat → Nat × Nat) (ops fresh : Nat) (data : List Nat) : List Nat :=
  readHints code ops fresh (0,0,data) []
def readState (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse,st)
  | n+1, st, acc =>
    let s := refill st
    let word := get16D words (s.1 &&& ((1 <<< width)-1))
    readState words width n (advance s width) (word::acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def readStates (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let used := maskWords roots s.1
    let p := readState words width ((s.1 >>> nw) &&& 15) (advance s (nw+4)) []
    mergeWords used p.1 :: readStates roots words width nw n p.2
def states (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  readStates roots words width roots.length n (0,0,data)
def readWords (palette : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let m := (1 <<< width)-1
    let p := get16D palette (s.1 &&& m)
    let q := get16D palette ((s.1 >>> width) &&& m)
    let t := refill (advance s (2*width))
    let r := get16D palette (t.1 &&& m)
    let v := get16D palette ((t.1 >>> width) &&& m)
    (p + (q <<< 16) + (r <<< 32) + (v <<< 48)) :: readWords palette width n (advance t (2*width))
def words (palette : List (List Nat)) (w n : Nat) (data : List Nat) : List Nat :=
  readWords palette w n (0,0,data)
def readCuts : Nat → BitStream → List (Nat × List (Nat × Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let v := s.1
    let j := v &&& 63
    let len := (v >>> 6) &&& 3
    let a := ((v >>> 8) &&& 3, (v >>> 10) &&& 7, (v >>> 13) &&& 7)
    let b := ((v >>> 16) &&& 3, (v >>> 18) &&& 7, (v >>> 21) &&& 7)
    (j, if len = 0 then [] else if len = 1 then [a] else [a,b]) :: readCuts n (advance s (8 + 8*len))
def readPairs : Nat → BitStream → List (Nat × Nat) × BitStream
  | 0, s => ([],s)
  | n+1, st =>
    let s := refill st
    let tail := readPairs n (advance s 12)
    ((s.1 &&& 63,(s.1 >>> 6) &&& 63)::tail.1,tail.2)
def readCores : Nat → BitStream → List (List (Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let t := readPairs (s.1 &&& 15) (advance s 4)
    t.1 :: readCores n t.2
end Packed
theorem weakenMapLower {u R T h l} (bound : l ≤ h) (proof : LowN u R T h) : LowN u R T l :=
  fun p b hr ha => Nat.le_trans bound (proof p b hr ha)

def wBank : List (List Nat) := [[0xff000000ff000000,0xc0c0c0c0c0c0c0c0,0xffff0000,0xe0e0e0e0e0e0e0e0,0xff000000ff0000,0x5500550055005500,0xcccccc00cccccc,0xcccc0000cccc0000,0xffff000000000000,0x4444444444444444,0xf0f00000f0f00000,0x5555000055550000,0x5050505050505050,0xcc00cc00cc00cc,0xcc00cc00cc00cc00,0x5500000055000000],[0xf000f000f000f000,0xc0c0c0c0c0c0c0c,0x3f3f00003f3f0000,0xeeeeeeeeeeeeeeee,0xfff0f0f0fff0f0f0,0xf0f0f000f0f0f0,0x3333000033330000,0xf0f00000f0f0,0xf0f00000f0f0000,0xffffffffc0c0c0c0,0xaaffaaaaaaffaaaa,0xfff0fff0fff0fff0,0xaaeeeeeeaaeeeeee,0x3030303030303030,0xc0c0f0f0c0c0f0f0,0x3f3f3f3f00000000],[0xff000f00ff000f00,0xffaaaaaaffaaaaaa,0xff003300ff003300,0xaaaaeeeeaaaaeeee,0xf000f000f000f0,0xcc000000cc000000,0xff330000ff330000,0xcccc0000cccc,0xff00ff0000000000,0xff00aa00ff00aa00,0xffffffffe0e0e0e0,0xff00ff00000000,0xff000000ff00,0xffffc0c0ffffc0c0,0xcccccccc00000000,0xffffaaaaffffaaaa],[0x3f003f003f003f00,0xf000f000f000f00,0xffccccccffcccccc,0xf00ff000f00ff00,0xc0ccccc0c0ccccc,0xeaeaeaeaeaeaeaea,0xf0000000f0000000,0x8888888888888888,0x4040404040404040,0xffaaffaaffaaffaa,0x1f1f00001f1f0000,0xf3f3f0f0f3f3f0f0,0xaaeeaaeeaaeeaaee,0x3300330033003300,0xfcfcfcfcfcfcfcfc,0xc0c00000c0c00000],[0xffffc0c0c0c0c0c0,0xf3f30000f3f30000,0xf0fff0f0f0fff0f0,0xc000c000c000c000,0x33330000ffff0000,0xc0ccc0c0c0ccc0c0,0xf0f03030f0f03030,0xc0c0ccccc0c0cccc,0xffccffccffccffcc,0xcc00cccccc00cccc,0xf0f0f0f000000000,0xf0f0f0f00000000,0xa0a0a0a0a0a0a0a0,0xfffff0f0fffff0f0,0xc0cc00ccc0cc00cc,0xaa00aa00aa00aa00],[0x5050000050500000,0xfafaaaaafafaaaaa,0xfffff0f0f0f0f0f0,0xa0a0a0a0a0a0a0a,0xc0f0c0f0c0f0c0f0,0x1f001f001f001f00,0xaa00ff00aa00ff00,0xf0303030f0303030,0xff00000000000000,0xffffff00000000,0x4444000044440000,0xffe0e0e0ffe0e0e0,0xccccc0c0c0c0c0c0,0xc0ccc0ccc0c0c0c0,0xffccffcc00000000,0xf0fcf0fcf0fcf0fc],[0xcc00cccccccccc,0x3333333300000000,0xf0f0f0f0f0f0,0xccc0ccc0ccc0ccc,0xccc0ccc0ccc0ccc0,0x40cc40cc40cc40cc,0xc0c0c0c0ffffc0c0,0xaaff0000aaff0000,0xcccccccccccccc,0x33ff000033ff0000,0xfff00000fff0000,0xc0f0f0f0c0f0f0f0,0xccccc0c0ccccc0c0,0xffc0c0c0ffc0c0c0,0xc0ccc0ccc0ccc0cc,0xbbbb0000bbbb0000],[0x330000ffff0000,0xffff0000c0c00000,0x5500110055001100,0xaf00af00af00af00,0xc0c00000ffff0000,0xf0fcfcfcf0fcfcfc,0xff0000ffff0000,0xf0f0000ffff0000,0xcccccccccccc,0x2a2a2a2a2a2a2a2a,0xaaa0aaa0aaa0aaa,0xaaa0aaa0aaa0aaa0,0x7700770077007700,0x5000500050005000,0xcf00cf00cf00cf00,0x30f030f030f030f0],[0xb0b0b0b0b0b0b0b0,0x5f5f00005f5f0000,0xffaa0000ffaa0000,0xfff00000fff00000,0xaaaaffaaaaaaffaa,0xe0ece0ece0ece0ec,0xffff0000e0e00000,0xe0e00000e0e00000,0x3f3300003f3f0000,0x1f1f1f1f00000000,0xf0f0a0a0f0f0a0a0,0x3f0000003f000000,0x3c3c3c3c3c3c3c3c,0xc0ffc0c0c0ffc0c0,0xaa222222aa222222,0xc0c0c0ccccccccc],[0xf0fff0fff0f0f0f0,0xff00cc00ff00cc00,0xff000000ffff0000,0xaa00aaaaaa00aaaa,0xff00ff00ff00ff0,0xaa00aa00aa00aa,0xee00ee00ee00ee00,0xbbaabbaabbaabbaa,0x1010101010101010,0x4c4c4c4c4c4c4c4c,0xaafafafaaafafafa,0xccc0cc00ccc0cc,0xc8c8c8c8c8c8c8c8,0x5544554455445544,0xf0c0f0c0f0c0f0c,0xffcc0000ffcc0000],[0xffffccccffffcccc,0xa0a0f0f0a0a0f0f0,0xff00c000c000c000,0x3f3300003f330000,0xc0ccccccc0c0c0c0,0xeeeeee00eeeeee,0x5050101050501010,0xaaaaeaeaaaaaeaea,0xff003f00ff003f00,0xccff0000ccff0000,0xffffffffc0c0f0f0,0xff0f0f0f00000000,0xbb00bb00bb00bb00,0xcccc00cccccc00cc,0xbbbbaaaabbbbaaaa,0xeeaaeeaaeeaaeeaa],[0xffc0ffc0ffc0ffc0,0x3f3fffff00000000,0xc0c00000c0c0,0xf000f0f0f000f0f0,0xc0c00000c0c0000,0xbabababababababa,0x3300000033000000,0xaa22aa22aa22aa22,0xa0aaa0aaa0aaa0aa,0xf300f300f300f300,0xf8f8f8f8f8f8f8f8,0xf0fff000f0fff0,0x5555444455554444,0xfafafafafafafafa,0xffffff00ffffff00,0xf0000000f000000],[0x40cccccc40cccccc,0xffccffcc0000ffcc,0xffcccccc00000000,0xcc44cc00cc44cc,0xff00c000ff00c000,0x3f3f000000000000,0xaaa0a0a0aaa0a0a0,0x3f3f0f0f00000000,0xf0f0f0f0f0f0f0,0xf0c0c0c0f0c0c0c0,0xccc0c0c0ccc0c0c0,0x4400440044004400,0xfcfc0000fcfc0000,0xcccc0000ffff0000,0xcccc0c0ccccc0c0c,0x8c8c8c8c8c8c8c8c],[0xafaf0000afaf0000,0xcc88cc88cc88cc88,0x88cc88cc88cc88cc,0xa0f0a0f0a0f0a0f0,0xcfcf0000cfcf0000,0xffffaaaaaaaaaaaa,0x30303030f0f0f0f0,0xfcfcfcfcf0f0f0f0,0xc0c0c0c0cccccccc,0xcc00ff00cc00ff00,0xfaaafaaafaaafaaa,0xccccccc0ccccccc,0xfcfcccccfcfccccc,0xf000f0f0f0f0f0,0x2a222a222a222a22,0xa000a000a000a00],[0xf0faf0faf0faf0fa,0xfcccfcccfcccfccc,0xcc0ccc0ccc0ccc0c,0x44cc44cc44cc44cc,0xc0c0ffc0c0c0ffc0,0x5454545454545454,0xaeaeaeaeaeaeaeae,0xaeeeaeeeaeeeaeee,0xafaaafaaafaaafaa,0xaaaafafaaaaafafa,0xe0ec0000e0ec0000,0xe0ec00cce0ec00cc,0xc0ccccccc0cccccc,0xe0ececece0ececec,0xe0ff0000e0ff0000,0x1f00ff001f00ff00],[0x1f0000001f000000,0xeee0e0e0eee0e0e0,0xeaeeeaeeeaeeeaee,0xaae0e0e0aae0e0e0,0xffffc0ccffffc0c0,0xe0eeeee0e0eeeee,0x44cc00cc44cc00cc,0xffffe0e0e0e0e0e0,0xe0e0e0e0ffffe0e0,0xbfbf0000bfbf0000,0x44ff000044ff0000,0x50ff000050ff0000,0xff505050ff505050,0xff33aa22ff33aa22,0xfff0aaa0fff0aaa0,0xaeaeeeeeaeaeeeee],[0x3fff00003fff0000,0xc0ff0000c0ff0000,0xff00c000ff00c0,0x3f3f0000,0xf3f3c0c0f3f3c0c0,0xaaeaeaeaaaeaeaea,0x5550505055505050,0x5510101055101010,0xffaaffeeffaaffee,0xaaeeeaeeaaeeeaee,0x33cccccc33cccccc,0xfff0f000f0f0f0,0xff00cc00cc00cc00,0xe000e000e000e000,0xee000000ee000000,0x4400000044000000],[0x44444400444444,0x5000000050000000,0x4040505040405050,0x50505000505050,0x88cccccc88cccccc,0xa0f0f0f0a0f0f0f0,0xeeeeaaaaeeeeaaaa,0x5500050055000500,0xcccc8888cccc8888,0xff00aa00ff00aa,0xcc008800cc008800,0xf000a000f000a000,0xf050f000f050f0,0x5f000f005f000f00,0x5511000055110000,0x3fff3fff00000000],[0xc0000000c0000000,0xf0f0fcfcf0f0fcfc,0xff00ffccff00ffcc,0xffff333300000000,0x3f3f30303f3f3030,0xff00f000ff00f0,0xfffff0f000000000,0xffff0f0f00000000,0xc0c0c000c0c0c0,0xcccccc00cccccc00,0xffffff0000000000,0xffff00ff00000000,0xc0c0c0c0c0c0,0xcccc0000cccccccc,0xff00ffffff00ff00,0xff000000ff00ff00],[0xc0cfcfc0c0cfcfc,0xfcfcfc00fcfcfc,0xff0c0c0cff0c0c0c,0xcf000000cf000000,0xff303030ff303030,0xeeaaaaaaeeaaaaaa,0x30f0f0f030f0f0f0,0xcc000c00cc000c00,0xf000c000f000c000,0xf0003000f0003000,0xf00cf000f00cf00,0xffaabbaaffaabbaa,0xf0c0f000f0c0f0,0xeaeafafaeaeafafa,0xc000f000c000f000,0x3f000f003f000f00],[0xf3f3f3f3f0f0f0f0,0xc0c0c0c0f0f0f0f0,0xfaaaaaaafaaaaaaa,0x3030000030300000,0xf0ff0f00f0ff0f0,0xffaaafaaffaaafaa,0xf0f00000ffff0000,0xcc888888cc888888,0xf0a0a0a0f0a0a0a0,0xcc0c0c0ccc0c0c0c,0xffffffff00f0f0f0,0xcc00cc00cccccccc,0xffffcccccccccccc,0xffff00000000,0xaa00aa00aa00aa0,0xfaf0faf0faf0faf0],[0x3330333033303330,0xf500f500f500f500,0x2222222222222222,0xf800f800f800f800,0x8800880088008800,0x8ccc8ccc8ccc8ccc,0xfcfc00fcfcfc00fc,0xfc00fc00fc00fc00,0x3232323232323232,0xffaa0000ffaa,0xfcf0fcf0fcf0fcf0,0xf0c0f0c0f0c0f0c0,0xffcc0000ffcc,0xffff00ccffff00cc,0xfff00000fff0,0xaafaaafaaafaaafa],[0xffff00f0ffff00f0,0xff0f0000ff0f0000,0xcfcccfcccfcccfcc,0xff00fff0ff00fff0,0xaaaa00aaaaaa00aa,0x5f0000005f000000,0xffa0a0a0ffa0a0a0,0xc800c800c800c800,0xfafafa00fafafa,0x5f005f005f005f00,0xfa00fa00fa00fa00,0xfafa0000fafa0000,0xf5f50000f5f50000,0x55ff000055ff0000,0xf0ff0000f0ff0000,0xaaaaaa00aaaaaa],[0xaaaa0000aaaa0000,0xc0cc0000c0cc0000,0x55ff00ff40e000e0,0x55ff000040e00000,0xeaeeeeeeeaeeeeee,0xff000000ff3f0000,0xffffccccffffc0c0,0xecececece0e0e0e0,0xe0e00000ffff0000,0xffff404040404040,0x40404040ffff4040,0xfb00bb00fb00bb00,0x40f0f0f040f0f0f0,0xaf00efccaf00efcc,0xa0f0a0f0ffffa0f0,0xc0c08080ffffaaaa],[0xff0faf0f00000000,0xcc44cccccccccc,0xffffc000c000c000,0xc000c000ffffc000,0x3f3fc0c03f3fc0c0,0x3f3fffff0000c0c0,0xffff3f3fc0c00000,0xffccffccc0c0c0c0,0x3f3fffff0000cccc,0x3f3fffff0000f0f0,0xfffff3f3c0c0c0c0,0x3f3030303f303030,0xffc0c0c0c0c0c0c0,0xffffffc0c0c0c0c0,0xffffc0ffc0c0c0c0,0xff00c000c000c0],[0xf0fc3030f0fc3030,0xffffc0f0c0f0c0f0,0xc0f0c0f0ffffc0f0,0xaf00ef00af00ef00,0xff0f3f0f00000000,0xf0ff3033f0f03030,0xfffff0f0c0c0f0f0,0xc0c0f0f0fffff0f0,0x3c3ccccc3c3ccccc,0xccc0cccccccccc,0xffffffffc0f0f0f0,0x3f0f0f0f00000000,0xfffff0f000f0f0f0,0xf0f0f0fffff0f0,0xc0c0c0c0c0c0c0,0xe0e0eeeee0e0eeee],[0x4000400040004000,0xbf00bf00bf00bf00,0x4040000040400000,0xffffffff40404040,0xbfbfbfbf00000000,0x4f4f00004f4f0000,0x40f040f040f040f0,0xb0b0f0f0b0b0f0f0,0xbb00ff00bb00ff00,0xff00bb00ff00bb00,0x4040f0f04040f0f0,0x404444404044444,0x4444040444440404,0xff444444ff444444,0xbb000000bb000000,0x4444004444440044],[0x7373000073730000,0x8c8ccccc8c8ccccc,0xaf00ff00af00ff00,0xff00af00ff00af00,0x4040cccc4040cccc,0x4050405040504050,0x5050404050504040,0xaf000000af000000,0x5050005050500050,0x3f2a3f2a3f2a3f2a,0xcc880000cc880000,0xffaa3322ffaa3322,0xf0affaa0f0affaa,0xffaa0f0affaa0f0a,0x44cccc0044cccc,0x7733000077330000],[0x5f0f00005f0f0000,0x1500150015001500,0x500550005005500,0xc0c08080c0c08080,0x3f3f2a2a3f3f2a2a,0xf3f3a2a2f3f3a2a2,0x33332222ffffaaaa,0xc0c4c4c0c0c4c4c,0xf005f000f005f00,0xf0f0a0affffaaaa,0xf0f0a0a0ffffaaaa,0xfff0faf0fff0faf0,0xff00aa0000000000,0xff55ff00000000,0xff00aaffffaaaa,0xff00aa00ffffaaaa],[0xe0e0f0f0e0e0f0f0,0x7070303070703030,0x7700330077003300,0x4c4c0c0c4c4c0c0c,0x50f000f050f000f0,0x1515000015150000,0x4545000045450000,0x5544000055440000,0x4455000044550000,0xea00ea00ea00ea00,0xeaea0000eaea0000,0xeaaaeaaaeaaaeaaa,0xffffffffc000c000,0xffc00000ffc00000,0xbfaabfaabfaabfaa,0xeaeaaaaaeaeaaaaa],[0x3f00ff003f00ff00,0xffffffffc0c00000,0xffffc0c000000000,0xffff3f3f00000000,0xbfbfaaaabfbfaaaa,0xc000ff00c000ff00,0x3f0c3f0c3f0c3f0c,0xf3f3f3f3c0c0c0c0,0x3f3f3f003f3f3f00,0xc0c000c0c0c000c0,0xc000c0c0c000c0c0,0xffc0ffc0c0c0c0c0,0xc000c0c0c0c0c0,0xc0ffc0ffc0c0c0c0,0xc0c0ffffc0c0c0c0,0xc0c00000c0c0c0c0],[0xff000c00ff000c00,0xc0c0c000c0c0c,0xc0cff0c0c0cff0c,0xe0a0e0a0e0a0e0a0,0xeeaa0000eeaa0000,0xcf0f0000cf0f0000,0xaaaaeeaaaaaaeeaa,0xc000f0f0c000f0f0,0xc00cc000c00cc00,0xf0f30000f0f30000,0xf0cffcc0f0cffcc,0xccffcc00ccffcc,0xffffaaeeffffaaee,0xf0fc0000f0fc0000,0xffbbaaaaffbbaaaa,0xf0fc00ccf0fc00cc],[0xccf0fc00ccf0fc,0xeafaeafaeafaeafa,0xc0f00000c0f00000,0x3f0f00003f0f0000,0xffffffffc0f0c0f0,0x3f0f3f0f00000000,0xf3f03300f3f03300,0x3f0f33003f0f3300,0xe0e0a0a0e0e0a0a0,0xee00aa00ee00aa00,0xbabafafababafafa,0xcf000f00cf000f00,0xaaeeaaaaaaeeaaaa,0xf0fcf0f0f0fcf0f0,0xbbaaffaabbaaffaa,0xc0f000f0c0f000f0],[0xccc00000ccc00000,0xc0c0000cccc0000,0xc0c00000cccc0000,0xcc0000cccc0000,0xcc000000cccc0000,0xfafaeaeafafaeaea,0xf003f000f003f00,0xfafababafafababa,0xfff0ff30fff0ff30,0xfff0f3f0fff0f3f0,0xff00330000000000,0xffccff00000000,0xfff03330fff03330,0xf0f0fcfc0000cccc,0xf0fcfcf0000cccc,0xff00ffcc0000cccc],[0xffccff0000cccc,0xfcfc0000f0f00000,0x30300000f0f00000,0xc0c0f0f00000f0f0,0xfcfcccccf0f00000,0xccccfcfc0000f0f0,0xffccccccff000000,0x33000000ff000000,0xf3f30000f0f00000,0xc0c00000f0f00000,0xf3f33333f0f00000,0xff333333ff000000,0xcc000000ff000000,0xc888c888c888c888,0xfaaa0000faaa0000,0xf3330000f3330000],[0xc000ccccc000cccc,0xccccc000ccccc,0xc8c88888c8c88888,0xfa00aa00fa00aa00,0xf3003300f3003300,0xafaaffaaafaaffaa,0xcfccffcccfccffcc,0xfcfccccccccccccc,0xc0ccccccccccccc,0xfff0ff00f0f00000,0xf00000f0f00000,0xf0ff00fff0f00000,0x4444404044444040,0xcc00c000cc00c000,0xff000f0000000000,0xfff0ff00000000],[0xff00fff00000f0f0,0xfff0ff0000f0f0,0xffffffffc0c0cccc,0x3f3f333300000000,0xc0c0cccc0000cccc,0xfff0f0f0ff000000,0xf000000ff000000,0xc0ccccc0000cccc,0xff0f0f0fff000000,0xffff00ffff000000,0x5544444455444444,0xf0c0c0c0f0c0c0c,0xbbaaaaaabbaaaaaa,0x3330303033303030,0xffcccccccccccccc,0xcc000000cccccccc],[0xf0fffffff0f0f0f0,0xf0000000f0f0f0f0,0xffff0000ff000000,0xc0c0c0ccc0c0c0cc,0xfafaaafafafaaafa,0xc0ccc0c0c0ccc0c,0xc0f0c0c0c0f0c0c0,0x3033303030333030,0xcc00cccc0000cccc,0xf000f0f00000f0f0,0xf0ff0000f0f00000,0xcccccc0000cccc,0xf0f0c0c0c0c0c0c0,0x3333303030303030,0xc0c0ccccc0c0c0c0,0xeeee0000eeee0000],[0x444400004444,0x505000005050,0x550000005500,0x1111000011110000,0x8888cccc8888cccc,0x55000000550000,0xc0c0c0c000000000,0xffff0c0cffff0c0c,0xcc000000cc00,0xfcfcf0f0fcfcf0f0,0x3030f0f03030f0f0,0xcc000000cc0000,0x3300ff003300ff00,0xcccc000000000000,0xf0f0c0c0f0f0c0c0,0xf0f0c0c0f0f0c0c],[0xff00cc00ff00cc,0xffffcccc00000000,0x3000300030003000,0xf0000000f000,0xfff0ff00fff0ff00,0xf0f0000000000000,0xf0fffff00000000,0x3333303033333030,0xcfcfcccccfcfcccc,0x5555550055555500,0xf0f0f000f0f0f00,0xf0f000f0f0f000f0,0xccffccccccffcccc,0xf0f0fffff0f0f0f0,0xf0f00000f0f0f0f0]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[(n0_T,[])],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 1 3 2 2 4 (mkRep 2 2) (2^(2*2)-1) n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := Packed.states n0_I wBank 10 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x1818181818181818
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[(n1_T,[])],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [8,0x10]
def n1_QM : List Nat := [1,2,4,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 1 63 2 6 64 (mkRep 6 2) (2^(2*6)-1) n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d4_0 := Packed.states n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l4_0 : LevelN true n1_T 4 n1_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 0 []) n1_cfg (LevelN_nil true n1_T 3) rfl rfl (by decide +kernel)
def n1_d4 : List (List Nat) := n1_d4_0
theorem n1_l4 : LevelN true n1_T 4 n1_d4 := n1_l4_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 5 := lowSearch n1_B n1_l4 (by decide +kernel)

def n2_T : Nat := 0x1a1a1a1a1a1a1a1a
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[(n2_T,[])],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,0x10]
def n2_QM : List Nat := [1,4,0x20,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 1 31 3 5 32 (mkRep 5 3) (2^(3*5)-1) n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := Packed.states n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 0 []) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n4_T : Nat := 0x2c2c2c2c2c2c2c2c
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[(n4_T,[])],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [4,8,0x20]
def n4_QM : List Nat := [1,2,0x10,0x40,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 1 31 3 5 32 (mkRep 5 3) (2^(3*5)-1) n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d3_0 := Packed.states n4_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 0 []) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 := lowSearch n4_B n4_l3 (by decide +kernel)

def n7_T : Nat := 0x6a6a6a6a6a6a6a6a
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n7_B n0_B n0_L (by decide +kernel)
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[(n7_T,[])],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,8,0x20,0x40]
def n7_QM : List Nat := [1,4,0x10,0x80]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 2 15 4 4 16 (mkRep 4 4) (2^(4*4)-1) n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d3_0 := Packed.states n7_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 1 [0]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 := lowSearch n7_B n7_l3 (by decide +kernel)

def n8_T : Nat := 0x6e6e6e6e6e6e6e6e
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[(n8_T,[])],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,4,8,0x20,0x40]
def n8_QM : List Nat := [1,0x10,0x80]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 1 7 5 3 8 (mkRep 3 5) (2^(5*3)-1) n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n8_d3_0 := Packed.states n8_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 := lowSearch n8_B n8_l3 (by decide +kernel)

def n11_T : Nat := 0x9898989898989898
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[(n11_T,[])],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [8,0x10,0x80]
def n11_QM : List Nat := [1,2,4,0x20,0x40]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 1 31 3 5 32 (mkRep 5 3) (2^(3*5)-1) n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n11_d3_0 := Packed.states n11_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 0 []) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 := lowSearch n11_B n11_l3 (by decide +kernel)

def n12_T : Nat := 0x9a9a9a9a9a9a9a9a
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
set_option maxHeartbeats 0 in
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n12_B n0_B n0_L (by decide +kernel)
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[(n12_T,[])],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,8,0x10,0x80]
def n12_QM : List Nat := [1,4,0x20,0x40]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 2 15 4 4 16 (mkRep 4 4) (2^(4*4)-1) n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n12_d3_0 := Packed.states n12_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 1 [0]) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 := lowSearch n12_B n12_l3 (by decide +kernel)

def n14_T : Nat := 0xbcbcbcbcbcbcbcbc
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[(n14_T,[])],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,8,0x10,0x20,0x80]
def n14_QM : List Nat := [1,2,0x40]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 1 7 5 3 8 (mkRep 3 5) (2^(5*3)-1) n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n14_d3_0 := Packed.states n14_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 0 []) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 := lowSearch n14_B n14_l3 (by decide +kernel)

def n15_T : Nat := 0xbebebebebebebebe
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[(n15_T,[])],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,0x10,0x20,0x80]
def n15_QM : List Nat := [1,0x40]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 1 3 6 2 4 (mkRep 2 6) (2^(6*2)-1) n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n15_d3_0 := Packed.states n15_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 0 []) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 := lowSearch n15_B n15_l3 (by decide +kernel)

def n16_T : Nat := 0xe8e8e8e8e8e8e8e8
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[(n16_T,[])],[[],[0],[0,1],[1],[1,0],[0,1,0]],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [8,0x20,0x40,0x80]
def n16_QM : List Nat := [1,2,4,0x10]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 1 15 4 4 16 (mkRep 4 4) (2^(4*4)-1) n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n16_d3_0 := Packed.states n16_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 0 []) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 := lowSearch n16_B n16_l3 (by decide +kernel)

def n20_T : Nat := 0x280028002800280
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n20_B n1_B n1_L (by decide +kernel)
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[(n20_T,[])],[[],[1]],[7,9],[0,1,2,3,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [0x80,0x200]
def n20_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 2 16383 2 14 16384 (mkRep 14 2) (2^(2*14)-1) n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n20_d5_0 := Packed.states n20_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5_0 : LevelN true n20_T 5 n20_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 2 [0x3e0]) n20_cfg (LevelN_nil true n20_T 4) rfl rfl (by decide +kernel)
def n20_d5 : List (List Nat) := n20_d5_0
theorem n20_l5 : LevelN true n20_T 5 n20_d5 := n20_l5_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 6 := lowSearch n20_B n20_l5 (by decide +kernel)

def n25_T : Nat := 0x2ca02ca02ca02ca
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[(n25_T,[])],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,8,0x40,0x80,0x200]
def n25_QM : List Nat := [1,4,0x10,0x20,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 1 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n25_d4_0 := Packed.states n25_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 0 []) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 := lowSearch n25_B n25_l4 (by decide +kernel)

def n29_T : Nat := 0x788078807880788
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[3,0,1],false)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n29_B n7_B n7_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[(n29_T,[])],[[],[0]],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [8,0x80,0x100,0x200,0x400]
def n29_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x800,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 1 2 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[0]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n29_d4_0 := Packed.states n29_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 1 [0]) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 := lowSearch n29_B n29_l4 (by decide +kernel)

def n31_T : Nat := 0x8b808b808b808b8
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[(n31_T,[])],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [8,0x10,0x20,0x80,0x800]
def n31_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 1 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[0]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n31_d4_0 := Packed.states n31_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 0 []) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 := lowSearch n31_B n31_l4 (by decide +kernel)

def n32_T : Nat := 0x8e008e008e008e0
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := [(0x8888888888888888,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 3) n32_B n0_B n0_L (by decide +kernel)
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[(n32_T,[])],[[],[0]],[5,6,7,11],[0,1,2,3,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t := mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [0x20,0x40,0x80,0x800]
def n32_QM : List Nat := [1,2,4,8,0x10,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 1 2 4095 4 12 4096 (mkRep 12 4) (2^(4*12)-1) n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_P : List (List Nat) := [[0,5,12,10,4,22,24,7,11,13,31,17,6,9,14,32],[2,3,23,8,26,27,33,37,18,20,25,30,15,16,19,40],[34,35,36,41,39,45,52,56,21,57,58,50,54,28,29,67],[42,47,65,66,43,48,51,55,38,44,75]]
def n32_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n32_d2_0 := Packed.states n32_I wBank 10 2 [0x37824225382422]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2_0 : LevelN true n32_T 2 n32_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n32_P 0 []) n32_cfg (LevelN_nil true n32_T 1) rfl rfl (by decide +kernel)
def n32_d2 : List (List Nat) := n32_d2_0
theorem n32_l2 : LevelN true n32_T 2 n32_d2 := n32_l2_0
def n32_x2 := toC16 n32_d2
set_option maxHeartbeats 0 in
theorem n32_len2 : 2 = n32_d2.length := by decide +kernel
def n32_d3_0 := Packed.states n32_I wBank 10 20 [0x231e4242a06c792a,0x6e4c6f8484618048,0x908cb709098102,0xf412150c63d161c,0x260c4242306c7a2a,0x584a0d9282e080f6,0x108c7b09098641ec,0x121192818919281,0xde1e2e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 := levelStep_fast (nl := 2) (nx := n32_x2) (decHints n32_P 4 [0x6b145b]) n32_cfg n32_l2 n32_len2 rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxHeartbeats 0 in
theorem n32_len3 : 20 = n32_d3.length := by decide +kernel
def n32_d4_0 := Packed.states n32_I wBank 10 37 [0x13c4c2e0c07c791e,0x3e26048560d89856,0x2c53254b8b91f37c,0x78f8a61215836299,0x4f0909c1013c9d4,0x204a939c03e5b8f,0x2e384102d0909527,0x2012158f43c080f4,0x447c100c49c241f0,0x40d820560d8204e1,0x5502d1ec781b1ecb,0xd862560d8484e0d,0x310909c1b1f0407c,0x7862121186212158,0xb81]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 := levelStep_fast (nl := 20) (nx := n32_x3) (decHints n32_P 47 [0xb71b11167b546b5b,0x20c33832b8bab9b8,0x90b2c1ca83bbb91e,0x3cdb1c3b22cb0b0b,0xeb8c4cfbeb1]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxHeartbeats 0 in
theorem n32_len4 : 37 = n32_d4.length := by decide +kernel
def n32_d5_0 := Packed.states n32_I wBank 10 8 [0x47c4f1f14c7c4c1f,0x483e0d8f8203e4a,0x311f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_0 : LevelN true n32_T 5 n32_d5_0 := levelStep_fast (nl := 37) (nx := n32_x4) (decHints n32_P 92 [0x832bac71b144c9c0,0xb0b2b2cbc03b9472,0xec03c0b9dceb0ccd,0xab9bfb67b51d0dfc,0xd6d5d04d3d2d3165,0xbfb4baab9b00c8d7,0xb3b81b5cabb5a7b4,0xb7c6ca5cdbdad9dd,0x6bb65c4bfdeddd7c,0xcb7c6c4b]) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_d5 : List (List Nat) := n32_d5_0
theorem n32_l5 : LevelN true n32_T 5 n32_d5 := n32_l5_0
def n32_x5 := toC16 n32_d5
set_option maxHeartbeats 0 in
theorem n32_len5 : 8 = n32_d5.length := by decide +kernel
def n32_d6_0 := Packed.states n32_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_0 : LevelN true n32_T 6 n32_d6_0 := levelStep_fast (nl := 8) (nx := n32_x5) (decHints n32_P 22 [0x803010406b05b1e0,0x2b8b71b09020]) n32_cfg n32_l5 n32_len5 rfl (by decide +kernel)
def n32_d6 : List (List Nat) := n32_d6_0
theorem n32_l6 : LevelN true n32_T 6 n32_d6 := n32_l6_0
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 7 := lowSearch n32_B n32_l6 (by decide +kernel)

def n33_T : Nat := 0x8e808e808e808e8
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n33_B n16_B n16_L (by decide +kernel)
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[(n33_T,[])],[[],[0]],[3,5,6,7,11],[0,1,2,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t := mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [8,0x20,0x40,0x80,0x800]
def n33_QM : List Nat := [1,2,4,0x10,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 1 2 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_P : List (List Nat) := [[0,3,4,2,5,6,7]]
def n33_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n33_d2_0 := Packed.states n33_I wBank 10 1 [0x1e42422]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l2_0 : LevelN true n33_T 2 n33_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n33_P 0 []) n33_cfg (LevelN_nil true n33_T 1) rfl rfl (by decide +kernel)
def n33_d2 : List (List Nat) := n33_d2_0
theorem n33_l2 : LevelN true n33_T 2 n33_d2 := n33_l2_0
def n33_x2 := toC16 n33_d2
set_option maxHeartbeats 0 in
theorem n33_len2 : 1 = n33_d2.length := by decide +kernel
def n33_d3_0 := Packed.states n33_I wBank 10 3 [0x908c4c0908c791e,0xa6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3_0 : LevelN true n33_T 3 n33_d3_0 := levelStep_fast (nl := 1) (nx := n33_x2) (decHints n33_P 2 [0x13]) n33_cfg n33_l2 n33_len2 rfl (by decide +kernel)
def n33_d3 : List (List Nat) := n33_d3_0
theorem n33_l3 : LevelN true n33_T 3 n33_d3 := n33_l3_0
def n33_x3 := toC16 n33_d3
set_option maxHeartbeats 0 in
theorem n33_len3 : 3 = n33_d3.length := by decide +kernel
def n33_d4_0 := Packed.states n33_I wBank 10 3 [0x241714c7c4c1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 := levelStep_fast (nl := 3) (nx := n33_x3) (decHints n33_P 10 [0x6521002014]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_d4 : List (List Nat) := n33_d4_0
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := n33_l4_0
def n33_x4 := toC16 n33_d4
set_option maxHeartbeats 0 in
theorem n33_len4 : 3 = n33_d4.length := by decide +kernel
def n33_d5_0 := Packed.states n33_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 := levelStep_fast (nl := 3) (nx := n33_x4) (decHints n33_P 8 [0x21e05413]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 6 := lowSearch n33_B n33_l5 (by decide +kernel)

def n43_T : Nat := 0x1788178817881788
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,0,8)]
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
def n43_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],true),(0xf0f0f0f0f0f0f0f,4,[3,0,1],false)]
set_option maxHeartbeats 0 in
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n43_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n43_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 4) n43_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n43_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 0) n43_B n7_B n7_L (by decide +kernel)
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[(n43_T,[])],[[],[0]],[3,7,8,9,10,12],[0,1,2,4,5,6,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t := mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [8,0x80,0x100,0x200,0x400,0x1000]
def n43_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x800,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 5 6 1023 6 10 1024 (mkRep 10 6) (2^(6*10)-1) n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_P : List (List Nat) := [[2,0,1,3,6,7,4,10,8]]
def n43_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n43_d4_0 := Packed.states n43_I wBank 10 1 [0x13c372e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4_0 : LevelN true n43_T 4 n43_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n43_P 0 []) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_d4 : List (List Nat) := n43_d4_0
theorem n43_l4 : LevelN true n43_T 4 n43_d4 := n43_l4_0
def n43_x4 := toC16 n43_d4
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
def n43_d5_0 := Packed.states n43_I wBank 10 3 [0x101b13c7c371f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5_0 : LevelN true n43_T 5 n43_d5_0 := levelStep_fast (nl := 1) (nx := n43_x4) (decHints n43_P 10 [0x45413360]) n43_cfg n43_l4 n43_len4 rfl (by decide +kernel)
def n43_d5 : List (List Nat) := n43_d5_0
theorem n43_l5 : LevelN true n43_T 5 n43_d5 := n43_l5_0
def n43_x5 := toC16 n43_d5
set_option maxHeartbeats 0 in
theorem n43_len5 : 3 = n43_d5.length := by decide +kernel
def n43_d6_0 := Packed.states n43_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l6_0 : LevelN true n43_T 6 n43_d6_0 := levelStep_fast (nl := 3) (nx := n43_x5) (decHints n43_P 24 [0x1010232520202114,0x1e0801317]) n43_cfg n43_l5 n43_len5 rfl (by decide +kernel)
def n43_d6 : List (List Nat) := n43_d6_0
theorem n43_l6 : LevelN true n43_T 6 n43_d6 := n43_l6_0
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 7 := lowSearch n43_B n43_l6 (by decide +kernel)

def n44_T : Nat := 0x1aba1aba1aba1aba
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := []
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by simp [n44_Z]
def n44_C : List (Nat × List (Nat × Nat × Nat)) := []
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[(n44_T,[])],[[]],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t := mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,8,0x10,0x20,0x80,0x200,0x800,0x1000]
def n44_QM : List Nat := [1,4,0x40,0x100,0x400,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 0 1 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_P : List (List Nat) := [[0]]
def n44_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n44_d4_0 := Packed.states n44_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n44_P 0 []) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 5 := lowSearch n44_B n44_l4 (by decide +kernel)

def n46_T : Nat := 0x1afa1afa1afa1afa
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
def n46_Z : List SliceD := []
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by simp [n46_Z]
def n46_C : List (Nat × List (Nat × Nat × Nat)) := []
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[(n46_T,[])],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t := mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x800,0x1000]
def n46_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 0 1 127 9 7 128 (mkRep 7 9) (2^(9*7)-1) n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_P : List (List Nat) := [[0]]
def n46_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n46_d4_0 := Packed.states n46_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4_0 : LevelN true n46_T 4 n46_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n46_P 0 []) n46_cfg (LevelN_nil true n46_T 3) rfl rfl (by decide +kernel)
def n46_d4 : List (List Nat) := n46_d4_0
theorem n46_l4 : LevelN true n46_T 4 n46_d4 := n46_l4_0
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 5 := lowSearch n46_B n46_l4 (by decide +kernel)

def n52_T : Nat := 0x2cf02cf02cf02cf0
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
def n52_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[2,1,3],false),(0x5555555555555555,4,[1,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 1) n52_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n52_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 8) n52_B n4_B n4_L (by decide +kernel)
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[(n52_T,[])],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t := mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [0x10,0x20,0x40,0x80,0x400,0x800,0x2000]
def n52_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000,0x8000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 3 4 511 7 9 512 (mkRep 9 7) (2^(7*9)-1) n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_P : List (List Nat) := [[0,1,2]]
def n52_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n52_d5_0 := Packed.states n52_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5_0 : LevelN true n52_T 5 n52_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n52_P 8 [0x22010110]) n52_cfg (LevelN_nil true n52_T 4) rfl rfl (by decide +kernel)
def n52_d5 : List (List Nat) := n52_d5_0
theorem n52_l5 : LevelN true n52_T 5 n52_d5 := n52_l5_0
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 6 := lowSearch n52_B n52_l5 (by decide +kernel)

def n54_T : Nat := 0x6aea6aea6aea6aea
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
def n54_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n54_B n7_B n7_L (by decide +kernel)
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[(n54_T,[])],[[],[1]],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t := mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000]
def n54_QM : List Nat := [1,4,0x10,0x100,0x400,0x1000,0x8000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 1 2 127 9 7 128 (mkRep 7 9) (2^(9*7)-1) n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_P : List (List Nat) := [[0]]
def n54_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n54_d4_0 := Packed.states n54_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n54_P 1 [0]) n54_cfg (LevelN_nil true n54_T 3) rfl rfl (by decide +kernel)
def n54_d4 : List (List Nat) := n54_d4_0
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := n54_l4_0
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 5 := lowSearch n54_B n54_l4 (by decide +kernel)

def n58_T : Nat := 0x87a287a287a287a2
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
def n58_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[3,1,2],true),(0xaa00aa00aa00aa00,3,[1,2],true),(0xcc00cc00cc00cc00,3,[0,2],true)]
set_option maxHeartbeats 0 in
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n58_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 1) n58_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 9) n58_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 10) n58_B n0_B n0_L (by decide +kernel)
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[(n58_T,[])],[[]],[1,5,7,8,9,10,15],[0,2,3,4,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t := mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [2,0x20,0x80,0x100,0x200,0x400,0x8000]
def n58_QM : List Nat := [1,4,8,0x10,0x40,0x800,0x1000,0x2000,0x4000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 4 5 511 7 9 512 (mkRep 9 7) (2^(7*9)-1) n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_P : List (List Nat) := [[2,0,1,5,6,7,8,9,10,11,3,12,13]]
def n58_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n58_d4_0 := Packed.states n58_I wBank 10 4 [0x5445c371f0947c17,0x602e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_0 : LevelN true n58_T 4 n58_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n58_P 0 []) n58_cfg (LevelN_nil true n58_T 3) rfl rfl (by decide +kernel)
def n58_d4 : List (List Nat) := n58_d4_0
theorem n58_l4 : LevelN true n58_T 4 n58_d4 := n58_l4_0
def n58_x4 := toC16 n58_d4
set_option maxHeartbeats 0 in
theorem n58_len4 : 4 = n58_d4.length := by decide +kernel
def n58_d5_0 := Packed.states n58_I wBank 10 9 [0x7d521d0dc74371f,0x223e008f8a63e26,0xc47c101f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l5_0 : LevelN true n58_T 5 n58_d5_0 := levelStep_fast (nl := 4) (nx := n58_x4) (decHints n58_P 15 [0x605021024011130]) n58_cfg n58_l4 n58_len4 rfl (by decide +kernel)
def n58_d5 : List (List Nat) := n58_d5_0
theorem n58_l5 : LevelN true n58_T 5 n58_d5 := n58_l5_0
def n58_x5 := toC16 n58_d5
set_option maxHeartbeats 0 in
theorem n58_len5 : 9 = n58_d5.length := by decide +kernel
def n58_d6_0 := Packed.states n58_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l6_0 : LevelN true n58_T 6 n58_d6_0 := levelStep_fast (nl := 9) (nx := n58_x5) (decHints n58_P 26 [0x1820202726251143,0x1b000b101a19]) n58_cfg n58_l5 n58_len5 rfl (by decide +kernel)
def n58_d6 : List (List Nat) := n58_d6_0
theorem n58_l6 : LevelN true n58_T 6 n58_d6 := n58_l6_0
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 7 := lowSearch n58_B n58_l6 (by decide +kernel)

def n61_T : Nat := 0x8ad88ad88ad88ad8
def n61_R : List Nat := [0,1,2,3]
def n61_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
def n61_Z : List SliceD := [(0x3333333333333333,5,[3,0,2],false)]
set_option maxHeartbeats 0 in
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n61_B n1_B n1_L (by decide +kernel)
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[(n61_T,[])],[[]],[3,4,6,7,9,11,15],[0,1,2,5,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t := mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [8,0x10,0x40,0x80,0x200,0x800,0x8000]
def n61_QM : List Nat := [1,2,4,0x20,0x100,0x400,0x1000,0x2000,0x4000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 1 2 511 7 9 512 (mkRep 9 7) (2^(7*9)-1) n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_P : List (List Nat) := [[0]]
def n61_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n61_d5_0 := Packed.states n61_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_0 : LevelN true n61_T 5 n61_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n61_P 2 [0]) n61_cfg (LevelN_nil true n61_T 4) rfl rfl (by decide +kernel)
def n61_d5 : List (List Nat) := n61_d5_0
theorem n61_l5 : LevelN true n61_T 5 n61_d5 := n61_l5_0
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 6 := lowSearch n61_B n61_l5 (by decide +kernel)

def n63_T : Nat := 0x989a989a989a989a
def n63_R : List Nat := [0,1,2,3]
def n63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
def n63_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0x3333333333333333,4,[2,3,0],false)]
set_option maxHeartbeats 0 in
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n63_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 8) n63_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 0) n63_B n2_B n2_L (by decide +kernel)
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[(n63_T,[])],[[]],[1,3,4,7,11,12,15],[0,2,5,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t := mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [2,8,0x10,0x80,0x800,0x1000,0x8000]
def n63_QM : List Nat := [1,4,0x20,0x40,0x100,0x200,0x400,0x2000,0x4000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 3 4 511 7 9 512 (mkRep 9 7) (2^(7*9)-1) n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_P : List (List Nat) := [[0,1,2]]
def n63_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n63_d5_0 := Packed.states n63_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_0 : LevelN true n63_T 5 n63_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n63_P 8 [0x1012210]) n63_cfg (LevelN_nil true n63_T 4) rfl rfl (by decide +kernel)
def n63_d5 : List (List Nat) := n63_d5_0
theorem n63_l5 : LevelN true n63_T 5 n63_d5 := n63_l5_0
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 6 := lowSearch n63_B n63_l5 (by decide +kernel)

def n64_T : Nat := 0x9aba9aba9aba9aba
def n64_R : List Nat := [0,1,2,3]
def n64_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
def n64_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by
  simp only [n64_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n64_B n12_B n12_L (by decide +kernel)
def n64_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[(n64_T,[])],[[]],[1,3,4,5,7,9,11,12,15],[0,2,6,8,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t := mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [2,8,0x10,0x20,0x80,0x200,0x800,0x1000,0x8000]
def n64_QM : List Nat := [1,4,0x40,0x100,0x400,0x2000,0x4000]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 1 2 127 9 7 128 (mkRep 7 9) (2^(9*7)-1) n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_P : List (List Nat) := [[0]]
def n64_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n64_d4_0 := Packed.states n64_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l4_0 : LevelN true n64_T 4 n64_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n64_P 1 [0]) n64_cfg (LevelN_nil true n64_T 3) rfl rfl (by decide +kernel)
def n64_d4 : List (List Nat) := n64_d4_0
theorem n64_l4 : LevelN true n64_T 4 n64_d4 := n64_l4_0
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 5 := lowSearch n64_B n64_l4 (by decide +kernel)

def n66_T : Nat := 0xa8c8a8c8a8c8a8c8
def n66_R : List Nat := [0,1,2,3]
def n66_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
def n66_Z : List SliceD := []
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by simp [n66_Z]
def n66_C : List (Nat × List (Nat × Nat × Nat)) := []
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[(n66_T,[])],[[]],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t := mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [8,0x40,0x80,0x800,0x2000,0x8000]
def n66_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x200,0x400,0x1000,0x4000]
def n66_C16 := toC16 n66_t.cuts
def n66_K16 := toC16 (n66_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 0 1 1023 6 10 1024 (mkRep 10 6) (2^(6*10)-1) n66_PM n66_QM n66_C16 n66_K16 := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_P : List (List Nat) := [[0]]
def n66_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n66_d4_0 := Packed.states n66_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l4_0 : LevelN true n66_T 4 n66_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n66_P 0 []) n66_cfg (LevelN_nil true n66_T 3) rfl rfl (by decide +kernel)
def n66_d4 : List (List Nat) := n66_d4_0
theorem n66_l4 : LevelN true n66_T 4 n66_d4 := n66_l4_0
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 5 := lowSearch n66_B n66_l4 (by decide +kernel)

def n68_T : Nat := 0xa8eca8eca8eca8ec
def n68_R : List Nat := [0,1,2,3]
def n68_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n68_B : baseOK n68_T n68_R n68_E = true := by decide +kernel
def n68_Z : List SliceD := []
theorem n68_Z_ok : ∀ s ∈ n68_Z, SliceProp true n68_R n68_T s := by simp [n68_Z]
def n68_C : List (Nat × List (Nat × Nat × Nat)) := []
def n68_t : Tabs := (n68_C.map (mkCut true n68_Z),[(n68_T,[])],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_tp : TabsP true n68_R n68_T n68_t := mkTabsP (cutsGood n68_Z_ok (by decide +kernel)) (by decide +kernel)
def n68_PM : List Nat := [4,8,0x20,0x40,0x80,0x800,0x2000,0x8000]
def n68_QM : List Nat := [1,2,0x10,0x100,0x200,0x400,0x1000,0x4000]
def n68_C16 := toC16 n68_t.cuts
def n68_K16 := toC16 (n68_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_cfg : DagCfg true n68_R n68_T n68_E n68_t 0 1 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n68_PM n68_QM n68_C16 n68_K16 := mkDagCfg n68_B n68_tp (by decide +kernel)
def n68_P : List (List Nat) := [[0]]
def n68_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n68_d3_0 := Packed.states n68_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l3_0 : LevelN true n68_T 3 n68_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n68_P 0 []) n68_cfg (LevelN_nil true n68_T 2) rfl rfl (by decide +kernel)
def n68_d3 : List (List Nat) := n68_d3_0
theorem n68_l3 : LevelN true n68_T 3 n68_d3 := n68_l3_0
set_option maxHeartbeats 0 in
theorem n68_L : LowN true n68_R n68_T 4 := lowSearch n68_B n68_l3 (by decide +kernel)

def n71_T : Nat := 0xabccabccabccabcc
def n71_R : List Nat := [0,1,2,3]
def n71_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
def n71_Z : List SliceD := []
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by simp [n71_Z]
def n71_C : List (Nat × List (Nat × Nat × Nat)) := []
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[(n71_T,[])],[[]],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t := mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [4,8,0x40,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n71_QM : List Nat := [1,2,0x10,0x20,0x400,0x1000,0x4000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 0 1 127 9 7 128 (mkRep 7 9) (2^(9*7)-1) n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_P : List (List Nat) := [[0]]
def n71_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n71_d4_0 := Packed.states n71_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_0 : LevelN true n71_T 4 n71_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n71_P 0 []) n71_cfg (LevelN_nil true n71_T 3) rfl rfl (by decide +kernel)
def n71_d4 : List (List Nat) := n71_d4_0
theorem n71_l4 : LevelN true n71_T 4 n71_d4 := n71_l4_0
set_option maxHeartbeats 0 in
theorem n71_L : LowN true n71_R n71_T 5 := lowSearch n71_B n71_l4 (by decide +kernel)

def n79_T : Nat := 0xaeecaeecaeecaeec
def n79_R : List Nat := [0,1,2,3]
def n79_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem n79_B : baseOK n79_T n79_R n79_E = true := by decide +kernel
def n79_Z : List SliceD := []
theorem n79_Z_ok : ∀ s ∈ n79_Z, SliceProp true n79_R n79_T s := by simp [n79_Z]
def n79_C : List (Nat × List (Nat × Nat × Nat)) := []
def n79_t : Tabs := (n79_C.map (mkCut true n79_Z),[(n79_T,[])],[[],[2]],[2,3,5,6,7,9,10,11,13,15],[0,1,4,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_tp : TabsP true n79_R n79_T n79_t := mkTabsP (cutsGood n79_Z_ok (by decide +kernel)) (by decide +kernel)
def n79_PM : List Nat := [4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n79_QM : List Nat := [1,2,0x10,0x100,0x1000,0x4000]
def n79_C16 := toC16 n79_t.cuts
def n79_K16 := toC16 (n79_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_cfg : DagCfg true n79_R n79_T n79_E n79_t 0 1 63 10 6 64 (mkRep 6 10) (2^(10*6)-1) n79_PM n79_QM n79_C16 n79_K16 := mkDagCfg n79_B n79_tp (by decide +kernel)
def n79_P : List (List Nat) := [[0]]
def n79_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n79_d4_0 := Packed.states n79_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l4_0 : LevelN true n79_T 4 n79_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n79_P 0 []) n79_cfg (LevelN_nil true n79_T 3) rfl rfl (by decide +kernel)
def n79_d4 : List (List Nat) := n79_d4_0
theorem n79_l4 : LevelN true n79_T 4 n79_d4 := n79_l4_0
set_option maxHeartbeats 0 in
theorem n79_L : LowN true n79_R n79_T 5 := lowSearch n79_B n79_l4 (by decide +kernel)

def n83_T : Nat := 0xbcdcbcdcbcdcbcdc
def n83_R : List Nat := [0,1,2,3]
def n83_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
theorem n83_B : baseOK n83_T n83_R n83_E = true := by decide +kernel
def n83_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,5,[1,3,0],true),(0xff00ff00ff00ff00,4,[0,1,2],false),(0x5500550055005500,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n83_Z_ok : ∀ s ∈ n83_Z, SliceProp true n83_R n83_T s := by
  simp only [n83_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n83_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 4) n83_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n83_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 8) n83_B n0_B n0_L (by decide +kernel)
def n83_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n83_t : Tabs := (n83_C.map (mkCut true n83_Z),[(n83_T,[])],[[]],[2,3,4,6,7,10,11,12,13,15],[0,1,5,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_tp : TabsP true n83_R n83_T n83_t := mkTabsP (cutsGood n83_Z_ok (by decide +kernel)) (by decide +kernel)
def n83_PM : List Nat := [4,8,0x10,0x40,0x80,0x400,0x800,0x1000,0x2000,0x8000]
def n83_QM : List Nat := [1,2,0x20,0x100,0x200,0x4000]
def n83_C16 := toC16 n83_t.cuts
def n83_K16 := toC16 (n83_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_cfg : DagCfg true n83_R n83_T n83_E n83_t 4 5 63 10 6 64 (mkRep 6 10) (2^(10*6)-1) n83_PM n83_QM n83_C16 n83_K16 := mkDagCfg n83_B n83_tp (by decide +kernel)
def n83_P : List (List Nat) := [[1,0,2,5,6,3,7,8]]
def n83_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n83_d4_0 := Packed.states n83_I wBank 10 2 [0x25c789617]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l4_0 : LevelN true n83_T 4 n83_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n83_P 0 []) n83_cfg (LevelN_nil true n83_T 3) rfl rfl (by decide +kernel)
def n83_d4 : List (List Nat) := n83_d4_0
theorem n83_l4 : LevelN true n83_T 4 n83_d4 := n83_l4_0
def n83_x4 := toC16 n83_d4
set_option maxHeartbeats 0 in
theorem n83_len4 : 2 = n83_d4.length := by decide +kernel
def n83_d5_0 := Packed.states n83_I wBank 10 4 [0x47c0e1f0247c131f,0x1e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l5_0 : LevelN true n83_T 5 n83_d5_0 := levelStep_fast (nl := 2) (nx := n83_x4) (decHints n83_P 4 [0x1423]) n83_cfg n83_l4 n83_len4 rfl (by decide +kernel)
def n83_d5 : List (List Nat) := n83_d5_0
theorem n83_l5 : LevelN true n83_T 5 n83_d5 := n83_l5_0
def n83_x5 := toC16 n83_d5
set_option maxHeartbeats 0 in
theorem n83_len5 : 4 = n83_d5.length := by decide +kernel
def n83_d6_0 := Packed.states n83_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l6_0 : LevelN true n83_T 6 n83_d6_0 := levelStep_fast (nl := 4) (nx := n83_x5) (decHints n83_P 22 [0xe051210010014131,0x3e072261]) n83_cfg n83_l5 n83_len5 rfl (by decide +kernel)
def n83_d6 : List (List Nat) := n83_d6_0
theorem n83_l6 : LevelN true n83_T 6 n83_d6 := n83_l6_0
set_option maxHeartbeats 0 in
theorem n83_L : LowN true n83_R n83_T 7 := lowSearch n83_B n83_l6 (by decide +kernel)

def n84_T : Nat := 0xbcecbcecbcecbcec
def n84_R : List Nat := [0,1,2,3]
def n84_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem n84_B : baseOK n84_T n84_R n84_E = true := by decide +kernel
def n84_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n84_Z_ok : ∀ s ∈ n84_Z, SliceProp true n84_R n84_T s := by
  simp only [n84_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 4) n84_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 8) n84_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 0) n84_B n7_B n7_L (by decide +kernel)
def n84_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n84_t : Tabs := (n84_C.map (mkCut true n84_Z),[(n84_T,[])],[[]],[2,3,5,6,7,10,11,12,13,15],[0,1,4,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_tp : TabsP true n84_R n84_T n84_t := mkTabsP (cutsGood n84_Z_ok (by decide +kernel)) (by decide +kernel)
def n84_PM : List Nat := [4,8,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000,0x8000]
def n84_QM : List Nat := [1,2,0x10,0x100,0x200,0x4000]
def n84_C16 := toC16 n84_t.cuts
def n84_K16 := toC16 (n84_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_cfg : DagCfg true n84_R n84_T n84_E n84_t 3 4 63 10 6 64 (mkRep 6 10) (2^(10*6)-1) n84_PM n84_QM n84_C16 n84_K16 := mkDagCfg n84_B n84_tp (by decide +kernel)
def n84_P : List (List Nat) := [[0,1,2]]
def n84_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n84_d5_0 := Packed.states n84_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l5_0 : LevelN true n84_T 5 n84_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n84_P 6 [0x2100]) n84_cfg (LevelN_nil true n84_T 4) rfl rfl (by decide +kernel)
def n84_d5 : List (List Nat) := n84_d5_0
theorem n84_l5 : LevelN true n84_T 5 n84_d5 := n84_l5_0
set_option maxHeartbeats 0 in
theorem n84_L : LowN true n84_R n84_T 6 := lowSearch n84_B n84_l5 (by decide +kernel)

def n85_T : Nat := 0xbcfcbcfcbcfcbcfc
def n85_R : List Nat := [0,1,2,3]
def n85_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14)]
theorem n85_B : baseOK n85_T n85_R n85_E = true := by decide +kernel
def n85_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n85_Z_ok : ∀ s ∈ n85_Z, SliceProp true n85_R n85_T s := by
  simp only [n85_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n85_B n14_B n14_L (by decide +kernel)
def n85_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n85_t : Tabs := (n85_C.map (mkCut true n85_Z),[(n85_T,[])],[[],[1]],[2,3,4,5,6,7,10,11,12,13,15],[0,1,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_tp : TabsP true n85_R n85_T n85_t := mkTabsP (cutsGood n85_Z_ok (by decide +kernel)) (by decide +kernel)
def n85_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000,0x8000]
def n85_QM : List Nat := [1,2,0x100,0x200,0x4000]
def n85_C16 := toC16 n85_t.cuts
def n85_K16 := toC16 (n85_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_cfg : DagCfg true n85_R n85_T n85_E n85_t 1 2 31 11 5 32 (mkRep 5 11) (2^(11*5)-1) n85_PM n85_QM n85_C16 n85_K16 := mkDagCfg n85_B n85_tp (by decide +kernel)
def n85_P : List (List Nat) := [[0]]
def n85_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n85_d4_0 := Packed.states n85_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_l4_0 : LevelN true n85_T 4 n85_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n85_P 1 [0]) n85_cfg (LevelN_nil true n85_T 3) rfl rfl (by decide +kernel)
def n85_d4 : List (List Nat) := n85_d4_0
theorem n85_l4 : LevelN true n85_T 4 n85_d4 := n85_l4_0
set_option maxHeartbeats 0 in
theorem n85_L : LowN true n85_R n85_T 5 := lowSearch n85_B n85_l4 (by decide +kernel)

def n91_T : Nat := 0x8e0a80008e0a8
def n91_R : List Nat := [0,1,2,3,4]
def n91_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11),(4,5,21)]
theorem n91_B : baseOK n91_T n91_R n91_E = true := by decide +kernel
def n91_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3,4],false),(0xffff0000ffff,5,[2,0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n91_Z_ok : ∀ s ∈ n91_Z, SliceProp true n91_R n91_T s := by
  simp only [n91_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 2) n91_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 0) n91_B n66_B n66_L (by decide +kernel)
def n91_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n91_t : Tabs := (n91_C.map (mkCut true n91_Z),[(n91_T,[])],[[]],[3,5,7,13,14,15,19],[0,1,2,4,6,8,9,10,11,12,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_tp : TabsP true n91_R n91_T n91_t := mkTabsP (cutsGood n91_Z_ok (by decide +kernel)) (by decide +kernel)
def n91_PM : List Nat := [8,0x20,0x80,0x2000,0x4000,0x8000,0x80000]
def n91_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n91_C16 := toC16 n91_t.cuts
def n91_K16 := toC16 (n91_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_cfg : DagCfg true n91_R n91_T n91_E n91_t 2 3 33554431 7 25 33554432 (mkRep 25 7) (2^(7*25)-1) n91_PM n91_QM n91_C16 n91_K16 := mkDagCfg n91_B n91_tp (by decide +kernel)
def n91_P : List (List Nat) := [[3,5,4,0,1]]
def n91_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n91_d3_0 := Packed.states n91_I wBank 10 1 [0x7102e49]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_l3_0 : LevelN true n91_T 3 n91_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n91_P 0 []) n91_cfg (LevelN_nil true n91_T 2) rfl rfl (by decide +kernel)
def n91_d3 : List (List Nat) := n91_d3_0
theorem n91_l3 : LevelN true n91_T 3 n91_d3 := n91_l3_0
def n91_x3 := toC16 n91_d3
set_option maxHeartbeats 0 in
theorem n91_len3 : 1 = n91_d3.length := by decide +kernel
def n91_d4_0 := Packed.states n91_I wBank 10 3 [0x2e4b3887a0d82e4b,0x240]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_l4_0 : LevelN true n91_T 4 n91_d4_0 := levelStep_fast (nl := 1) (nx := n91_x3) (decHints n91_P 2 [0]) n91_cfg n91_l3 n91_len3 rfl (by decide +kernel)
def n91_d4 : List (List Nat) := n91_d4_0
theorem n91_l4 : LevelN true n91_T 4 n91_d4 := n91_l4_0
def n91_x4 := toC16 n91_d4
set_option maxHeartbeats 0 in
theorem n91_len4 : 3 = n91_d4.length := by decide +kernel
def n91_d5_0 := Packed.states n91_I wBank 10 3 [0xb8bc241f8363f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_l5_0 : LevelN true n91_T 5 n91_d5_0 := levelStep_fast (nl := 3) (nx := n91_x4) (decHints n91_P 5 [0x10120]) n91_cfg n91_l4 n91_len4 rfl (by decide +kernel)
def n91_d5 : List (List Nat) := n91_d5_0
theorem n91_l5 : LevelN true n91_T 5 n91_d5 := n91_l5_0
def n91_x5 := toC16 n91_d5
set_option maxHeartbeats 0 in
theorem n91_len5 : 3 = n91_d5.length := by decide +kernel
def n91_d6_0 := Packed.states n91_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_l6_0 : LevelN true n91_T 6 n91_d6_0 := levelStep_fast (nl := 3) (nx := n91_x5) (decHints n91_P 6 [0x142033]) n91_cfg n91_l5 n91_len5 rfl (by decide +kernel)
def n91_d6 : List (List Nat) := n91_d6_0
theorem n91_l6 : LevelN true n91_T 6 n91_d6 := n91_l6_0
set_option maxHeartbeats 0 in
theorem n91_L : LowN true n91_R n91_T 7 := lowSearch n91_B n91_l6 (by decide +kernel)

def n92_T : Nat := 0x788bf880788bf88
def n92_R : List Nat := [0,1,2,3,4]
def n92_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,0,8),(4,11,27)]
theorem n92_B : baseOK n92_T n92_R n92_E = true := by decide +kernel
def n92_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[3,0,1,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xff00ff00ff00ff00,5,[4,2,1,0],true),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false)]
set_option maxHeartbeats 0 in
theorem n92_Z_ok : ∀ s ∈ n92_Z, SliceProp true n92_R n92_T s := by
  simp only [n92_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n92_B n44_B n44_L (by decide +kernel)
  · exact mkSlice (w := 1) n92_B n46_B n46_L (by decide +kernel)
  · exact mkSlice (w := 0) n92_B n54_B n54_L (by decide +kernel)
  · exact mkSlice (w := 4) n92_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 8) n92_B n66_B n66_L (by decide +kernel)
  · exact mkSlice (w := 17) n92_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 18) n92_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 2) n92_B n8_B n8_L (by decide +kernel)
def n92_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def n92_t : Tabs := (n92_C.map (mkCut true n92_Z),[(n92_T,[])],[[]],[3,7,8,9,10,11,12,13,15,19,23,24,25,26],[0,1,2,4,5,6,14,16,17,18,20,21,22,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_tp : TabsP true n92_R n92_T n92_t := mkTabsP (cutsGood n92_Z_ok (by decide +kernel)) (by decide +kernel)
def n92_PM : List Nat := [8,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x80000,0x800000,0x1000000,0x2000000,0x4000000]
def n92_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n92_C16 := toC16 n92_t.cuts
def n92_K16 := toC16 (n92_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_cfg : DagCfg true n92_R n92_T n92_E n92_t 8 9 262143 14 18 262144 (mkRep 18 14) (2^(14*18)-1) n92_PM n92_QM n92_C16 n92_K16 := mkDagCfg n92_B n92_tp (by decide +kernel)
def n92_P : List (List Nat) := [[4,0,1,2,5,3,7,9,11,10,12,13,15,16,17,6],[18,14,19,20]]
def n92_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n92_d4_0 := Packed.states n92_I wBank 10 5 [0x4c372d1740706e78,0xf874000ba0dcd4a,0x1b8f86603837]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l4_0 : LevelN true n92_T 4 n92_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n92_P 0 []) n92_cfg (LevelN_nil true n92_T 3) rfl rfl (by decide +kernel)
def n92_d4 : List (List Nat) := n92_d4_0
theorem n92_l4 : LevelN true n92_T 4 n92_d4 := n92_l4_0
def n92_x4 := toC16 n92_d4
set_option maxHeartbeats 0 in
theorem n92_len4 : 5 = n92_d4.length := by decide +kernel
def n92_d5_0 := Packed.states n92_I wBank 10 12 [0x3c0e0dcba2786e5e,0xbc5d06e5a000372,0x6e5c0dc7c2f06eaa,0x372706e189680e0,0x4938090c4b400,0x1c63f0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l5_0 : LevelN true n92_T 5 n92_d5_0 := levelStep_fast (nl := 5) (nx := n92_x4) (decHints n92_P 9 [0xb8a70ba897]) n92_cfg n92_l4 n92_len4 rfl (by decide +kernel)
def n92_d5 : List (List Nat) := n92_d5_0
theorem n92_l5 : LevelN true n92_T 5 n92_d5 := n92_l5_0
def n92_x5 := toC16 n92_d5
set_option maxHeartbeats 0 in
theorem n92_len5 : 12 = n92_d5.length := by decide +kernel
def n92_d6_0 := Packed.states n92_I wBank 10 10 [0x7e048f8371f06e3f,0x11d8203b0387e278,0xb05e000bc001f86,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l6_0 : LevelN true n92_T 6 n92_d6_0 := levelStep_fast (nl := 12) (nx := n92_x5) (decHints n92_P 60 [0x166b0b6a12897235,0x22124b3b2b64111b,0x53661b978b47b5b6,0x7b3b84005b2b3300,0x44b040400]) n92_cfg n92_l5 n92_len5 rfl (by decide +kernel)
def n92_d6 : List (List Nat) := n92_d6_0
theorem n92_l6 : LevelN true n92_T 6 n92_d6 := n92_l6_0
def n92_x6 := toC16 n92_d6
set_option maxHeartbeats 0 in
theorem n92_len6 : 10 = n92_d6.length := by decide +kernel
def n92_d7_0 := Packed.states n92_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l7_0 : LevelN true n92_T 7 n92_d7_0 := levelStep_fast (nl := 10) (nx := n92_x6) (decHints n92_P 46 [0x24202a2523821197,0x1414b1010b151324,0x3b2b53531b5356b3,0x5b40]) n92_cfg n92_l6 n92_len6 rfl (by decide +kernel)
def n92_d7 : List (List Nat) := n92_d7_0
theorem n92_l7 : LevelN true n92_T 7 n92_d7 := n92_l7_0
set_option maxHeartbeats 0 in
theorem n92_L : LowN true n92_R n92_T 8 := lowSearch n92_B n92_l7 (by decide +kernel)

def n100_T : Nat := 0xa3e0bfe0a3e0bfe0
def n100_R : List Nat := [0,1,2,3,4]
def n100_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,10,26)]
theorem n100_B : baseOK n100_T n100_R n100_E = true := by decide +kernel
def n100_Z : List SliceD := [(0x5555555555555555,7,[2,1,4,3],false),(0xff00ff00ff00ff00,6,[1,4,2,0],true),(0xffff0000ffff,6,[0,3,2,1],false),(0xffff0000ffff0000,6,[2,0,3,1],false),(0x5555000055550000,5,[1,2,3],false),(0xf0f00000f0f0,4,[0,1,3],false),(0xcccc0000cccc,4,[0,2,3],false),(0x444400004444,3,[2,3],false),(0x5050505050505050,4,[1,4,3],false),(0x4444444444444444,4,[2,4,3],false),(0x5500550055005500,4,[1,2,4],true)]
set_option maxHeartbeats 0 in
theorem n100_Z_ok : ∀ s ∈ n100_Z, SliceProp true n100_R n100_T s := by
  simp only [n100_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n100_B n43_B n43_L (by decide +kernel)
  · exact mkSlice (w := 8) n100_B n33_B n33_L (by decide +kernel)
  · exact mkSlice (w := 0) n100_B n84_B n84_L (by decide +kernel)
  · exact mkSlice (w := 16) n100_B n61_B n61_L (by decide +kernel)
  · exact mkSlice (w := 16) n100_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 4) n100_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 2) n100_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 2) n100_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n100_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 2) n100_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 8) n100_B n16_B n16_L (by decide +kernel)
def n100_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(1,[(2,2,3)]),(6,[]),(7,[]),(0,[(0,2,3)]),(8,[]),(9,[]),(0,[(0,0,3)]),(0,[(0,0,3),(0,0,1)]),(10,[]),(0,[(0,1,3)]),(0,[(0,1,3),(0,0,1)]),(0,[(0,0,1)]),(1,[(0,0,2)]),(1,[(2,2,3),(0,0,2)])]
def n100_t : Tabs := (n100_C.map (mkCut true n100_Z),[(n100_T,[])],[[]],[5,6,7,8,9,10,11,12,13,15,21,22,23,24,25,29,31],[0,1,2,3,4,14,16,17,18,19,20,26,27,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_tp : TabsP true n100_R n100_T n100_t := mkTabsP (cutsGood n100_Z_ok (by decide +kernel)) (by decide +kernel)
def n100_PM : List Nat := [0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x20000000,0x80000000]
def n100_QM : List Nat := [1,2,4,8,0x10,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x4000000,0x8000000,0x10000000,0x40000000]
def n100_C16 := toC16 n100_t.cuts
def n100_K16 := toC16 (n100_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_cfg : DagCfg true n100_R n100_T n100_E n100_t 20 21 32767 17 15 32768 (mkRep 15 17) (2^(17*15)-1) n100_PM n100_QM n100_C16 n100_K16 := mkDagCfg n100_B n100_tp (by decide +kernel)
def n100_P : List (List Nat) := [[1,10,0,2,3,6,11,4,5,15,17,25,26,31,27,28],[12,21,22,23,24,29,30,35,14,33,34,36,37,7,13,16],[32,38,39,42,45,47,48,49,9,19,18,40,41,43,44,46],[50,51,52,53,54,55,56,8]]
def n100_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n100_d5_0 := Packed.states n100_I wBank 10 17 [0x74982f01c060707c,0x185e0380c260f83,0x74f807002061f155,0x17854030b4070180,0x38e4178da2f03063,0x2c272ac2f3942c2,0x7c1611cb90b08e73,0x39c7c081ce5e1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l5_0 : LevelN true n100_T 5 n100_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n100_P 8 [0x5dbdb554c3c5]) n100_cfg (LevelN_nil true n100_T 4) rfl rfl (by decide +kernel)
def n100_d5 : List (List Nat) := n100_d5_0
theorem n100_l5 : LevelN true n100_T 5 n100_d5 := n100_l5_0
def n100_x5 := toC16 n100_d5
set_option maxHeartbeats 0 in
theorem n100_len5 : 17 = n100_d5.length := by decide +kernel
def n100_d6_0 := Packed.states n100_I wBank 10 36 [0x780c260bc060705e,0x4bc008185e0307d2,0x7a5e0380c2f0180e,0xc27020061780c0,0x7e218fc0c0b09c00,0x20913c2d0049e180,0x10f4ba070025d00,0x6000024f040012f8,0x2b8fce51f0021613,0x48fce61f07c1613d,0x1747e1f8221613cb,0x309e0803a5f0381d,0xbe2a0fc7f1f83a1,0x463f040632f9c208,0x6e1f9d03e1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l6_0 : LevelN true n100_T 6 n100_d6_0 := levelStep_fast (nl := 17) (nx := n100_x5) (decHints n100_P 103 [0xb9b8b7b5a6b87556,0x6b1b5ec0b87557bd,0x553b15551b0b558b,0x57758775855874b5,0x3c00b4c4343341e,0x5c4432b8224bb3ab,0xfb07ebfbeb8222b7,0x1c0c343bcb001bcb,0x341e5224b02]) n100_cfg n100_l5 n100_len5 rfl (by decide +kernel)
def n100_d6 : List (List Nat) := n100_d6_0
theorem n100_l6 : LevelN true n100_T 6 n100_d6 := n100_l6_0
def n100_x6 := toC16 n100_d6
set_option maxHeartbeats 0 in
theorem n100_len6 : 36 = n100_d6.length := by decide +kernel
def n100_d7_0 := Packed.states n100_I wBank 10 11 [0x7e1f0fc011f8183e,0x51f81c3f0747e088,0x5e188fc101f87,0xb05e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_0 : LevelN true n100_T 7 n100_d7_0 := levelStep_fast (nl := 36) (nx := n100_x6) (decHints n100_P 316 [0x181518b22217b16b,0x783b551b0b119b17,0x75ab818181514b87,0x2b66119baa2a25bb,0x1633fb444eb35c00,0x7c6cfc1c880ccb61,0x11160d11212121e1,0x44143311001d1116,0x1a122112d1128c83,0x8163e134433d0011,0x34d006a61126629c,0xc886ac16160b6344,0xb001b3e9292cc2cb,0xaccb3443065d112,0xd1160026621e0600,0x660c3b6663443066,0xb5b5b25b25b5b4e0,0xbc1c69d8d67d2b4,0x120010003443013e,0x100bd1612211ad1,0x72e011e010113443,0xe3abdc88dc7cd72c,0x1e01e32c886c1e01,0xe70309e4032e01e3,0xe0cc9c8c7c1e0bb6,5]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7 : List (List Nat) := n100_d7_0
theorem n100_l7 : LevelN true n100_T 7 n100_d7 := n100_l7_0
def n100_x7 := toC16 n100_d7
set_option maxHeartbeats 0 in
theorem n100_len7 : 11 = n100_d7.length := by decide +kernel
def n100_d8_0 := Packed.states n100_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_0 : LevelN true n100_T 8 n100_d8_0 := levelStep_fast (nl := 11) (nx := n100_x7) (decHints n100_P 31 [0xb9b8b7b5e26b6e2,0xab004b34433b001b,0x2b40bb33443]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8 : List (List Nat) := n100_d8_0
theorem n100_l8 : LevelN true n100_T 8 n100_d8 := n100_l8_0
set_option maxHeartbeats 0 in
theorem n100_L : LowN true n100_R n100_T 9 := lowSearch n100_B n100_l8 (by decide +kernel)

def n101_T : Nat := 0xa744bf44a744bf44
def n101_R : List Nat := [0,1,2,3,4]
def n101_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,10,14),(3,0,8),(4,11,27)]
theorem n101_B : baseOK n101_T n101_R n101_E = true := by decide +kernel
def n101_Z : List SliceD := [(0xcccccccccccccccc,6,[4,2,0,3],true),(0xf0f0f0f0f0f0f0f0,6,[3,0,1,4],false),(0xff00ff00ff00ff00,7,[1,4,2,0],true),(0xffff0000ffff0000,7,[3,2,0,1],false),(0x5555555555555555,5,[1,4,3,2],false),(0xc0c00000c0c0,3,[0,3],true),(0xffff0000ffff,5,[3,0,1,2],false),(0xcccc0000cccc,4,[2,0,3],true),(0x555500005555,4,[3,1,2],false),(0x5050505050505050,4,[1,4,3],false)]
set_option maxHeartbeats 0 in
theorem n101_Z_ok : ∀ s ∈ n101_Z, SliceProp true n101_R n101_T s := by
  simp only [n101_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n101_B n52_B n52_L (by decide +kernel)
  · exact mkSlice (w := 4) n101_B n63_B n63_L (by decide +kernel)
  · exact mkSlice (w := 8) n101_B n32_B n32_L (by decide +kernel)
  · exact mkSlice (w := 16) n101_B n58_B n58_L (by decide +kernel)
  · exact mkSlice (w := 0) n101_B n46_B n46_L (by decide +kernel)
  · exact mkSlice (w := 6) n101_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n101_B n64_B n64_L (by decide +kernel)
  · exact mkSlice (w := 2) n101_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n101_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 4) n101_B n2_B n2_L (by decide +kernel)
def n101_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(0,0,2)]),(6,[]),(7,[]),(2,[(0,0,2),(2,1,4)]),(8,[]),(9,[]),(2,[(2,2,3)]),(2,[(2,0,3),(2,2,3)]),(2,[(0,2,3)]),(2,[(2,0,3),(0,2,3)]),(2,[(0,2,3),(2,1,4)]),(2,[(0,2,3),(2,0,4)]),(2,[(2,0,3)]),(3,[(3,2,3)]),(2,[(2,0,3),(2,1,4)]),(2,[(0,0,3)])]
def n101_t : Tabs := (n101_C.map (mkCut true n101_Z),[(n101_T,[])],[[]],[2,6,8,9,10,11,12,13,15,18,22,24,25,26,29,31],[0,1,3,4,5,7,14,16,17,19,20,21,23,27,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_tp : TabsP true n101_R n101_T n101_t := mkTabsP (cutsGood n101_Z_ok (by decide +kernel)) (by decide +kernel)
def n101_PM : List Nat := [4,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x20000000,0x80000000]
def n101_QM : List Nat := [1,2,8,0x10,0x20,0x80,0x4000,0x10000,0x20000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x10000000,0x40000000]
def n101_C16 := toC16 n101_t.cuts
def n101_K16 := toC16 (n101_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_cfg : DagCfg true n101_R n101_T n101_E n101_t 22 23 65535 16 16 65536 (mkRep 16 16) (2^(16*16)-1) n101_PM n101_QM n101_C16 n101_K16 := mkDagCfg n101_B n101_tp (by decide +kernel)
def n101_P : List (List Nat) := [[0,1,4,2,3,7,11,18,8,5,21,14,12,15,13,10],[23,20,17,27,6,16,9,24,19,25,26,28,32,29,30,31],[33]]
def n101_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n101_d6_0 := Packed.states n101_I wBank 10 11 [0x5e0493c801f8703f,0x25e130092f0de2f1,0x2f2647a4c8fc0c02,0x485e008185b204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l6_0 : LevelN true n101_T 6 n101_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n101_P 39 [0xb2b82b00e6b54254,0x7b67b223b3b63b02,0x54b06ab2282ab57b,0x9bb4b4bbb]) n101_cfg (LevelN_nil true n101_T 5) rfl rfl (by decide +kernel)
def n101_d6 : List (List Nat) := n101_d6_0
theorem n101_l6 : LevelN true n101_T 6 n101_d6 := n101_l6_0
def n101_x6 := toC16 n101_d6
set_option maxHeartbeats 0 in
theorem n101_len6 : 11 = n101_d6.length := by decide +kernel
def n101_d7_0 := Packed.states n101_I wBank 10 5 [0x7e260fc091f86e3f,0x47e060]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l7_0 : LevelN true n101_T 7 n101_d7_0 := levelStep_fast (nl := 11) (nx := n101_x6) (decHints n101_P 168 [0x5442a33261120200,0xaa6a82a2622000,0x4db57337cb115b02,0x70c8b0002fb5eb44,0x2112e70db0760887,0xb332123c2c20002,0x21118b24c5244422,0x5b110b0b10b2b0b,0xc664456331b1260,0x4b11b3b1b11c1112,0x11c15b2921b1b1,0x5c59444959339b0,0x9b91819b010]) n101_cfg n101_l6 n101_len6 rfl (by decide +kernel)
def n101_d7 : List (List Nat) := n101_d7_0
theorem n101_l7 : LevelN true n101_T 7 n101_d7 := n101_l7_0
def n101_x7 := toC16 n101_d7
set_option maxHeartbeats 0 in
theorem n101_len7 : 5 = n101_d7.length := by decide +kernel
def n101_d8_0 := Packed.states n101_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l8_0 : LevelN true n101_T 8 n101_d8_0 := levelStep_fast (nl := 5) (nx := n101_x7) (decHints n101_P 36 [0x41e3fb11ebcb005b,0x3040403030108b1e,0x3e3141431313]) n101_cfg n101_l7 n101_len7 rfl (by decide +kernel)
def n101_d8 : List (List Nat) := n101_d8_0
theorem n101_l8 : LevelN true n101_T 8 n101_d8 := n101_l8_0
set_option maxHeartbeats 0 in
theorem n101_L : LowN true n101_R n101_T 9 := lowSearch n101_B n101_l8 (by decide +kernel)

def n104_T : Nat := 0xaabfc8c8aabfc8c8
def n104_R : List Nat := [0,1,2,3,4]
def n104_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,16,24),(4,0,16)]
theorem n104_B : baseOK n104_T n104_R n104_E = true := by decide +kernel
def n104_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,4,1,2],false)]
set_option maxHeartbeats 0 in
theorem n104_Z_ok : ∀ s ∈ n104_Z, SliceProp true n104_R n104_T s := by
  simp only [n104_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n104_B n84_B n84_L (by decide +kernel)
def n104_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n104_t : Tabs := (n104_C.map (mkCut true n104_Z),[(n104_T,[])],[[]],[3,6,7,11,14,15,16,17,18,19,20,21,23,25,27,29,31],[0,1,2,4,5,8,9,10,12,13,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_tp : TabsP true n104_R n104_T n104_t := mkTabsP (cutsGood n104_Z_ok (by decide +kernel)) (by decide +kernel)
def n104_PM : List Nat := [8,0x40,0x80,0x800,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n104_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x200,0x400,0x1000,0x2000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000]
def n104_C16 := toC16 n104_t.cuts
def n104_K16 := toC16 (n104_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_cfg : DagCfg true n104_R n104_T n104_E n104_t 1 2 32767 17 15 32768 (mkRep 15 17) (2^(17*15)-1) n104_PM n104_QM n104_C16 n104_K16 := mkDagCfg n104_B n104_tp (by decide +kernel)
def n104_P : List (List Nat) := [[0]]
def n104_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n104_d6_0 := Packed.states n104_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l6_0 : LevelN true n104_T 6 n104_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n104_P 2 [0x5e0]) n104_cfg (LevelN_nil true n104_T 5) rfl rfl (by decide +kernel)
def n104_d6 : List (List Nat) := n104_d6_0
theorem n104_l6 : LevelN true n104_T 6 n104_d6 := n104_l6_0
set_option maxHeartbeats 0 in
theorem n104_L : LowN true n104_R n104_T 7 := lowSearch n104_B n104_l6 (by decide +kernel)

def n105_T : Nat := 0xaac8cfc8aac8cfc8
def n105_R : List Nat := [0,1,2,3,4]
def n105_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,8,24)]
theorem n105_B : baseOK n105_T n105_R n105_E = true := by decide +kernel
def n105_Z : List SliceD := [(0x5555555555555555,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,4,[0,3,1,4],false)]
set_option maxHeartbeats 0 in
theorem n105_Z_ok : ∀ s ∈ n105_Z, SliceProp true n105_R n105_T s := by
  simp only [n105_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 0) n105_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 0) n105_B n68_B n68_L (by decide +kernel)
def n105_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n105_t : Tabs := (n105_C.map (mkCut true n105_Z),[(n105_T,[])],[[]],[3,6,7,8,9,10,11,14,15,19,22,23,25,27,29,31],[0,1,2,4,5,12,13,16,17,18,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_tp : TabsP true n105_R n105_T n105_t := mkTabsP (cutsGood n105_Z_ok (by decide +kernel)) (by decide +kernel)
def n105_PM : List Nat := [8,0x40,0x80,0x100,0x200,0x400,0x800,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n105_QM : List Nat := [1,2,4,0x10,0x20,0x1000,0x2000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def n105_C16 := toC16 n105_t.cuts
def n105_K16 := toC16 (n105_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_cfg : DagCfg true n105_R n105_T n105_E n105_t 2 3 65535 16 16 65536 (mkRep 16 16) (2^(16*16)-1) n105_PM n105_QM n105_C16 n105_K16 := mkDagCfg n105_B n105_tp (by decide +kernel)
def n105_P : List (List Nat) := [[0,4,1,6,3,7,37,5,8,9,10,19,27,32,11,12],[13,14,15,16,17,18,20,21,22,23,24,25,26,28,29,30],[31,33,34,35,36,43,47,38,39,40,41,42,44,45,46]]
def n105_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n105_d3_0 := Packed.states n105_I wBank 10 2 [0x268c41917645,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_l3_0 : LevelN true n105_T 3 n105_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n105_P 0 []) n105_cfg (LevelN_nil true n105_T 2) rfl rfl (by decide +kernel)
def n105_d3 : List (List Nat) := n105_d3_0
theorem n105_l3 : LevelN true n105_T 3 n105_d3 := n105_l3_0
def n105_x3 := toC16 n105_d3
set_option maxHeartbeats 0 in
theorem n105_len3 : 2 = n105_d3.length := by decide +kernel
def n105_d4_0 := Packed.states n105_I wBank 10 8 [0x15318361900065,0x47000bb238360,0x6caa190001899420,0x18c0026815350404,0x2000015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_l4_0 : LevelN true n105_T 4 n105_d4_0 := levelStep_fast (nl := 2) (nx := n105_x3) (decHints n105_P 4 [0x1144]) n105_cfg n105_l3 n105_len3 rfl (by decide +kernel)
def n105_d4 : List (List Nat) := n105_d4_0
theorem n105_l4 : LevelN true n105_T 4 n105_d4 := n105_l4_0
def n105_x4 := toC16 n105_d4
set_option maxHeartbeats 0 in
theorem n105_len4 : 8 = n105_d4.length := by decide +kernel
def n105_d5_0 := Packed.states n105_I wBank 10 45 [0x5e410bd581e9383d,0x51f0fe3b56876ac8,0x27c5e4f0ed5b1d93,0x782617aba2f5705e,0x47078761d8ecbc1,0x3e5785e418bc1b00,0x10f56117ac02f57c,0xf8000c48e370f56,0x40370807eb18dce9,0x43d0c87a0002e4f0,0x1611c151d8283b01,0x189a190004d000,0x2a4f050002580,0x20f82c178000a92c,0x5902c27108161388,0x5e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_l5_0 : LevelN true n105_T 5 n105_d5_0 := levelStep_fast (nl := 8) (nx := n105_x4) (decHints n105_P 20 [0x3542233283532714,0xa191]) n105_cfg n105_l4 n105_len4 rfl (by decide +kernel)
def n105_d5 : List (List Nat) := n105_d5_0
theorem n105_l5 : LevelN true n105_T 5 n105_d5 := n105_l5_0
def n105_x5 := toC16 n105_d5
set_option maxHeartbeats 0 in
theorem n105_len5 : 45 = n105_d5.length := by decide +kernel
def n105_d6_0 := Packed.states n105_I wBank 10 34 [0x7e5e8fc091f8263f,0x71f80a3f0e47e060,0xf87e008fc0b1f85,0x7c0e1f83a3f0447e,0x63f0f47e068fc481,0xb0fc271f9403f01,0x78483f06c7e080fc,0x47e268fc0a1f8623,0x178003f0607e0b,0x70b05e160fcbe1f8,0x107]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_l6_0 : LevelN true n105_T 6 n105_d6_0 := levelStep_fast (nl := 45) (nx := n105_x5) (decHints n105_P 61 [0xb5b4b3ba90853714,0xcbbb0bab9b8b07b6,0x2c1b1c0c2fbeb0db,0x8c7c6c2b25c4c3c0,0xdfcecdccc62b9c2,0xd2d601dacac61b0b,0xbcbc63]) n105_cfg n105_l5 n105_len5 rfl (by decide +kernel)
def n105_d6 : List (List Nat) := n105_d6_0
theorem n105_l6 : LevelN true n105_T 6 n105_d6 := n105_l6_0
def n105_x6 := toC16 n105_d6
set_option maxHeartbeats 0 in
theorem n105_len6 : 34 = n105_d6.length := by decide +kernel
def n105_d7_0 := Packed.states n105_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_l7_0 : LevelN true n105_T 7 n105_d7_0 := levelStep_fast (nl := 34) (nx := n105_x6) (decHints n105_P 42 [0xa090805030701040,0xab9b8b7b6b5b4b3b,0x1c0cfbebdbcbbb0b,0x7c6c2b5c4c3c2c1b,0x9c8c]) n105_cfg n105_l6 n105_len6 rfl (by decide +kernel)
def n105_d7 : List (List Nat) := n105_d7_0
theorem n105_l7 : LevelN true n105_T 7 n105_d7 := n105_l7_0
set_option maxHeartbeats 0 in
theorem n105_L : LowN true n105_R n105_T 8 := lowSearch n105_B n105_l7 (by decide +kernel)

def n111_T : Nat := 0xabcccfccabcccfcc
def n111_R : List Nat := [0,1,2,3,4]
def n111_E : List (Nat × Nat × Nat) := [(0,26,27),(1,0,2),(2,8,12),(3,0,8),(4,10,26)]
theorem n111_B : baseOK n111_T n111_R n111_E = true := by decide +kernel
def n111_Z : List SliceD := [(0xff00ff00ff00ff00,5,[2,4,1,0],true),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n111_Z_ok : ∀ s ∈ n111_Z, SliceProp true n111_R n111_T s := by
  simp only [n111_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 8) n111_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 16) n111_B n71_B n71_L (by decide +kernel)
  · exact mkSlice (w := 0) n111_B n85_B n85_L (by decide +kernel)
def n111_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n111_t : Tabs := (n111_C.map (mkCut true n111_Z),[(n111_T,[])],[[]],[2,3,6,7,8,9,10,11,14,15,18,19,22,23,24,25,27,29,31],[0,1,4,5,12,13,16,17,20,21,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_tp : TabsP true n111_R n111_T n111_t := mkTabsP (cutsGood n111_Z_ok (by decide +kernel)) (by decide +kernel)
def n111_PM : List Nat := [4,8,0x40,0x80,0x100,0x200,0x400,0x800,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x20000000,0x80000000]
def n111_QM : List Nat := [1,2,0x10,0x20,0x1000,0x2000,0x10000,0x20000,0x100000,0x200000,0x4000000,0x10000000,0x40000000]
def n111_C16 := toC16 n111_t.cuts
def n111_K16 := toC16 (n111_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_cfg : DagCfg true n111_R n111_T n111_E n111_t 3 4 8191 19 13 8192 (mkRep 13 19) (2^(19*13)-1) n111_PM n111_QM n111_C16 n111_K16 := mkDagCfg n111_B n111_tp (by decide +kernel)
def n111_P : List (List Nat) := [[0,1,4,2]]
def n111_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n111_d5_0 := Packed.states n111_I wBank 10 1 [0x7c3b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_l5_0 : LevelN true n111_T 5 n111_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n111_P 0 []) n111_cfg (LevelN_nil true n111_T 4) rfl rfl (by decide +kernel)
def n111_d5 : List (List Nat) := n111_d5_0
theorem n111_l5 : LevelN true n111_T 5 n111_d5 := n111_l5_0
def n111_x5 := toC16 n111_d5
set_option maxHeartbeats 0 in
theorem n111_len5 : 1 = n111_d5.length := by decide +kernel
def n111_d6_0 := Packed.states n111_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_l6_0 : LevelN true n111_T 6 n111_d6_0 := levelStep_fast (nl := 1) (nx := n111_x5) (decHints n111_P 8 [0x1e0321100]) n111_cfg n111_l5 n111_len5 rfl (by decide +kernel)
def n111_d6 : List (List Nat) := n111_d6_0
theorem n111_l6 : LevelN true n111_T 6 n111_d6 := n111_l6_0
set_option maxHeartbeats 0 in
theorem n111_L : LowN true n111_R n111_T 7 := lowSearch n111_B n111_l6 (by decide +kernel)

def n123_T : Nat := 0xbff7e0e0bff7e0e0
def n123_R : List Nat := [0,1,2,3,4]
def n123_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,19,27),(4,0,16)]
theorem n123_B : baseOK n123_T n123_R n123_E = true := by decide +kernel
def n123_Z : List SliceD := [(0xcccccccccccccccc,7,[0,2,4,3],false),(0xff00ff00ff00ff00,6,[0,4,2,1],false),(0xffff0000ffff0000,6,[1,3,2,0],true),(0xcccc0000cccc0000,5,[2,3,0],true),(0x5500550055005500,4,[4,1,2],false),(0xf000f000f000f000,4,[0,1,4],false),(0x5000500050005000,3,[1,4],false),(0xff00ff00ff00ff,5,[2,4,0,1],false),(0x4400440044004400,3,[2,4],false)]
set_option maxHeartbeats 0 in
theorem n123_Z_ok : ∀ s ∈ n123_Z, SliceProp true n123_R n123_T s := by
  simp only [n123_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n123_B n83_B n83_L (by decide +kernel)
  · exact mkSlice (w := 8) n123_B n84_B n84_L (by decide +kernel)
  · exact mkSlice (w := 16) n123_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 18) n123_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n123_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 12) n123_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 12) n123_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n123_B n79_B n79_L (by decide +kernel)
  · exact mkSlice (w := 10) n123_B n0_B n0_L (by decide +kernel)
def n123_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(3,1,3)]),(8,[]),(0,[(3,0,1)]),(0,[(1,0,1)])]
def n123_t : Tabs := (n123_C.map (mkCut true n123_Z),[(n123_T,[])],[[]],[5,6,7,13,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,31],[0,1,2,3,4,8,9,10,11,12,19,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n123_tp : TabsP true n123_R n123_T n123_t := mkTabsP (cutsGood n123_Z_ok (by decide +kernel)) (by decide +kernel)
def n123_PM : List Nat := [0x20,0x40,0x80,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x80000000]
def n123_QM : List Nat := [1,2,4,8,0x10,0x100,0x200,0x400,0x800,0x1000,0x80000,0x40000000]
def n123_C16 := toC16 n123_t.cuts
def n123_K16 := toC16 (n123_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n123_cfg : DagCfg true n123_R n123_T n123_E n123_t 12 13 4095 20 12 4096 (mkRep 12 20) (2^(20*12)-1) n123_PM n123_QM n123_C16 n123_K16 := mkDagCfg n123_B n123_tp (by decide +kernel)
def n123_P : List (List Nat) := [[7,1,2,4,3,5,0,6,9,18,13,14,17,25,15,16],[19,22,24,10,26,27,11,20,21,23,28,29,30,31,32,8],[33,34,35,36,37,38,39,40,41]]
def n123_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n123_d5_0 := Packed.states n123_I wBank 10 7 [0x1c002048e0013255,0x1672aacc37205652,0xb40dc00270aa4e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n123_l5_0 : LevelN true n123_T 5 n123_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n123_P 0 []) n123_cfg (LevelN_nil true n123_T 4) rfl rfl (by decide +kernel)
def n123_d5 : List (List Nat) := n123_d5_0
theorem n123_l5 : LevelN true n123_T 5 n123_d5 := n123_l5_0
def n123_x5 := toC16 n123_d5
set_option maxHeartbeats 0 in
theorem n123_len5 : 7 = n123_d5.length := by decide +kernel
def n123_d6_0 := Packed.states n123_I wBank 10 29 [0x5e408fd691b9323d,0x2615c4c02cbc408,0x358fd6a1b9383d00,0x195d6c1f8005e95d,0x2c0c2f0a03f0005,0x347e718f400030ae,0x4b81f1d03e2847eb,0x3f1447eb70fc6e1e,0x7084002b82a3f084,0x2b8280015c005bca,0x2a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n123_l6_0 : LevelN true n123_T 6 n123_d6_0 := levelStep_fast (nl := 7) (nx := n123_x5) (decHints n123_P 87 [0xb30b103030003a38,0x570b204ba4243833,0x491050505951b55,0x10130300330525b,0x53030300350503,0x22100150505]) n123_cfg n123_l5 n123_len5 rfl (by decide +kernel)
def n123_d6 : List (List Nat) := n123_d6_0
theorem n123_l6 : LevelN true n123_T 6 n123_d6 := n123_l6_0
def n123_x6 := toC16 n123_d6
set_option maxHeartbeats 0 in
theorem n123_len6 : 29 = n123_d6.length := by decide +kernel
def n123_d7_0 := Packed.states n123_I wBank 10 15 [0x7e298fcbd1f8983f,0x1f80a3f13c7e060,0xc47e080fc0b1fae,0x5c001f8303f0287e,0x20dc001]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n123_l7_0 : LevelN true n123_T 7 n123_d7_0 := levelStep_fast (nl := 29) (nx := n123_x6) (decHints n123_P 415 [0x1113073a836661e3,0x834b3b3222330b03,0x3533938781b2e353,0x5bb656565b5bb575,0x522db01151cb0533,0x301105386633356b,0x537b38585333eb22,0x222b0110337668b5,0x78b9b75553538b77,0x50fb8066600117ab,0x1001110c2201070,0x103030366011101,0x4221001101110322,0x3442301107353466,0x2b46641e24432227,0x9b1b442301101c55,0x1003502272442223,0x1152201011106560,0x3c3002c7001001,0xc22010115c4c0666,0xb37c310111010016,0xe250110224464642,0x1022466435732251,0x38c02e2544722501,0xc504114646401100,0xe411122e12011009,0xe20bcac0ab7b6b91,0x1e20dccc01e27e41,0x273531e423e149e1,0x5e21e41e]) n123_cfg n123_l6 n123_len6 rfl (by decide +kernel)
def n123_d7 : List (List Nat) := n123_d7_0
theorem n123_l7 : LevelN true n123_T 7 n123_d7 := n123_l7_0
def n123_x7 := toC16 n123_d7
set_option maxHeartbeats 0 in
theorem n123_len7 : 15 = n123_d7.length := by decide +kernel
def n123_d8_0 := Packed.states n123_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n123_l8_0 : LevelN true n123_T 8 n123_d8_0 := levelStep_fast (nl := 15) (nx := n123_x7) (decHints n123_P 30 [0xb9111b4b3b0ba1e6,0xeb6b11dbbe6cb225,0xab1219b2b7b22]) n123_cfg n123_l7 n123_len7 rfl (by decide +kernel)
def n123_d8 : List (List Nat) := n123_d8_0
theorem n123_l8 : LevelN true n123_T 8 n123_d8 := n123_l8_0
set_option maxHeartbeats 0 in
theorem n123_L : LowN true n123_R n123_T 9 := lowSearch n123_B n123_l8 (by decide +kernel)

def n129_T : Nat := 0xaaf3e0e0bfffe0e0
def n129_R : List Nat := [0,1,2,3,4,5]
def n129_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,22,30),(4,0,16),(5,18,50)]
theorem n129_B : baseOK n129_T n129_R n129_E = true := by decide +kernel
def n129_Z : List SliceD := [(0x5555555555555555,8,[2,1,5,4,3],false),(0x5a5a5a5a5a5a5a5a,9,[0,1,3,4,5],false),(0xffffffff00000000,8,[0,2,1,4,3],false),(0xaaaaaaaa55555555,9,[0,1,2,3,4],false),(0xf00ff00ff00ff00f,9,[0,1,2,4,5],false),(0xffff0000ffff0000,7,[5,1,3,2,0],true),(0xcccccccccccccccc,7,[0,2,5,4,3],false),(0xff00ff00ff00ff00,7,[0,2,1,5,4],false),(0xff00ff00,6,[0,4,2,1],false),(0x5555000055550000,5,[3,5,1,2],true),(0xcccc0000cccc0000,5,[5,3,2,0],true),(0x44004400,3,[2,4],false),(0xf000f000,4,[0,1,4],false),(0x50005000,3,[1,4],false),(0x5500550055005500,5,[2,1,5,4],false),(0xcc00cc00cc00cc00,5,[0,2,5,4],false),(0x4400440044004400,4,[2,5,4],false),(0x5000500050005000,4,[1,5,4],false),(0x3333333300000000,4,[0,4,2,3],false),(0xcc00cc00,4,[0,2,4],false),(0x55005500,4,[4,1,2],false),(0x3300330033003300,4,[0,4,2,5],false)]
set_option maxHeartbeats 0 in
theorem n129_Z_ok : ∀ s ∈ n129_Z, SliceProp true n129_R n129_T s := by
  simp only [n129_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n129_B n92_B n92_L (by decide +kernel)
  · exact mkMapSlice (tieRow [0,1,3,4,5] 2 0 true) n101_B n101_L (by decide +kernel)
  · exact mkSlice (w := 32) n129_B n105_B n105_L (by decide +kernel)
  · exact mkMapSlice (tieRow [0,1,2,3,4] 5 0 false) n123_B n123_L (by decide +kernel)
  · exact mkMapSlice (tieRow [0,1,2,4,5] 3 2 false) n100_B n100_L (by decide +kernel)
  · exact mkSlice (w := 16) n129_B n91_B n91_L (by decide +kernel)
  · exact mkSlice (w := 2) n129_B n111_B n111_L (by decide +kernel)
  · exact mkSlice (w := 8) n129_B n104_B n104_L (by decide +kernel)
  · exact mkSlice (w := 8) n129_B n84_B n84_L (by decide +kernel)
  · exact mkSlice (w := 16) n129_B n66_B n66_L (by decide +kernel)
  · exact mkSlice (w := 18) n129_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 10) n129_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 12) n129_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 12) n129_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n129_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 10) n129_B n71_B n71_L (by decide +kernel)
  · exact mkSlice (w := 10) n129_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 12) n129_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 32) n129_B n68_B n68_L (by decide +kernel)
  · exact mkSlice (w := 10) n129_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 8) n129_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 8) n129_B n68_B n68_L (by decide +kernel)
def n129_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(2,[(0,3,4)]),(2,[(2,3,4),(0,3,4)]),(1,[(0,2,3),(0,3,4)]),(0,[(0,3,4)]),(14,[]),(15,[]),(16,[]),(17,[]),(0,[(3,2,3)]),(1,[(2,3,4)]),(4,[(2,3,4)]),(2,[(2,3,4)]),(1,[(2,3,4),(3,2,3)]),(2,[(2,3,4),(1,0,5)]),(5,[(2,2,4)]),(4,[(2,3,4),(3,2,3)]),(4,[(3,2,3),(1,0,5),(2,3,4)]),(1,[(2,3,4),(0,2,3)]),(4,[(2,3,4),(0,2,3)]),(5,[(1,2,3)]),(2,[(0,3,4),(3,2,3)]),(4,[(2,3,4),(3,1,3),(0,2,3)]),(18,[]),(2,[(3,1,3)]),(19,[]),(2,[(0,1,3)]),(2,[(1,1,4)]),(2,[(0,1,4)]),(2,[(3,2,3)]),(2,[(3,2,3),(2,1,5)]),(2,[(0,2,3)]),(4,[(2,3,4),(0,1,3)]),(2,[(3,2,4)]),(2,[(0,2,4)]),(2,[(2,2,4)]),(2,[(2,2,4),(2,3,5)]),(2,[(2,2,4),(1,0,5)]),(2,[(1,2,4)]),(2,[(2,1,2)]),(2,[(0,1,2)]),(2,[(3,1,2)]),(1,[(2,3,4),(0,0,1)]),(0,[(3,2,3),(3,0,1)]),(2,[(1,1,2)]),(0,[(3,2,3),(0,0,1)]),(2,[(3,0,3)]),(2,[(3,0,4)]),(4,[(2,3,4),(3,0,2)]),(2,[(1,0,4)]),(4,[(2,3,4),(1,0,2)]),(2,[(3,0,1)]),(2,[(3,0,2)]),(2,[(1,0,2)]),(2,[(1,0,2),(0,1,5)]),(0,[(0,2,3)]),(1,[(0,3,4)]),(4,[(0,3,4)]),(4,[(0,3,4),(0,2,3)]),(20,[]),(2,[(1,1,3)]),(2,[(1,2,3)]),(2,[(2,1,3)]),(2,[(1,1,3),(0,2,5)]),(4,[(0,1,3),(0,3,4)]),(2,[(2,2,3)]),(3,[(3,0,4)]),(3,[(0,3,4)]),(1,[(0,2,3)]),(4,[(0,2,3)]),(2,[(2,1,3),(2,4,5)]),(21,[]),(4,[(0,1,2)]),(3,[(1,0,4)]),(4,[(2,2,3)]),(3,[(2,1,4),(1,0,5)]),(2,[(3,1,4)]),(2,[(3,1,4),(2,2,5)]),(2,[(0,3,4),(2,2,5)]),(2,[(2,1,4)]),(4,[(2,1,3)]),(4,[(2,1,3),(1,0,5)]),(2,[(2,2,3),(1,0,5)]),(4,[(0,1,3)]),(0,[(2,3,4)]),(1,[(3,2,3)]),(4,[(3,2,3)]),(4,[(3,2,3),(1,0,5)]),(4,[(0,1,2),(0,2,3)]),(0,[(0,0,1),(0,3,4)]),(2,[(2,3,4),(2,0,5)]),(5,[(2,2,3),(2,1,5)]),(5,[(2,2,3)]),(5,[(2,2,3),(2,1,5),(2,2,4)]),(4,[(3,2,3),(3,1,3)]),(5,[(2,2,4),(2,2,3)]),(0,[(0,0,3)]),(0,[(0,1,3)]),(4,[(3,2,3),(0,1,3)]),(4,[(3,2,3),(1,0,5),(0,1,3)]),(0,[(0,0,1)]),(1,[(2,2,3)]),(2,[(3,3,4)]),(4,[(2,2,3),(2,1,5)]),(2,[(1,3,4)]),(2,[(0,3,4),(2,1,5)]),(2,[(0,3,4),(1,2,5)]),(4,[(3,0,2),(0,3,5)]),(4,[(0,2,3),(1,0,5)]),(4,[(0,2,3),(1,1,5)]),(4,[(0,2,3),(2,1,5)]),(1,[(0,2,3),(1,0,5)]),(4,[(2,2,3),(0,2,3)]),(1,[(0,2,3),(2,0,5)]),(2,[(0,3,4),(1,1,5)]),(0,[(3,0,1),(0,3,4)]),(4,[(0,2,3),(3,1,2)]),(0,[(0,0,1),(0,3,4),(1,2,5)]),(0,[(0,0,1),(0,3,4),(2,3,5)]),(4,[(3,1,3),(0,2,3)]),(4,[(0,1,3),(0,2,3)]),(1,[(0,2,3),(2,1,5)]),(1,[(0,0,1),(0,2,3)]),(4,[(0,2,3),(3,0,5),(1,0,1)]),(3,[(3,0,2),(0,3,4)]),(4,[(3,0,1),(0,2,3)]),(4,[(1,0,1),(0,2,3)]),(4,[(1,0,1),(0,2,5),(0,2,3)]),(2,[(2,2,4),(0,3,4)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(1,[(3,0,1)]),(1,[(1,0,1)]),(4,[(3,1,2)]),(3,[(2,2,4)]),(4,[(2,2,3),(0,1,2)]),(6,[(1,1,2)]),(1,[(1,0,3),(0,2,5)]),(3,[(2,2,4),(2,3,5)]),(2,[(1,1,3),(3,4,5)]),(1,[(0,1,2)]),(0,[(3,0,1)]),(0,[(0,0,1),(1,2,5)]),(4,[(3,0,1)]),(3,[(0,2,4)]),(2,[(0,1,3),(1,2,5)]),(2,[(0,1,3),(2,2,5)]),(0,[(0,0,3),(2,1,5)]),(0,[(0,0,1),(0,0,3)]),(1,[(2,1,3),(1,0,5)]),(1,[(2,1,3)]),(1,[(2,1,3),(2,2,5)]),(1,[(0,1,3)]),(1,[(3,1,3)]),(4,[(3,1,3)]),(4,[(3,1,3),(2,2,5)]),(1,[(3,1,3),(1,0,5)]),(2,[(3,2,3),(1,1,5)]),(3,[(2,1,4)]),(2,[(2,2,3),(2,4,5)]),(2,[(2,2,3),(1,4,5)]),(4,[(2,1,3),(3,0,2)]),(4,[(2,1,3),(1,0,5),(3,0,2)]),(4,[(2,1,3),(1,0,2)]),(4,[(2,1,3),(1,0,5),(1,0,2)]),(3,[(2,1,4),(2,3,5)]),(4,[(2,1,3),(2,2,5)]),(1,[(1,1,3)]),(4,[(1,1,3)]),(1,[(1,1,3),(0,2,5)]),(4,[(1,1,3),(0,2,5)]),(2,[(1,2,3),(0,4,5)]),(3,[(0,1,4)]),(4,[(3,1,2),(0,1,3)]),(0,[(0,1,3),(0,0,1)]),(4,[(0,1,2),(0,1,3)]),(4,[(3,0,2),(0,1,3)]),(4,[(3,0,2),(0,1,3),(1,0,1)]),(4,[(0,1,3),(1,0,2)]),(4,[(3,0,1),(0,1,3)]),(4,[(0,1,3),(1,0,1)]),(0,[(0,1,3),(0,0,1),(1,2,6)]),(0,[(0,1,3),(0,0,1),(2,3,6)]),(4,[(1,0,1),(0,2,5),(0,1,3)]),(1,[(3,1,2)]),(4,[(0,1,2),(1,4,5)]),(3,[(0,1,2)]),(2,[(1,0,3)]),(2,[(1,0,3),(3,4,5)]),(2,[(1,0,3),(0,4,5)]),(4,[(3,0,3)]),(4,[(3,0,3),(1,0,1)]),(4,[(1,0,1),(0,2,5),(3,0,3)]),(4,[(3,0,3),(2,1,5)]),(4,[(1,0,3)]),(4,[(1,0,3),(0,2,5)]),(4,[(1,0,3),(0,1,5)]),(4,[(3,0,2),(1,0,3)]),(4,[(3,0,2)]),(4,[(3,0,2),(1,0,1)]),(4,[(1,0,1),(0,2,5),(3,0,2)]),(4,[(1,0,2)]),(4,[(1,0,2),(0,3,5)]),(3,[(3,0,2)]),(4,[(1,0,1)]),(0,[(0,0,1),(2,3,5)]),(0,[(0,0,1),(0,3,5)]),(4,[(1,0,1),(0,2,5)])]
def n129_t : Tabs := (n129_C.map (mkCut true n129_Z),[(n129_T,[])],[[]],[5,6,7,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,37,38,39,45,46,47,48,49,52,53,54,55,57,59,61,63],[0,1,2,3,4,8,9,10,11,12,30,32,33,34,35,36,40,41,42,43,44,50,51,56,58,60,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_tp : TabsP true n129_R n129_T n129_t := mkTabsP (cutsGood n129_Z_ok (by decide +kernel)) (by decide +kernel)
def n129_PM : List Nat := [0x20,0x40,0x80,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x80000000,0x2000000000,0x4000000000,0x8000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def n129_QM : List Nat := [1,2,4,8,0x10,0x100,0x200,0x400,0x800,0x1000,0x40000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x4000000000000,0x8000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def n129_C16 := toC16 n129_t.cuts
def n129_K16 := toC16 (n129_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_cfg : DagCfg true n129_R n129_T n129_E n129_t 221 222 134217727 37 27 134217728 (mkRep 27 37) (2^(37*27)-1) n129_PM n129_QM n129_C16 n129_K16 := mkDagCfg n129_B n129_tp (by decide +kernel)
def n129_P : List (List Nat) := [[5,8,21,7,19,10,2,0,20,18,17,9,4,12,84,38],[14,6,82,1,72,11,13,3,53,113,85,15,81,87,28,110],[109,80,39,222,47,678,22,948,43,67,54,41,101,224,102,25],[143,65,223,79,44,227,232,91,144,64,24,97,225,226,228,233],[238,32,231,236,237,241,16,60,59,230,239,293,304,376,383,83],[229,235,243,246,249,256,275,291,377,463,146,240,257,259,278,297],[155,471,31,37,244,248,250,255,258,290,298,303,308,390,398,172],[105,123,621,23,78,75,941,234,247,251,252,262,270,104,289,299],[310,319,320,321,322,334,342,343,202,71,378,379,393,95,454,464],[118,467,468,472,473,474,475,486,492,514,524,592,613,614,629,142],[52,242,245,253,260,261,263,265,266,271,272,274,276,280,282,283],[284,286,288,296,300,302,318,331,339,341,347,348,357,369,370,76],[391,416,439,442,73,469,470,478,491,516,517,563,569,582,611,615],[625,626,627,628,658,660,42,68,254,264,267,268,279,281,285,301],[149,305,309,315,329,332,335,344,350,362,364,366,371,373,385,387],[389,392,399,400,401,402,403,407,408,409,410,411,413,417,419,422],[424,426,427,430,431,432,434,441,444,447,453]]
def n129_d4_0 := Packed.states xRoots6 wBank 10 20 [0x2035202140303cf0,0x60781a880060787,0x440031b80f3c02a0,0x2012001504c0180a,0x2803014f00980301,0x6a2075806029e07,0x571014f021803014,0x32200189c029e001,0x35c89a0a8030140,0xc900067601e780,0x303c3a3880303c3a,0x24150060780c880b,0xd732682a16c0f3,0x76806079e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l4_0 : LevelN true n129_T 4 n129_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n129_P 0 []) n129_cfg (LevelN_nil true n129_T 3) rfl rfl (by decide +kernel)
def n129_d4 : List (List Nat) := n129_d4_0
theorem n129_l4 : LevelN true n129_T 4 n129_d4 := n129_l4_0
def n129_x4 := toC16 n129_d4
set_option maxHeartbeats 0 in
theorem n129_len4 : 20 = n129_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n129_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 20) (nx := n129_x4) hs n129_cfg n129_l4 n129_len4 rfl
def n129_d5_0 := Packed.states xRoots6 wBank 10 32 [0x70c4f200c0f034f0,0x540181e2a9e40181,0xc0f3680303c3a3,0x48204c0180a78054,0xc053c02604c0500,0x190e0281a9810a0,0x51000c050e80d4c0,0x6804880540180a06,0x7014314c0030140,0x60380a2aa60018,0x54600301c050e928,0xa199e4150060380,0x3c8ee00c053c8030,0x180a89006029de,0x408600c053682a00,0x2700a7a0060280c7,0xda00c560e8ea04c,0x2806059f0150062b,0x1800c0b0e80d4a08,0x66c8540181606a,0x109803008c90a826,0x42806789d40197,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l5_0 : LevelN true n129_T 5 n129_d5_0 := n129_g5 (decHints n129_P 36 [0x2d7d10f10f2d7d8c,0x51f30f8cadad20f8,0xf70fade0f2d20f7d,0xfe0f40fbd70fbd70,0x20f2d7d8cc3fbd40,0x8c30fad]) (by decide +kernel)
def n129_d5_1 := Packed.states xRoots6 wBank 10 32 [0x30e80d484eb00cb9,0x540000606a220000,0x110e121803034d90,0x65b0062717200006,0x80303cbf3c85b03,0x324200006078749,0x4000e8e3000030e8,0x7a2415006031b22d,0x3019110a80000c0,0x542d80069854000,0x7018f02180313cda,0x642d806079e40181,0x3b4033c40303cf03,0x23818a7881e5b000,0x50003c8653d00002,0x1a82800ba1807,0x42d1c40d334190b4,0x2060c85a0000c82,0x12019240642d0500,0x8e0628000e0,0x189d00066058c5,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l5_1 : LevelN true n129_T 5 n129_d5_1 := n129_g5 (decHints n129_P 23 [0xf61fbde0f2d7d51f,0xf40f90f80f90f80,0xa0f02ff0f50ff0f5,0xf61ff0f90f50f80f,0xa0]) (by decide +kernel)
def n129_d5_2 := Packed.states xRoots6 wBank 10 19 [0x401914000ec070f4,0xc6a8320003,0x1709510014000d31,0x6391e8202ea43944,0x1c058024106e08,0xdc0e1e8798fc0,0x8829c00114a3394,0x41ca7a0002e9ca00,0x65000f32d8001748,0x148441cabb000521,0x235045068a33d000,0x8a0d00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l5_2 : LevelN true n129_T 5 n129_d5_2 := n129_g5 (decHints n129_P 0 []) (by decide +kernel)
def n129_d5 : List (List Nat) := (n129_d5_0 ++ (n129_d5_1 ++ n129_d5_2))
theorem n129_l5 : LevelN true n129_T 5 n129_d5 := (LevelN_append n129_l5_0 (LevelN_append n129_l5_1 n129_l5_2))
def n129_x5 := toC16 n129_d5
set_option maxHeartbeats 0 in
theorem n129_len5 : 83 = n129_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n129_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 83) (nx := n129_x5) hs n129_cfg n129_l5 n129_len5 rfl
def n129_d6_0 := Packed.states xRoots6 wBank 10 32 [0x604c0f034f40707e,0x680181e5d0060797,0x140d3c02604c053,0x980a068048a006,0x1c053e00301c053f,0x7b0140180a7d0060,0x405154f200003014,0x51f40190e029f401,0x2a00c05368030143,0x46d0000180a790,0x33d8053d4be00c05,0x260280c7a0260286,0x4cf62f005294b60,0x18ac5d0062b17c,0x2c0d3e00302c113e,0x75006170167c0060,0x40b154fa00c0b060,0x59b4018161d1d401,0x302c893682a00c0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l6_0 : LevelN true n129_T 6 n129_d6_0 := n129_g6 (decHints n129_P 68 [0xd920f10f2d8c7d8c,0x4b4ad4451f8430fa,0xf4b4bbd70fe0f88c,0xf61f4c3f40f30f40,0xf0f5d0df50f90f80,0xf10f02fe0f61f2d,0xfa0f90fbd20f80f7,0xf92f40fa0f71f866,0x8cd3f81f76f71f50,0x10f2ddc0df91fa2f,0x91f81f20fa2f76f]) (by decide +kernel)
def n129_d6_1 := Packed.states xRoots6 wBank 10 32 [0x200c113644100cb9,0x46c800018227885,0x3342600cb900c110,0x2428065c84c09804,0x1c0d3e4031540d3c,0x6c8061d01a7c8064,0x3034f10a803034,0x29f20181a011b200,0x301c3a3a40301c5,0x1126c8540180e6c8,0x439403110b900c07,0x62bb8065c8000988,0x3a29c0000c2e3,0x2018665d8061a172,0x303cf600c062f,0x16e00006031ea0,0x45f0500000cf316c,0x1dc019767c0be7b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l6_1 : LevelN true n129_T 6 n129_d6_1 := n129_g6 (decHints n129_P 45 [0xfe3f30fe3f4b2fad,0xfd9f86ff3fd3f51,0xfbdb2fc2fa2f70fe,0xc2f8c86f12fa1f91,0x1f4c0df40fe3fa1f,0xf2c0df80f3c0df6,0x2fd2f4bd2f4bd2f9,0xfbb96fa6f96f50f2,0x4c0dff0]) (by decide +kernel)
def n129_d6_2 := Packed.states xRoots6 wBank 10 32 [0x33bcbb00003154f3,0x7471800018747580,0xa80000cdb000030,0x6021a615000019a6,0x609b2180326c2a00,0x5c8000191269806b,0x40000c0f3c803018,0x6798000180c78,0x1b000033c0f316c0,0x17a7c0064d9ee019,0x63d000070b604c4e,0x6c0794a5b0260780,0xf12dc1404c0f3,0x1c00c7a8007c94e,0x645f050000e0f300,0x638007d14ebd0beb,0x24d50006f008,0x123813a2f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l6_2 : LevelN true n129_T 6 n129_d6_2 := n129_g6 (decHints n129_P 48 [0x10f02f22f2dc80df,0x4f380dfc2f380df,0xf280df20fe9fb6f,0xfd6f280dfa1fc6fa,0x12f66fd01df0aff9,0xf6fe6f14f8c6f71f,0x6f14f111dfd6f04f,0xdf0afe9fe6ff9fb,0x14f22f92fbbf6fc8,0xb1fb1f07f07f]) (by decide +kernel)
def n129_d6_3 := Packed.states xRoots6 wBank 10 32 [0x602402334c10249d,0x46c8001d8127884,0x2416009050ec090,0x63b8000488872800,0x9354005f0b35e,0x32978000ca5b9840,0x40227400194b53c8,0x18465f0007d94e32,0x76014a62f97d1fc7,0x1f80796c02818031,0x6000c02d400300b7,0x7cbf0be07818031e,0x67008c70d40f2,0x2029f410800339cc,0x14b63f4052d88a00,0x7b06a0380a7e1fc0,0x405018f500035014,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l6_3 : LevelN true n129_T 6 n129_d6_3 := n129_g6 (decHints n129_P 6 [0x1df3b17f17f3bb1f,0x51]) (by decide +kernel)
def n129_d6_4 := Packed.states xRoots6 wBank 10 32 [0x7014be09805008c7,0x520914e2700a5b9f,0x3d42907c975fc5f0,0x4148785b05200986,0x55800a4970a41c2d,0x5e86a2b17c14b025,0x4000d40f3d835018,0x6a798001a80c7a,0x217c00400a70500,0x5a0006073b062fb,0x60f0302d800404a7,0xa2fb08378341816,0x37400048a76185f6,0x216800678321681a,0x10970642d000c706,0xca044b8326]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l6_4 : LevelN true n129_T 6 n129_d6_4 := n129_g6 (decHints n129_P 11 [0xf32f224f3b92f30f,0x3b2af27f32f1a]) (by decide +kernel)
def n129_d6_5 := Packed.states xRoots6 wBank 10 32 [0x423c4017c2d1c48f,0xe1680e0f99a168e,0x3101f25c2d0001f3,0x67385a0000206a4a,0x1019250b40022,0x16828000029185a0,0x1929c9e29c122b8,0x39500914e5383e4f,0x472a01f25c192a09,0xe20911e0c800091,0x7c1231c740488f,0x4a008240682e9480,0x48e7000010480d4,0x8240324a36800,0xc14000010492300,0x918a638000f0247,0xaf0001240cc7000,0x70000901a7384c09,0x881229c23048a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l6_5 : LevelN true n129_T 6 n129_d6_5 := n129_g6 (decHints n129_P 10 [0x4f3b24f32f24f1af,0x380df3b2af27f2]) (by decide +kernel)
def n129_d6_6 := Packed.states xRoots6 wBank 10 32 [0x7048062b420048a7,0x240118e040000918,0x39c3200012394000,0x900c728000900c,0x54e305000048e300,0x4e8324613a000240,0x4190980137587004,0x6a2a0c8020682e8c,0x1034dd064000040,0x26c8328213a388,0x50646d000d70643b,0x289832000020322,0x7c0645419050000,0x20fa2600002,0x798817c001d09705,0x2f8440f92e1183e4,0x8c2d42007c97624,0x26a9180113a00,0x11c09d1780]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l6_6 : LevelN true n129_T 6 n129_d6_6 := n129_g6 (decHints n129_P 9 [0xdf27f1af32f37f3b,0x47f47f2af280]) (by decide +kernel)
def n129_d6_7 := Packed.states xRoots6 wBank 10 32 [0x17c013ccc10049d,0xe4e84c008046680,0x6285f01c66274400,0x2011b200076009e2,0x1058024143b00,0x3302c4e8800b13a0,0x49b3d40000444394,0x82a7ca0a3f04000,0x7905001018f90c80,0x2031ea0082a031,0x548c080040637400,0x20d1ec000020202,0x4f30008d2dc000,0x7a8004694e00084,0x54400009f0000118,0x10802798420080c7,0x4f30040f018f5050,0x38008296c0a00207,0x8b018b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l6_7 : LevelN true n129_T 6 n129_d6_7 := n129_g6 (decHints n129_P 6 [0x3af3b3af57f2b57f]) (by decide +kernel)
def n129_d6_8 := Packed.states xRoots6 wBank 10 32 [0x54c4140c80000531,0x9aa190000082,0x4d0001d4013ccc20,0x403268000020e00c,0x1019310000123,0x20a80c988280,0x1150200000406454,0x98c990000080c01,0x5064c8140000,0x22600002c59e60a0,0x1009130201400001,0x6ac60005b8280000,0x1000025c00004683,0x42fb1a2f8003312e,0x41a3c88d068b663,0x212e200084b8840,0x4082889728877198,0x38805112e200b84e,0x1040231c4063c9,0x4c0e804668]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l6_8 : LevelN true n129_T 6 n129_d6_8 := n129_g6 (decHints n129_P 15 [0xdf37f67f47f770df,0xf34f77f34f77ff11,0xc1fe2fe2f1257]) (by decide +kernel)
def n129_d6_9 := Packed.states xRoots6 wBank 10 32 [0x6074bd00044074e5,0x6c0020e5b20e3f09,0x69008c70941a2,0x4011ac000d2031ca,0x70b60007021c0e06,0x11ac100785b0441,0x7f17c232f8000f0,0x8be130000118ec8,0x2a4063959217d9,0xe0e1e8038385e0,0x23d8071241a3d000,0x7cc98465f0840383,0x420230c4f61c8a62,0x647978118e4189ec,0x40232f823180bc08,0x230c05e88c2717a4,0x881c2d8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l6_9 : LevelN true n129_T 6 n129_d6_9 := n129_g6 (decHints n129_P 8 [0x21df1e3b547fb1f5,0x3b4]) (by decide +kernel)
def n129_d6_10 := Packed.states xRoots6 wBank 10 32 [0x56502225c22110a7,0x685cb2a3f8443416,0x34caa0001e34c1e0,0x63883c4d9540f008,0x1e31cd30787426,0xf00c7883c031720,0x41e26d960789b000,0x324a0b030031dacb,0x1606123000160600,0x1e80e02c5e028000,0x6018024140007016,0x280002c0120e0002,0x54e30006a008c70,0x2716ecc0fa000d4,0x68332d8081389f00,0xd1e4050920d1ec0,0x1092d9091f842028,0x1561012e10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l6_10 : LevelN true n129_T 6 n129_d6_10 := n129_g6 (decHints n129_P 3 [0x3b01f01f]) (by decide +kernel)
def n129_d6_11 := Packed.states xRoots6 wBank 10 32 [0x5080c82cc20664b5,0x239e60008e031e,0x501c2f90a1f4140,0xe0627b0385f97c,0x10e70001c010e600,0x5f0d603172000ae0,0xb6070312f875070,0x596c140385b03802,0x2278080709e0702,0xc5b0ae4717c0e0,0x114b5000452dc1a,0x2e96a000ba5b80,0x3c682d4211a0b50,0x192798008516a,0x70f600075070f605,0x385f9ec0a0000,0x1601c2d8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l6_11 : LevelN true n129_T 6 n129_d6_11 := n129_g6 (decHints n129_P 13 [0xe3b721df3b621df,0xf44ff2f42f87f24f,0x67f97f67]) (by decide +kernel)
def n129_d6_12 := Packed.states xRoots6 wBank 10 30 [0x1c3581c164b6,0x1c7b0000e0046b01,0x500015cf3000572,0x359a6000d6031e2,0x58001ad9b34d9a00,0x4e0004b8006518c7,0x68678f50019d25d,0x1485a8005216e00,0x5542c770005c2d40,0x108592e040002e1,0x6114022744528cbd,0xa0d16c24834011a,0x680235845068b41,0x46a88a518087a884,0x74bd2207f1140400,0x612e2e9105e9e82,0x149]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l6_12 : LevelN true n129_T 6 n129_d6_12 := n129_g6 (decHints n129_P 23 [0xb87fa7f4af42f01f,0x3f3ba60df3b883b3,0xb87f03f11f11f2b0,0x44ff2f42f11f3]) (by decide +kernel)
def n129_d6 : List (List Nat) := (((n129_d6_0 ++ (n129_d6_1 ++ n129_d6_2)) ++ (n129_d6_3 ++ (n129_d6_4 ++ n129_d6_5))) ++ ((n129_d6_6 ++ (n129_d6_7 ++ n129_d6_8)) ++ ((n129_d6_9 ++ n129_d6_10) ++ (n129_d6_11 ++ n129_d6_12))))
theorem n129_l6 : LevelN true n129_T 6 n129_d6 := (LevelN_append (LevelN_append (LevelN_append n129_l6_0 (LevelN_append n129_l6_1 n129_l6_2)) (LevelN_append n129_l6_3 (LevelN_append n129_l6_4 n129_l6_5))) (LevelN_append (LevelN_append n129_l6_6 (LevelN_append n129_l6_7 n129_l6_8)) (LevelN_append (LevelN_append n129_l6_9 n129_l6_10) (LevelN_append n129_l6_11 n129_l6_12))))
def n129_x6 := toC16 n129_d6
set_option maxHeartbeats 0 in
theorem n129_len6 : 414 = n129_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n129_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 414) (nx := n129_x6) hs n129_cfg n129_l6 n129_len6 rfl
def n129_d7_0 := Packed.states xRoots6 wBank 10 32 [0x30140d3d01303cbe,0xa5f0260380a7e02,0x14fe00c052e8030,0x400026029ec05026,0x4c562f8130140237,0x69f809816089f80,0x130b80b3f01302c,0x700605974018165f,0x4104cbd04c0b060e,0x26089ea018225c8,0x32f4130440237400,0x1a7a806069721302,0x4c0d008dd000130,0x20180e5c8060397a,0x54030b8b904c442f,0x3fa1a3f8000985c7,0xe87f21c7f154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_0 : LevelN true n129_T 7 n129_d7_0 := n129_g7 (decHints n129_P 230 [0x99880df10f2d7d8c,0x2497d9b920f99249,0xe0f51f930f9b44ad,0xf4351f2272deb0df,0x10f4884bd70f5d0d,0x444b4e0fad1e4248,0xf4b80f61fc3f40f,0x70ff0f50f4b44b49,0x66f90fbda0f8302f,0x76f92f71f50f30f1,0x2da2fd3f7d0b281f,0x91fdc0df081f792f,0xd3f581f58876f10f,0xf3fe3f5b2f5a2f55,0x22e4d9f91f1e586f,0xbc2f81f2224b2d9f,0x12fa1f12fbb2a1fb,0x96f4422f9d2f720f,0x8ad48444b4d2f1e4,0xe9fb6f04fa6f4d3f,0xdad6f4b44b4c6f4b,0xfd6f30f22f0bc6f7,0xdf4c0df2251fbb0d,0x54b1e42555e0fbb0,0x514fd01df0af5f9f,0xab4b4b9bf6fe6f1e,0xb442111df4baba2f,0xe4b07f4bec44e6f4,0x741b16707ff6fec1,0xb1f61416]) (by decide +kernel)
def n129_d7_1 := Packed.states xRoots6 wBank 10 32 [0x300c8927c2a00c9f,0x76050065d8200197,0x2dc0000cbf00c182,0x64f8060216e00006,0x34bb00c0227c0800,0x43976018aa5d8068,0x326c030e8bb00c,0x65d8064493615,0x3010b3000032cc0,0x601136040064d8,0x227c00258b74387f,0x6a3f8261a17a4b00,0x2f59f1fc130ccbf3,0x6079ec528fe0980c,0x4c063d40004]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_1 : LevelN true n129_T 7 n129_d7_1 := n129_g7 (decHints n129_P 234 [0x1b24bb9b61c2f52f,0x11df017f70f1a0df,0xdf32fbd3d2d91f25,0xf27fa1fa1af3dc80,0x80df37f15bb1f02a,0x57f147fbb510c29c,0xd0df44bec2412f56,0xf9fa6fb2f40f3afc,0xf17f4c3fbd0df67f,0xc4b424becf11df04,0xfb6fe3f61fad0dfe,0x2f80f52f34f77f0a,0xafc2f52fececf3f5,0xecec5afd01dfe9f5,0xc421dfc1fe2f4b4b,0x4bec0e4bec01fece,0x4b86fab4b4b621df,0x721df4b14f4b4bbb,0x587f490f3d10f84b,0xf3d4e2f77f67fc6f,0x7f55f2f5a1f55542,0xfc1f34f597f44f50,0x245852e45544721d,0x4b554b421df44b45,0xf5554b4b5bb5554b,0xca7fec554b554b4a,0xf55550fa30df54be,0x7f540a71e5d6f512,0x2f03ff0f0a0df8b1,0x2fa0f71647511df0,0xaf811f66f08c87f3,0x31df231df42f1af6,0xf2f27f6afa880df3]) (by decide +kernel)
def n129_d7_2 := Packed.states xRoots6 wBank 10 32 [0x7000a52dc00438b7,0x6a0497c0a000099e,0x1fda01fc350e0be0,0x4f9f23fb443fb42,0x60bd6903827da30e,0x1c17e1c02c5e80e1,0x42dc000e0b7000,0x40044f8101c13e1c,0x3701c802f5a51fc3,0xfe400044f800401,0x30089f000cb2dd0f,0x585b9f43fb4c3f99,0x89f000ac2dc102,0x3503fb4e3f958]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_2 : LevelN true n129_T 7 n129_d7_2 := n129_g7 (decHints n129_P 48 [0xf331df231df11f4a,0x61cb62cb67713f37,0x5b7af03b206cb7af,0x1df10c731df54f6c,0x16800ba6931df183,0xa31df0a8ba31df07,0xb]) (by decide +kernel)
def n129_d7_3 := Packed.states xRoots6 wBank 10 32 [0x7168042dc00168b7,0x7c2d0044f8102d13,0x1fda9024b708c092,0x60113e000de5bb54,0x78093d4cc024bd1b,0x5e87c048046e8001,0x409044173e441024,0x8046e800048227a,0x3d12000024f50241,0x1ba2f0124e93e049,0x5098092f44802402,0x1a011ba00012069e,0x3d40001c093d4090,0x38126e80e04808,0x24b701c09008dd02,0xb1ea1d8125c8440,0x4090580237400024,0x48885e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_3 : LevelN true n129_T 7 n129_d7_3 := n129_g7 (decHints n129_P 46 [0xdf0ba88af8af1687,0x9c31df82949b9c31,0xba64f9b7fd31df9b,0x4f288244000a64f0,0x84f94f74f84fab87,0x9b341df94f]) (by decide +kernel)
def n129_d7_4 := Packed.states xRoots6 wBank 10 32 [0x5024bd0002e024f5,0x563f800048c27a99,0x24332fc090d0bd6,0x25eb583f8d80497a,0x407f080092dcce02,0x21e5b8120317a8,0x400440b76b4002dc,0x1000049ea0035c5b,0x93dc00024063d43,0x10000126b828000,0x56bc7f00009008d7,0x12020046b95a0497,0x27c0033cb76c07f0,0x3e96e888fe67804,0x74651fc7d0089f00,0xca3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_4 : LevelN true n129_T 7 n129_d7_4 := n129_g7 (decHints n129_P 44 [0xb7441df39b341dfa,0x7ba11f83b708c773,0xa641dfa31df541df,0x794f8af0731df54f,0x1df741df0e3b7204,0xfbb29af223b3b284,0xa41d]) (by decide +kernel)
def n129_d7_5 := Packed.states xRoots6 wBank 10 32 [0x72fc071ccbf3ec7f,0x44f8003996e3984,0x6c47f144502f8730,0x5b8002816ed90fe,0x89f0205027c5001,0x5a0fed98185b8a00,0xd00089f000d02dd,0x700a061ec078185f,0x273f8070140c3f80,0x28187b00a060,0x6030be0140c008de,0x87b000058187b0a,0x200b030de02c0c0,0x6da8fe05818011bc,0x30b72f00c2f9b61f,0x14c3f9220]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_5 : LevelN true n129_T 7 n129_d7_5 := n129_g7 (decHints n129_P 41 [0xaaf3b3bc7f03b3b7,0x9af741df53bd41df,0x1673b7a41df5c7f0,0xb12baf221ca4f48b,0xa4f0b8bcb60001c2]) (by decide +kernel)
def n129_d7_6 := Packed.states xRoots6 wBank 10 32 [0x70880c2dc23030be,0x185b83c06176890f,0x30062fd131fc200,0x6002225b8180a976,0x5c0044cb73f0002d,0x1e061ec0036e5,0xc3cc00030063dc,0x38000602a7982800,0xc008d702000030d,0x1080617cdc0fe000,0x10c0b703004008d7,0x72000027bb723f87,0xe4252dc82004bf0,0x2070046b9040716e,0x7c00344b76e87f0e,0x721197c688044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_6 : LevelN true n129_T 7 n129_d7_6 := n129_g7 (decHints n129_P 38 [0xf3bcb607cb6aaf8b,0x56c5b1c051df27ba,0x1cc7fa251df151df,0x4f870dfd7f2051df,0xaa870df731dfd7f5,0x1b0df043b28b]) (by decide +kernel)
def n129_d7_7 := Packed.states xRoots6 wBank 10 32 [0x70e4222dc39118bf,0x783f8721996edd8f,0x2ddbd1fc39080b76,0x61c800011ae1c80c,0x7c7f2080227dbe1f,0x690044f8006916ed,0x9f000d32ddc01fc,0x797c1080a5f1a601,0x3f4547f4507f0840,0x16e0701e5b802079,0x42dc1b03cb703c0d,0x565b8500796e0780,0x89f0200f27c0f0,0x3396e4200a5f01e,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_7 : LevelN true n129_T 7 n129_d7_7 := n129_g7 (decHints n129_P 43 [0x1310078c3b503b07,0xb6451df15ba961a,0xa7da4e7f160b8c77,0xb4f9b093c376a]) (by decide +kernel)
def n129_d7_8 := Packed.states xRoots6 wBank 10 32 [0x619c0227c0019ca7,0x1c029ec17802029f,0x3d82f0140d3d82f0,0x44500a5f05e0d80a,0x142b3d82f0a0053d,0x1a80a5f3823f85e0,0x401014fd014302dc,0x296e00002029ee03,0x3703805008d70940,0xa068046b84c029,0x52f8721fd16014be,0xa5b88c0297e1180,0x8d720c052dc220,0x20297ce10fe0d80a,0x14332dc050d0bf14,0x7b0400296e8b8fe0,0x8400014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_8 : LevelN true n129_T 7 n129_d7_8 := n129_g7 (decHints n129_P 62 [0x4f010a9c4f299899,0x1df33951df43cafb,0x7f1b48b3373cafa5,0x8ff7f2708f4f7f2e,0xbdaf20f957d51df0,0xa0dfa4f0330fdaf0,0x7f51df1b0b97a4ff,0xc4fa702f061df]) (by decide +kernel)
def n129_d7_9 := Packed.states xRoots6 wBank 10 32 [0x535c05018b7,0x46b800028046b81,0x2dc051d8b7014040,0x63f85e0915e4900a,0x742f07c9f7107f70,0x5f914009768c0025,0x4b70a4012dc29004,0x50225db8a3f8028c,0x374687f0a4112dc8,0xfe178785f052071,0x77187f0a40d2dcfd,0x205ba363f8521716,0x3f87f06c292dc290,0x63b95ee40fee38fe,0xb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_9 : LevelN true n129_T 7 n129_d7_9 := n129_g7 (decHints n129_P 60 [0x9b0d51dfbafa0f7,0x7161df191790bb4f,0x1361df261df16116,0xf03b80caf1a0df8b,0x61df361dfd4f161d,0xf1318f30819c0df4,0x6a18fa7951df230d,0x7a51df690dfa28b7,0x13ba]) (by decide +kernel)
def n129_d7_10 := Packed.states xRoots6 wBank 10 32 [0x21fc29128b77247f,0x7e618fe148965bb9,0xacb70a0292dd1c1,0x26196e14a345b852,0x2c292dc2946cb70a,0x14b985b8528e16ee,0x47f7387f0a5cd2dc,0x165d95c0597ce7,0xb2f9d21fdd11fdd,0xee8e8fee98fe288,0x1044bb004a12ed1d,0x340597c108165f14,0x158bf7507f3d87f0,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_10 : LevelN true n129_T 7 n129_d7_10 := n129_g7 (decHints n129_P 40 [0x61df61603b078c66,0xf690dfa2a461dfa6,0xa60861df5761dfd4,0xf70b7740b0b9a776,0x961df3b3b71]) (by decide +kernel)
def n129_d7_11 := Packed.states xRoots6 wBank 10 32 [0x22bc3502cbe7547f,0x16758160f93e0582,0x2caf7587f134010,0x6eb8fe578165f1a8,0x2cbe4787f1780b27,0x1d8165dbb03f8780,0xb060e70780b2ec,0x395e058300119e00,0x760000b010e702c7,0x16021ec10800059,0x527cd50200b3781a,0xe5e86a0f93e0c86,0x7647f0d4162f4350,0x25b8001a97eed0fe,0x549f0d4042dc000d,0x101]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_11 : LevelN true n129_T 7 n129_d7_11 := n129_g7 (decHints n129_P 42 [0x507875961dfe7f04,0xbec600ba3a70ba50,0xf167425f7fbb0df4,0x61df3deaf08f3de7,0x54d61df5fafb]) (by decide +kernel)
def n129_d7_12 := Packed.states xRoots6 wBank 10 32 [0x70643827c350089f,0x3a208025e8700f93,0x44173e419004113,0x46e800008227a802,0x44b71047f0041100,0x1816e00a3e4f8000,0x41f27c1910c9f10c,0xfe900feed8fe21,0x4347c9f7704327d0,0x860216e000865b8,0x710c2b2dc2810cb7,0x3e218044f8102193,0x2c00105cfb064b02,0x20097e58000009ee,0x643027c2d0c0bf77,0x3e1813e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_12 : LevelN true n129_T 7 n129_d7_12 := n129_g7 (decHints n129_P 40 [0xf171646a6252fcb5,0x610bf610166c0d,0xf61df6610c15b0bf,0x8f3b24f3b6071df1,0x2b6c0df2]) (by decide +kernel)
def n129_d7_13 := Packed.states xRoots6 wBank 10 32 [0x5cfb00430034f5,0x7e00002181ee0086,0x2dd011fc8b1fdde1,0x5b8600696e07060,0x409f0c0042dc000c,0x1a17a180044f8101,0x43f2bc012c49f004,0x487e4f87e0915e16,0x3d77c7f0fc1f27c1,0x3c03f8683f87e1a1,0x127de10fc9f0487f,0x85b8001f96e1f96,0x89f0203f27c3f0,0x20f93e0c85a4f87e,0xb401034fd0b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_13 : LevelN true n129_T 7 n129_d7_13 := n129_g7 (decHints n129_P 68 [0xb3b41b28f1d490df,0x8f07b7b1bf738f03,0x760fe4f2471df3b3,0xf90df72bf16f90df,0xf90df7771df671df,0xf61f90df21f6143b,0xfd1f611610c15b21,0x1dfc71df05ff4f48,0x81df631fe71dfd7,0x4bf281df2b3bfdb1,0x481dfd1f24f1]) (by decide +kernel)
def n129_d7_14 := Packed.states xRoots6 wBank 10 32 [0x4004bd0b407004ed,0x27385a00002778d,0x2dcc4004b70b4000,0x65f3c40093e00a04,0x38012f43f1fc0129,0x540025b88c009766,0x4122c8af78c0127c,0x783e5913e0c9644f,0x1f0641227c013149,0x20901a7e83e091,0x205ceb01c01048ed,0x4e00002091de0082,0x1fde41fc00004123,0x6f28fe0f0245d88e,0x7c1240c9f048c527,0xe0915e0901a5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_14 : LevelN true n129_T 7 n129_d7_14 := n129_g7 (decHints n129_P 92 [0xf4f28f2b48f3bf3b,0xdf05f21f5bf481df,0xc71df3b58f23f281,0x3b131f1d71df4bf,0x7163ba81df15f6bf,0x81dfc81dfb81df07,0xb81df6bf2bf163bd,0xc81df6c0df52f15f,0x81df671df3b771df,0x61dc31fd81df19ba,0x9bf8bf4b617bf33f,0x1df0bbfabfbbfabf,0x1df591df9bf33f49,0x16cbfdc4b166cb69,0xfdc7bf1dbf4b8bf6,0x70cffbfeb]) (by decide +kernel)
def n129_d7_15 := Packed.states xRoots6 wBank 10 32 [0x7028122bc1209caf,0x6e00024578240b95,0x2bc00048a7000122,0x44f8240216e09058,0x3cbd0480227c0804,0xf93e009ac5d8024,0x4dd0643e004dd004,0x4802069ba0c89000,0x163741901c013741,0x32268026d832008,0x4df0640105cdb,0x2e0c800009ae0c80,0x1c40127c19004043,0x60083e6e8023a13e,0x7cdb0041f058dd01,0x83e0b9b6268020,0x41f35c000041f37c,0x20f8086b80000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_15 : LevelN true n129_T 7 n129_d7_15 := n129_g7 (decHints n129_P 90 [0x1be91df71cfc91df,0x55b150cff91df3b3,0xdbf37bcbf52cf68f,0x4a1df3cf2a1dfebf,0x1421f21f4cf5a1df,0x772cf51668f6150c,0xdf6c0df5cf7a1df6,0xdf7cf6cf3bd1f9a1,0x2f8cfda1df48fca1,0xcf3bf4f6cfdc5af5,0xdfacf133f05f9cf7,0x7bfe71df131f11b1,0x8bf081df6dbca1df,0xb3b4b4bab2b3bf2b,0xb1dfbcf9bf281df5,0xc3]) (by decide +kernel)
def n129_d7_16 := Packed.states xRoots6 wBank 10 32 [0x727c0707c9f1d05f,0x2e4f8140f93e0f84,0x230bd0001f25c1f0,0x2660025e9183e802,0x402374000f8013d,0x5e800070027b87c0,0x448000013d401798,0x68bc0093a4f8025e,0x10f0be12001008d,0x4c0097e2f8025d8,0x6004bd00001034f7,0x1a7a8020682e7c84,0x40d008dd000010,0x6009ea0000e009fa,0x7407004043d40001,0x38026e850038027,0x4be01c01008dd020,0x211]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_16 : LevelN true n129_T 7 n129_d7_16 := n129_g7 (decHints n129_P 90 [0xdf15b1df14b1df11,0x118b1df78f19b6b1,0x7a1df114b1df1ccf,0x88fbb1df2b288f2b,0x8222b2dcf2bbb1df,0x2b2dcf522b5cf448,0xdf1bf3eb1dfdb1df,0xb130dffbfecf1230,0xdf0cfecf7b3d3b3,0xdf0c1df229a1dfd8,0x1df7b1d6cfabf490,0xc1df60f7cfbbf48,0x1c1df003e3b003b,0x5fc91df03b02c1df,0x3b6b1df2]) (by decide +kernel)
def n129_d7_17 := Packed.states xRoots6 wBank 10 32 [0x7484012ec07004bd,0x3e110025ba440096,0x2e504004bd48c012,0x2000020b1fa1d802,0x58043d400004163d,0x6e8100082c6e8020,0x4d7004bb00416008,0x70020b9f2008885e,0x12f4000b8013d42,0xc27a99a0097af38,0x706c0105cfb00001,0x60097e0d800009e,0x2dd241fc010ccbf2,0x5da4c0093e00a4a,0x4b7080012fc0149,0x97e938024f8400,0x1b47f084]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_17 : LevelN true n129_T 7 n129_d7_17 := n129_g7 (decHints n129_P 65 [0x8f43f1cf01da0df0,0x22da1df13c1df3b7,0x2b24c1df2b8cf442,0xf2b235f04c1dffcf,0x135ffcf8c1df7c1d,0xb9c1df5b2b9c1df2,0x3b180df3d1d5b2b2,0x8f1890df61053f3b,0x41fe91df01d3b419,0x15af1dac1dfccf]) (by decide +kernel)
def n129_d7_18 := Packed.states xRoots6 wBank 10 32 [0x50c800004fd4a07f,0x20317a00002031f,0x54fb05000004fb0,0x7b8020a97600002,0x1010e70000101,0x159ee14000009ee0,0x4080000137c00004,0x27b800008046f,0x370000103cf70840,0xda000027b800901,0x7001282dc6d000b7,0x4596e00002459e,0x4f500025004f70,0x200002031ee19000,0x13dc00004063d,0x7982800002798280,0x401010b700001054,0x8b27b8002c0027b,0x2000004d70000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_18 : LevelN true n129_T 7 n129_d7_18 := n129_g7 (decHints n129_P 150 [0xcc1df161b07bc1df,0x1e3bec1dfdc1df3b,0xd51df3b3beaf3b1b,0x3be1f3bcd3bf91df,0x1dfdc1df420df45f,0x55f41d1dfec1dfcc,0xb3b75f65f3d2d1df,0xf1d1df3b10c3a8f3,0x85f420df45f62fb8,0xbfb5fa5fb61df95f,0x301d9cf491df15b0,0x1d1d15b7b0acd1df,0xdd1df38f57b7b5bf,0xf770df2a1df1de1f,0xd0e1dfe1ffd1dfc8,0x3cfdd1df1e1df7b3,0xd63f3e1df2e1dfcd,0xfa5f85f54ffaf7b1,0xdacf4a1df591df23,0x3b5e1df4e1dfbcfc,0x80df3d7e1dfc5f3b,0x731dfd61df120df1,0x1df3d8e1dfb5f95f,0xf58f180dfae1df9e,0xdf1b1df5a1df691d,0x4e1dfc8f3b1dff70,0xf55f4cf1d5d5fd8f,0xc1d1df5e1dffd1d,0x1df1dee1dfde1df1,0xd8fc5f68f01fe]) (by decide +kernel)
def n129_d7_19 := Packed.states xRoots6 wBank 10 32 [0x57a07f00001008d7,0x7e950024fa520097,0x2b4012f5e91fce41,0x6000025b8000097e,0x7c01068be4ac0127,0x21ec210025d91a3,0x40124c043d801068,0x1bd40216e468085b,0x1010f310801010f,0x1ae04002021ae598,0x41fdeb1fc0101002,0x7ef68fe008c05ebd,0x4b07f1007f248012,0x6008c45d8a400976,0x400209f1000127]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_19 : LevelN true n129_T 7 n129_d7_19 := n129_g7 (decHints n129_P 102 [0x7e1df2cf05b0f1df,0x611f1df061d5f35f,0x15b21f03b1b161b1,0x71df312f1df1de1f,0x22d1df3b21b10df4,0x75f3b41a8f65f3b0,0xd1df4f1df233f1df,0x760df3d3b1b10df2,0xb2a8f65f3f1df3b1,0x3b4175f4f1df10c3,0x60c6f1df15f1df13,0xb23b662b8f1b1b66,0x418066037f1df2b2,0x18f1df0e2b12b4]) (by decide +kernel)
def n129_d7_20 := Packed.states xRoots6 wBank 10 32 [0x136c084b09f1005f,0x10008c46d8a40400,0x27c6617c660049f0,0x2f78fef70fe04002,0x5d2e004b74b4012f,0x188fe980fe978025,0x4002d0b7001312dd,0x6be00896e5a0044f,0x2f1040e2fc41074b,0x1762084e57882039,0x42dc00104b70ec41,0x44f8102093e2080,0x37400074113d4410,0x70227b83a08804,0x18112ec23044be00,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_20 : LevelN true n129_T 7 n129_d7_20 := n129_g7 (decHints n129_P 49 [0xdf7c1df1c1df1e2b,0x1dffe1df62f2b9f1,0x1f66bf1dfaf1df5f,0xdf2c1df116151ab3,0x31f6f1df0f1df8c1,0xf57015b10c016161,0x88fcf1df5554cf1d,0xe3bbb1df]) (by decide +kernel)
def n129_d7_21 := Packed.states xRoots6 wBank 10 32 [0x3080112dc22044b7,0x2a5da643fa600897,0x7c4b74c8002dc110,0x47b800128227b800,0x5000044f30001101,0x89ae000220a9e60,0x4000440235c08000,0x6822020046bbe43f,0x1f000b52dc072d4b,0xfc5ba663f96a011,0x2350af1f80227c00,0x3a069ea1303a5e81,0x2f41d03402374000,0x20005c0e9ea2203a,0x7c1d0ccbf074342f,0x16e0e80c5ea683,0x4d0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_21 : LevelN true n129_T 7 n129_d7_21 := n129_g7 (decHints n129_P 33 [0xd63fe1fa1c5b1610,0x1bcf1df0080df7b1,0xf1dfdf1df475407b,0x1dfef1df4bef1dfd,0x2dfa3b0002df7ff,1]) (by decide +kernel)
def n129_d7_22 := Packed.states xRoots6 wBank 10 32 [0x74063d4004ccb7,0x663f8280003a7b80,0x27c002bcb77d07f7,0x3f96efa8fe57804,0x38062f47f0089f00,0x3f84a0317a9a8fe0,0x400094b74d87f018,0x38501296e128085b,0x1f0202527c250acb,0xfe073ec5f04a011,0x2038b72b40e2f425,0x4e000d25bbee3f84,0x2f8690089f000692,0x3f88c0717e07046,0x7e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_22 : LevelN true n129_T 7 n129_d7_22 := n129_g7 (decHints n129_P 34 [0x8c7716771de1f47b,0x161b4776e5f43b07,0xf0e8f40a302df4b0,0xe3b302d]) (by decide +kernel)
def n129_d7_23 := Packed.states xRoots6 wBank 10 32 [0x71b00e2f40e0d0bd,0x1c5b8400716e9b8f,0x3d4320000e3d4210,0x1c6b8000700c,0x38b70000e008d702,0x11ae070345b0000,0xb7038762dc0e010,0x113e0013a5b92407,0x278b77e47f2740,0x13efd0fe4f0044f8,0x25c007ecb71780a,0x6e608be380be2f00,0x2f83c0089f0003c2,0x5f0788f17cfe078,0x70be0f0272f8070f,0x141]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_23 : LevelN true n129_T 7 n129_d7_23 := n129_g7 (decHints n129_P 81 [0xdf004b0e8fa4001b,0x14e5f24339940302,0x57b31414f8ff8f14,0x1133555dcfc31df5,0xfd31df511602df51,0x11602df51155db1d,0x1511155eb1dfb7f5,0x398c230df1318f11,0x1230df702df]) (by decide +kernel)
def n129_d7_24 := Packed.states xRoots6 wBank 10 32 [0x60003c2d83c05cbe,0x7e2f80e5f8780113,0x17cb77f47f17c272,0x6ff0fe2f8044f800,0x5c2609caf098072b,0x4784c0113e130005,0x4bf08c0d2f826008,0x78fe1101a5b88c06,0x370800d2de001fdf,0x68046b842069,0x725c0227c0025cb7,0x3f018ff010ff008f,0x2dc548149f810542,0x4f8a80216e000a8,0x815]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_24 : LevelN true n129_T 7 n129_d7_24 := n129_g7 (decHints n129_P 81 [0x11331230df802df3,0xdf11230df1902df1,0x2dfa02df3b3b1902,0x60f7b7becf0e3bb0,0xf0f5f3130df33b7a,0x4f22f11130df11f5,0x1df1df0c1dfdaf16,0x3ba02df0b8c1f5f5,0x2df03b0b702df0b,0x4f5f00b902dfa0b8,0xf10c15b61614161b,0x1d02d]) (by decide +kernel)
def n129_d7_25 := Packed.states xRoots6 wBank 10 32 [0x7000a92bc540089f,0x685ec0c3f8005494,0xf4062f6071fc3d0,0x7040fe0007a031ea,0x449f01c342f6091f,0x50fe0388e5e80e5,0xbe01c062f60b1fe,0x397e038925e80f06,0x3d83c7f8387f8340,0xfe038885780e3c1,0x70ccbf01c642f610,0x305ec243fc223f80,0x3d40001c0439c073,0xe7b8000380c,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_25 : LevelN true n129_T 7 n129_d7_25 := n129_g7 (decHints n129_P 37 [0xaf02df5076e02df,0x1b7771677f02df61,0x77160e3b77012df,0xa112df3b35013b]) (by decide +kernel)
def n129_d7_26 := Packed.states xRoots6 wBank 10 32 [0x6108072fc07068be,0x26021ec03834021e,0x3dc07124043d4072,0x3fc263f88403808,0x1c783749001cbf85,0x488205ba703f8100,0x5382de161fe151fc,0x194c5f0462d17c48,0x231c8be420232f82,0x201197c170465f0,0x6128232f81b08cbe,0x7c140465f0462597,0x4e47f85c7f08c2b2,0x6232745fc302317e,0x6c462fd3a1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_26 : LevelN true n129_T 7 n129_d7_26 := n129_g7 (decHints n129_P 45 [0x30e3b070df3b3e5f,0xb3b312df212dfe5f,0x2e3b312df0212df3,0xdf0b412df81b01b6,0x2df512df612df512,0x553f2a0df0b53f71,0xe50df912df5812df,0xbb12df0ba12df25f,0x53f0b3b1]) (by decide +kernel)
def n129_d7_27 := Packed.states xRoots6 wBank 10 32 [0x71182b2fc28118bf,0x440816e9e0fe9d8f,0xa0222dc1b088b70,0x69d8445b8441596e,0x5c22094b7088722d,0x5b8441716e1100c5,0xb7864222dc224e4,0x596e110945b8449e,0x1b2dc22868b70884,0x4383f8881395e114,0x61fc8f09cbd8747f,0x7e3004e5ec3e3fc3,0x2b8b7240272fe201,0x605176570044f800,0xe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_27 : LevelN true n129_T 7 n129_d7_27 := n129_g7 (decHints n129_P 41 [0xdf0b1b1600c12df,0xf03b0bd12df4654a,0xdf43f4a0df0be12d,0x71e12df022df5f12,0x606812df1602a0df,0x2df60c12df912df1,0x3b122dfa1]) (by decide +kernel)
def n129_d7_28 := Packed.states xRoots6 wBank 10 32 [0x30ec0227c000ecb7,0x6600076598001d97,0x26c080ec9b0ec042,0x69f0fe9e8fe1d804,0x1c9f2a81e27d3f1f,0xf1760803c5d83c6,0x1e2dc1e060bb028,0x403c4f83c0216e00,0x3d078bb0780227c0,0x3c9f1760f2245da,0x30783f2ec1e4fcbb,0x760f18e4d9540f13,0x2cc00078b30001e2,0x44d8100f1360f008,0xd92dc1e00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_28 : LevelN true n129_T 7 n129_d7_28 := n129_g7 (decHints n129_P 124 [0xf74f540fcf04c1df,0x28452e4554454c1d,0x4b554b552bab5554,0x64555fcf84f554b5,0x1f222df71b6141b1,0xc62b198f10c515b2,0x2df8a0df44bdc4bd,0xdc4b4bdcdc4bdc22,0xdcdc422df322dfdc,0x2df4bdc4bdc522df,0x4822df44b722df62,0xf5722df322dfcbf5,0x22df54445544922d,0x4b554ba22df554b4,0x5554bdc5dcb22df5,0x47]) (by decide +kernel)
def n129_d7_29 := Packed.states xRoots6 wBank 10 32 [0x7058342f4d90089f,0x5e2382c5e82c1997,0x581839c00058183,0x40119e0b00c5e800,0x5c00058063d40005,0xb004638280002c7,0x40035cb78847f000,0x18fe001ac5bc443f,0x110a7000442de2,0x5c5bc4a3fc483f8,0x89cb7898002dc20,0x7e002805bc503f80,0xa87f001412de291,0x6004585bc560016f,0x22e1fe2d1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_29 : LevelN true n129_T 7 n129_d7_29 := n129_g7 (decHints n129_P 66 [0x21fc22df23b222df,0xff22dfe22dfd22df,0x32df11c22df822d,0xf132dfd22df922df,0x51220df232dfe22d,0x4f51f5f5500220df,0x232df132df5535f9,0x220df10165b320df,0x341dff6f220df133,0xef1df9c1df1220df,0x5b411306220df115,0x411]) (by decide +kernel)
def n129_d7_30 := Packed.states xRoots6 wBank 10 32 [0x73680227c00368b7,0x44f8003196f178f,0x2ecdb1fd421fc630,0x5b86c1996e1b02a,0x2cb70a0362dc3601,0x113e0406c4f86c1,0x4001a8b78c07f0d8,0x78d40113e000d453,0x32000103dc10018b,0x2a798000800c7b8,0x702000040d700010,0x8011ae00020011a,0x40b7040762dc100,0xb97e050c85f924,0x100227c00190b719,0x361096e3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_30 : LevelN true n129_T 7 n129_d7_30 := n129_g7 (decHints n129_P 30 [0x20a09f2b01606774,0x432dfa09f0432df,0xa43b3b121209f02b]) (by decide +kernel)
def n129_d7_31 := Packed.states xRoots6 wBank 10 32 [0x30000235c002ecb7,0x7e418044fc623f83,0x512de331fe321,0x6040a24f8a20216e,0x740a2c49f1440227,0x5e9b81997e6e07e5,0x47f0cc342fd430d0,0x38001a17f1a0fe7f,0x3f0d0042dc000d0b,0x13e040684f8501a1,0x62fc0a054bb0d002,0x6c1997f1a8fe0509,0x2dc4e1fc4e0ccbf8,0x64f8660216e00066,0x80c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_31 : LevelN true n129_T 7 n129_d7_31 := n129_g7 (decHints n129_P 42 [0xb072a0df72f0b15b,0xfe90df532df3b103,0xa0df3b222df532d,0x6e3b63f3b8bf51df,0x61df3b3b03f3b3b7,0x32df3bff1df3b3b0,0x632df420df732df6,0x732df832df7b7]) (by decide +kernel)
def n129_d7_32 := Packed.states xRoots6 wBank 10 32 [0x281839c330089f,0x145e8140c0046780,0x188bb02a382f6370,0x4a215e050ee57814,0x1c0a018bf5106f02,0x500c7b800050087,0xbe0000a054f3000,0x5176050925f8140d,0x760281a010f61080,0x92021ee05126021,0x43cc42028043cc0a,0x7e050c05f8145980,0x2ee3b1fe3a1fe391,0x629010051b629014,0x323c2f4080286236,0x3fa8a3f8d91e97a3,0x26c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_32 : LevelN true n129_T 7 n129_d7_32 := n129_g7 (decHints n129_P 40 [0xb771e90df6a420df,0x2df33baa70df33b7,0xf3460df19f3b3b83,0xf3b3b19f3b3ba32d,0x663b1b63b03ba32d,0x3b07b32df0]) (by decide +kernel)
def n129_d7_33 := Packed.states xRoots6 wBank 10 32 [0x70802b2dc28080b7,0x6e1022e5ba8a1016,0x2dc2026cb7081372,0x65b8402516e1002a,0x7cb70823e2dc2012,0x200fe3b82e578411,0x49f9047f374172ee,0x397e23c864fc8423,0x42dc0011cb70004,0x44f8102393e238,0x54bb060062fc47,0x30798000c00c7b83,0x18054f3050000,0x65bc883f8004796e,0x18b7914002dc001d,0x12]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_33 : LevelN true n129_T 7 n129_d7_33 := n129_g7 (decHints n129_P 44 [0xfac1df0bc32df67b,0xf7be32df5d32df41,0xf3b6160161b1f32d,0xc142df042df15b21,0x2df3b64b1a40df10,0x42dfd22df042dfc2,0x1016e22df120dfa1,1]) (by decide +kernel)
def n129_d7_34 := Packed.states xRoots6 wBank 10 32 [0x62de471fc00360b7,0x873c900016e0028,0x5207f51c7f084000,0x6108505b8420216e,0x7c080849f0842b2d,0x1e021ce108044,0x25010e70c8252f4,0x102a5f8641b17e00,0x70be000c92fc3,0x16c0317a000ae5f8,0x7050062fc36018bf,0x200c7382a0317,0x1f81c1fc1c018be0,0x20317e4700c5f038,0x571fc57018bf1d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_34 : LevelN true n129_T 7 n129_d7_34 := n129_g7 (decHints n129_P 50 [0x2dfa00a3a7711061,0x2df342dfcc1df524,0xf742df29f542df44,0xdf342df842df242d,0x42df929fec1dfdc1,0x3bd12df942df73b7,0xfa42dff22df012df,0x42dfc42dfb42df11,0x6f8cf42dfe42dfd,0x6f3b942df3b0b]) (by decide +kernel)
def n129_d7_35 := Packed.states xRoots6 wBank 10 32 [0x7010062dc00018b7,0x3e1580c5b8500316,0x2ec060089f020062,0x738006d97e000d6,0x4054e70003601,0xa93ea48fe4d0fe0,0x152dcab0549f528,0x402a5b8080a96e00,0x80549f0ac152dc2,0xd16e0a8044f8,0x7000492dc00068b6,0x2004638002116,0xdd2dc00180b70,0x6000ec538003b16e,0x5c00240b70014b2d,0x1248005]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_35 : LevelN true n129_T 7 n129_d7_35 := n129_g7 (decHints n129_P 104 [0xf39b42df0e1fa11f,0xcdcd5c42df3b152d,0x5f00be42dfd42df5,0x4420df100bf42df4,0xf10c3b7b3b4842df,0x5b6d32df141f1d1d,0x98f041f2c610c301,0x2d1df2e9099062b1,0x111331e2152dfe5f,0x52df252df75f403c,0x8f00152e10c7b053,0xc10c10a0c1007bb,0x552df452df10c10c,0x41f5]) (by decide +kernel)
def n129_d7_36 := Packed.states xRoots6 wBank 10 32 [0x1094b70840003cf6,0xa396e1080c5b84,0x1482dc14084b70,0x6108b25b8422c16e,0x235c080840035,0xa96e002285b8420,0x4b70006703ce7001,0x796e0780c5b84a07,0x592dc5803cb70500,0x1ae04000079ae078,0x5001352dc0003c02,0x9b16e0004a031e,0x94f5000251a4e70,0x25b8b01296e19000,0x5c080002535c2516,0x4945b800128046,0x3dc32000363dc,0x2819]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_36 : LevelN true n129_T 7 n129_d7_36 := n129_g7 (decHints n129_P 43 [0xf2aaa95f85fac4fa,0x5ba11fa970df652d,0xa5fd7f6afaaac4f1,0xfab5fa870df331df,0xfab4f9b870df752d,0x4b5b4852dfe8fae8,0x952dfc8f302df]) (by decide +kernel)
def n129_d7_37 := Packed.states xRoots6 wBank 10 32 [0x324b70c800054f7,0x40012e004965b80,0x70b70001c018f63,0x4031ec000385b000,0x5c001d4063dc0023,0xae031ee000ea5,0xb6018f5000572dc,0x31ee0006c031ee00,0x54063dc140000,0xb20316e2c00c5b8,0x6008d702000018d7,0x565b8012616e0000,0x508b70006b2cc001,0x40a9e6001b65b800,0x5c000d86a39c000d,0x6b86c2c96e2c06c5,0x36008d7020000d8,0xa000631ec00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_37 : LevelN true n129_T 7 n129_d7_37 := n129_g7 (decHints n129_P 89 [0xf57b952df20fd1df,0x44115550e1df641d,0xfa52dfa602df5111,0xdf032df112df2e1d,0xb42df29fc52dfb52,0xff52dfe52dfd52df,0xe1df162df11f062d,0x7b1e1df63fa52df3,0x42df262df162df7b,0xdff02df39f852df7,0x1df262dfb52dfa70,0xdcd5d52df5e1df4e,0xf0bf52dfe52df5bc,0x1dff5f00b062dfc5,0xf462df15b132df7e,0xa3b63f554439f516,0xf2b5b432dfa432df,0x26f8e1df1c09]) (by decide +kernel)
def n129_d7_38 := Packed.states xRoots6 wBank 10 32 [0x328f705000418f6,0x1a7b8006516e0a00,0x2014000d7050009,0x4d16e0a000011ae,0x1535c00524b700,0x4b9560002a6ba940,0x4b7160152dcab000,0x38100002a6b8b20a,0x4e000b500015008d,0x3416a000d05bc,0x7000c82cc00320b7,0x6e004a05b8012796,0x2dc001e0b7002512,0x6b8003116e29000,0x20001e0d73540800,0x311ae29010001ae0,0x6520200035c08000,0x4a63f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_38 : LevelN true n129_T 7 n129_d7_38 := n129_g7 (decHints n129_P 76 [0x120df1d26f9e1dfa,0x2f0bd8fb0f0b1d40,0xb1232df120dfd5f7,0x49f5b2c5b60f2e15,0x551770df5b862df1,0x962dfee1df515144,0x1cd111752df652df,0x62df55f1e155f55f,0x2df1ca05b5b62dfa,0xfb0f0b0073f5b5c6,0xb5b1f62df5b5e62d,0x165]) (by decide +kernel)
def n129_d7_39 := Packed.states xRoots6 wBank 10 32 [0x20089f9547f9507f,0x340113c0d01e5f03,0x1f4451fc490089f0,0x11ae210044f88a,0x68b61241a2d81a01,0x6b034078087b0840,0x404008d606804008,0x20046bcac0216e49,0x42d445010b71240,0x46bcae0216a228,0x72cc04008d710804,0x7a2e8ff2c8ff2c0f,0x1fe5b1fe5a1fc5d1,0x6292984f8b83e8b8,0x225c27]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_39 : LevelN true n129_T 7 n129_d7_39 := n129_g7 (decHints n129_P 180 [0x10b11b10df10b00b,0x3b013ce10df11f8f,0x3b24f3b22252df0e,0x59f2b2352df072df,0x5f24331e90b0559f,0x9f414212df24414e,0x9f24f1df1e969f11,0x60df312df2289f27,0x460df212a32df33c,0x1b10dfa0b36f1212,0xb3c1136f69f10b1e,0xc30e0b10b1110b0,0xdf3b252df79f69f1,0xf22289f223b3bb60,0x672df3b24f3b352d,0xf55445444772df2b,0xf3b61b605772df36,0xe2452df3b3b6872d,0xfa72df3b972df3b1,0x2b222552df2ba50d,0x7850df33b3ba50df,0xf2b48f222b63b630,0xdf2b48f2b222c62d,0x31f131fb72]) (by decide +kernel)
def n129_d7_40 := Packed.states xRoots6 wBank 10 5 [0x50205c27c0843097,0x7e044ba4e8102e13,0x25e1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l7_40 : LevelN true n129_T 7 n129_d7_40 := n129_g7 (decHints n129_P 27 [0xf5155b1b72df5111,0xe2b9f1df2bbb2b31,0x1e548f2b2be62df0,0x1654b]) (by decide +kernel)
def n129_d7 : List (List Nat) := (((((n129_d7_0 ++ n129_d7_1) ++ (n129_d7_2 ++ (n129_d7_3 ++ n129_d7_4))) ++ ((n129_d7_5 ++ n129_d7_6) ++ (n129_d7_7 ++ (n129_d7_8 ++ n129_d7_9)))) ++ (((n129_d7_10 ++ n129_d7_11) ++ (n129_d7_12 ++ (n129_d7_13 ++ n129_d7_14))) ++ ((n129_d7_15 ++ n129_d7_16) ++ (n129_d7_17 ++ (n129_d7_18 ++ n129_d7_19))))) ++ ((((n129_d7_20 ++ n129_d7_21) ++ (n129_d7_22 ++ (n129_d7_23 ++ n129_d7_24))) ++ ((n129_d7_25 ++ n129_d7_26) ++ (n129_d7_27 ++ (n129_d7_28 ++ n129_d7_29)))) ++ (((n129_d7_30 ++ n129_d7_31) ++ (n129_d7_32 ++ (n129_d7_33 ++ n129_d7_34))) ++ ((n129_d7_35 ++ (n129_d7_36 ++ n129_d7_37)) ++ (n129_d7_38 ++ (n129_d7_39 ++ n129_d7_40))))))
theorem n129_l7 : LevelN true n129_T 7 n129_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n129_l7_0 n129_l7_1) (LevelN_append n129_l7_2 (LevelN_append n129_l7_3 n129_l7_4))) (LevelN_append (LevelN_append n129_l7_5 n129_l7_6) (LevelN_append n129_l7_7 (LevelN_append n129_l7_8 n129_l7_9)))) (LevelN_append (LevelN_append (LevelN_append n129_l7_10 n129_l7_11) (LevelN_append n129_l7_12 (LevelN_append n129_l7_13 n129_l7_14))) (LevelN_append (LevelN_append n129_l7_15 n129_l7_16) (LevelN_append n129_l7_17 (LevelN_append n129_l7_18 n129_l7_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n129_l7_20 n129_l7_21) (LevelN_append n129_l7_22 (LevelN_append n129_l7_23 n129_l7_24))) (LevelN_append (LevelN_append n129_l7_25 n129_l7_26) (LevelN_append n129_l7_27 (LevelN_append n129_l7_28 n129_l7_29)))) (LevelN_append (LevelN_append (LevelN_append n129_l7_30 n129_l7_31) (LevelN_append n129_l7_32 (LevelN_append n129_l7_33 n129_l7_34))) (LevelN_append (LevelN_append n129_l7_35 (LevelN_append n129_l7_36 n129_l7_37)) (LevelN_append n129_l7_38 (LevelN_append n129_l7_39 n129_l7_40))))))
def n129_x7 := toC16 n129_d7
set_option maxHeartbeats 0 in
theorem n129_len7 : 1285 = n129_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n129_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1285) (nx := n129_x7) hs n129_cfg n129_l7 n129_len7 rfl
def n129_d8_0 := Packed.states xRoots6 wBank 10 32 [0x504c0b2f813014be,0x7a0981a5e8260897,0x1fc130b8bd04c072,0x63f92c3f8063d806,0x28132fc1004cbf97,0x265f8260c17e0,0x413010b7000132dc,0x78260113e040264f,0x1fc381fc090e0b,0xb45f9583f9963f9,0x7026602fc5a1fc09,0x125e8020497e378f,0x44bd024112fc3e0,0x240125e812]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_0 : LevelN true n129_T 8 n129_d8_0 := n129_g8 (decHints n129_P 951 [0x7788c77343344994,0xf449b42d7d949424,0xf43c434344420f10,0xf4b44b430fad4d0d,0xf8c0500550b5551,0x40f55bd570f51e7e,0xdf05055561fc3f55,0x46b2771e580f5cc0,0x2886b29b290f2994,0xf522250f26b70f22,0x2497799702fbb2f0,0x7d1e9499b9a0f1e9,0x1f94994466f24bd9,0x4c575792f9b99b97,0x9b4499221e52d4c5,0xc0df005581f76f55,0xf0e9b4b9b771e51,0xd3f9b99224b0e9b4,0x6644b4ba2fbb4b44,0xeb7240df1e9b91f4,0xeb10febeb8eb8eb7,0x246b72276b7dbc3f,0xbb6b76f22450f26b,0x3fe3f1b1bb2f44bb,0xc2f666d9f186f00f,0x512fcd0df44a1f11,0xf22f4becec4bd2f5,0x88448b6f04fa6f96,0xb820f844eb8eb8eb,0x6b4b8ab861feb85e,0x6f46b44450f6b6b4,0xa2f4b6b45481f546,0x6fc6f44e9f6b44b4,0xbec0afec4bf9f55d,0xf454e6f14fd01df4,0x5111df4b44b44bf6,0x7473848747507fec,0x441b1bb2f4994793,0xb417f4661400b1f4,0xc54c757511df4b44,0xb1f522f3f4470704,0x2f241e5166144533,0x32f4ad5c2a1f424b,0x27f5d12f41af4f3f,0x2d2f80f2af8b4242,0xf71f537f430fa8c7,0xf447f4b1f1c14f22,0xa5aaa4b80df53317,0xaf5f0f5aa5a57fa5,0x1ce6f96f5591f553,0x5f11df567f51c1c5,0xf77f6c5b5b6c5005,0x434399445544b80d,0x45249958484949a4,0xdf244f6fa6f449b,0xb5540c414005426,0x5bb2e54b4b5ab555,0x5111df04f1e59b9b,0x515114b5540df2b5,0xdf554b55500514b,0x50b54b240df65624,0x2f2e551fbc5bc55,0xf5507fb6f55592f5,0x5511511df583f83,0x88ab6d234f8b5550,0x1b1bc1f8822ebe2f,0xb621df0001f421df,0xcbcb87f666721dfc,0xfbbbbf2f42f1e288,0x8703fa7f4af97f44,0xb8eb877844878847,0x88166811f00881b1,0x231df8ab86af8828,0xbc1f9944331dfab8,0x66cb80013f8888b8,0xfab8ab87af9944cb,0x7833978844478754,0x888731df1b1b87,0x1df98981668831df,0x508afab8a31df893,0x8b01f0b0b558850b,0x31df3313fc31df8b,0x4fb7f55cb66cb88d,0xf84c94f4c84f74f6,0xe8478780ab6d341d,0x338441df82870071,0x8541df8816684c88,0xf8878b7eb641dfab,0x77888244ab6d2734,0x1df89b8741df9982,0xddeb778b9afab884,0x872272777286b887,0x226b9b2a41df2998,0xfbb2aafc7f288288,0x297798998294d41d,0x1df9b99baf9a4f99,0x151df9b9905]) (by decide +kernel)
def n129_d8_1 := Packed.states xRoots6 wBank 10 32 [0x501c092fc09034bd,0x7a0484e5f80e0497,0x2f42e024bd024162,0x25f8200497e048c2,0x5cbf134092fc0a02,0x497e048305f8120,0x42c2fc00024b7000,0x40124f8120216e04,0xc0e0bf0240227c0,0xfe678fe061305f8,0x7030502fc731fc7d,0x203f8193097e280f,0x2c0c2f805030be3,0x60603a5f8020617e,0x380c2f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_1 : LevelN true n129_T 8 n129_d8_1 := n129_g8 (decHints n129_P 643 [0x1df1e92799797779,0xf99989982949b925,0x74c451df9b99b9d7,0xf707075585758070,0x922575780086af42,0xfe7f0c0df9b9b889,0x94f4c770cafc4fb4,0x880ab6d951df84c7,0xc89988a51df28778,0x8f7f008f2f449b84,0xbb767679b4b08fab,0x220e9b79b78668ab,0x9bdaf88d51df9b99,0x1df8998277886d1e,0x9bbb668bb449b8f5,0x828c1f6d9b8061df,0x61df801f28931df3,0xdd361df261df881,0xdf8461df2dd788b,0xdf818f0806dab8c9,0xc7fab6d761df8661,0xf813f44f82dd888b,0x8a31df337af8861d,0xa80dfd7fa4f961df,0x31df1c1c97faaa58,0x61dffafb61dfeaf2,0xb5b6c541df00b7fd,0xfaaf841dfaa5a6c5,0xdaff7fe7ff61df0b,0x8a80df071df061df,0xdf81bf08038f28f8,0x99888383ab6da471,0x64f8284af9944a8,0xb4f28494980c8180,0xf0b0b552bfab89b8,0x1ab11ababb0f2ba7,0xb50bab0074f1abab,0xfabc4f1e9bbbab50,0x6d6d66d6bcabab28,0xb0b55abab6d6dbc,0x4f331df72f83f03f,0x641df0084f8af115,0xdfd41df9af50b50b,0x8f08fcaf451df151,0x2bbed8190df42bf3,0x78b8b724ebddeb82,0xdf00223327247eb2,0x1df2288221662671,0x244c1f2221fbb277,0xcb66cb200d1f2299,0xb705fbb2bb2f4f22,0x71df246b41e28b78,0x22271b1b7d71dfc,0x1df31f1662e71df0,0x281dfbb23bf2208,0x401f5c4bf220b46f,0xb1bd1f0b0b481df4,0x3f22cb66cb225bf1,0x5c5d5c15f6bf58f2,0x78b720bbeda81df2,0x7007b81df442228b,0x1df2216625c22332,0x38b38bd81dfbb2c8,0x8b93c2233277448b,0x27bf22b233f7798b,0xb2bb2abf229bf8bf,0x77558b08b08bbbfb,0xf33f0b8b8b0b2002,0x91df222b2b77491d,0x47ebdbfcbf691df5,0x74bbed7190df8227,0xbf244c1f247ddeb7,7]) (by decide +kernel)
def n129_d8_2 := Packed.states xRoots6 wBank 10 32 [0x701c0c2fc0c0f4bf,0x7e0604e5f9400617,0x2fc0a030bf030162,0x5b8000617e0602e,0x10b70302c2fc0003,0x113e040184f8180,0x40e2dc39004bf030,0x78720397e688fe1c,0x3f0e40a2fc3909cb,0xfe1c8005b8720b9,0x73487f0e40227c82,0x1e3f80a0797e698f,0x2f8671fc05988bf0,0x25b8020297e1780a,0xe01]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_2 : LevelN true n129_T 8 n129_d8_2 := n129_g8 (decHints n129_P 710 [0x542f25201febf424,0xf7200fbf8bf4c31f,0xf020edbb2c91df0c,0xedf91df27e91df1c,0xf4249bf0b081dfbb,0x7075c4f2f2cf268,0xdf275d5c770746f2,0x2d1f44f20bbed2a1,0xf73bf7b7bf4f23cf,0xa1df24a1dfabfa33,0xa771df5597fa1c25,0xa1df5cf7a1df4cfa,0xb5b6cc81df0023f9,0x1dfa6cfaaa1ca6c5,0xca1df7cf980dfa59,0x209cf8cf22da1df,0x23bbeda71b1dfacf,0xf992444af22a1e23,0xf2292920c2120058,0xfb0fbcfbb2b2691d,0x1bb0b0bbb55a7fb0,0xbb006bf1bbbb1bb1,0xb2bbbbb2b0bb0f0b,0x6bcbbbb8cfcbfbb2,0xbbbededbceded6ed,0xb21f5503f72f72fb,0x15f281df1105f0b0,0xbc0b72f0bd81df00,0xbcf9cfdbfbcbbfbc,0x4b1df1b3fb3b1df3,0x1dfddfb3b21e30df,0x4243338776b1df5b,0x138b1df4341478f3,0x4fb33848747ccf13,0x466140088f377342,0x8fdcf1313bb1df33,0xffb0df3b53388f37,0x30ecf3eb1df7db1d,0xb0df1e30df0c1df0,0xdf1b37b1c1df33b0,0x1df1b303c1df32c1,0xb1df3a771e30df4c,0x2533bb1dffcf78f5,0x113330b1c7b1c7b2,0x35f16c5b5b6c300a,0x1df6b1dfaaa7a7aa,0xdf347c1df488f38b,0xa707aaa22c27b7d0,0x1df1166133311e3a,0xe30df616e30df18c,0xcf1ccf1bc1110b11,0x3f11fdf30df1511d,0x71008c1df135f118,0x7337292989793339,0x994916699c1df009,0xf9b99b9ac1df9982,0x29894971b1b7bc1d,0xc1df0097791b1b97,0x299889911966699c,0xc1df9b99b9dc1df9,0x3fa45f99a0be1f0e,0xf8b8bd1f1d1df441,0xcb66cb990b0b2d1d,0xf65fa3caa33faa8c,0x2fa870dfb8fa8f75,0xdfab5fa5f95f85f6,0x973937901c0facd1,0x8949993c99929983,0x669a970090792929,0x99c8fdd1df929981,0x993c77fd1df9b99b,0xdf0e1df33c333c3c,0xf3e1df442e1df1e1,0x31e3c4e1df222d0d,0xe3c77c5f5e1df3c3,0xf882297e1df9c1f1,0xf30e1df878e1df65,0x8fae1df21c0f9e1d,0x875f94497474733d,0xe1df7bf844474781,0xdfab818d5f283381,0xde1]) (by decide +kernel)
def n129_d8_3 := Packed.states xRoots6 wBank 10 32 [0x701c052fc05034b7,0x7e0d80a5b80a1397,0x2fc0505cbf028052,0x5f8000296e0000a,0x14b7014042dc050b,0x293e028565b8500,0x4012fc050089f020,0x781c5f85e0897e17,0x3f4607f0bc0d2fc2,0x17e178205f85e171,0x21fc2f060af0bc1b,0x5e2597e178945f91,0x464770a4770a47f0,0x6178565f85e1417e,0x2c5a2f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_3 : LevelN true n129_T 8 n129_d8_3 := n129_g8 (decHints n129_P 693 [0xe1df332837733793,0x9919a8f49993313e,0x18292e1df29997d4,0xf1df95913ffe1df,0xfae1df3d5f8bf2d7,0xf1df1f1df090db0d,0xc0f4f1df33f1df72,0xf399233ea0df9bf1,0xe1df3773729949b8,0xf13135f1df323893,0xad97f1df9d1f6f1d,0xf1df39f1df78f1df,0x1df33c7bf1df090a,0xe1f90a707a1c0fcf,0xfac1df557afa3337,0x7a7adc1df1c1cf4,0xcc8fdd1df9009aa7,0x7abfaa30f6c5b5b6,0xd5fd8fa3ca7df1df,0xff1df113322ef1df,0xa7cd1dfa770002df,0x2837733793901c0f,0xf929294983313a33,0x93c2994919190062,0x9bbb9bab33102df1,0x4b96699b85f76767,0xb5e1df1717bb9b9b,0x33e5f11e2ab1ab19,0x2df332837793c0f1,0x69995f9298331330,0xc0f1999c5f299469,0xbb0f9bbb9b55ab11,0xb4b9b00a5f2e10b9,0xab9b3c2e10bbb9b9,0x6bc11ff1df11bb11,0xfc0fbcc0fc0f6c0f,0xfbc1df5554f1e1c0,0xb0bec1df72ffd05,0xcbc51ffd1df00b5f,0xdf3c3c10b10bbbfb,0xdf6f1dffe1dfde1,0xdfeb102df002dfd3,0x2df00f8fe8f00e1,0x802df702df8c0df6,0xfa02dfdd902df56b,0x2db7c0dff5fb02d,0xdf2e02df2d02df8b,0x2df1e1dffc2b2f02,0xdf9c13112df40001,0xe1df312df0037212,0x757030df13412df2,0x2df522f8f004c54c,0x2df1661077053301,0xb011e01d0df00580,0x20611612df512dfc,0xd13812df200712df,0x3912df46f73e1df0,0x7820df1308ba12df,0x5c72e02022202007,0x4f8f004e1df1e5c7,0xe02df902df4b12df,0xc12df1b1b712df00,0x200016610277700,0xe12dfcb01d12df2e,0x22df8b02611f12df,0xf2ea7a7612122df0,0x4222df4012dfa02d,0x12df5412df5112df,0xf812df1b322df1b7,0xd0df0d0df912d,0x22df000a1661077a,0xea00522dfd4fd4f4,0xf5f02df5b02df02f,0xdf1e05722df5622d,0x2df822df5d4f5612,0xf1e00d0dfa22df92,0xa122dfd4fd4ff12d,0xfd4fd4fb22df001e,0xe3a2e0be33e0c22d,0x19191e0292989491,0x1e041411e0424f5f,0xcb015e1df3e02121,0xdf613422dfd22df,0xfc5fe22dfcb03765,0xb0b854613522d]) (by decide +kernel)
def n129_d8_4 := Packed.states xRoots6 wBank 10 32 [0x2fe641fc0b98cbf,0x160797e508fe058a,0x2fc561fc0b994bf0,0x25f87c0597e00816,0x2cbf02c1d2fc0b04,0x697e240165f81c0,0x40b2fc0b0f4bf02c,0x70165f8160b17e03,0x1002cbf02c612fc2,0x140597e0d8165f8,0x702c182fc4d02caf,0x7e250165f8160c15,0x2dc0002cbf02c4b2,0x5b8160217e00016,0xa00b2fc0b01]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_4 : LevelN true n129_T 8 n129_d8_4 := n129_g8 (decHints n129_P 426 [0x4c032df5df22df4c,0xb4c0b750000b70b4,0x32df330b132df220,0xe0b550b166170072,0x209f8b1e0bec0df0,0x32df440b70070b0b,0xf0b0e1b0b0b5c0b4,0x70b0027632df532d,0xf0b0b110b6660b17,0xe0b220b832df732d,0x2dfa0b0b3c919f32,0xdf440b70070b3aa3,0xbc32df1b1b0bb32,0xf110b6660b17007a,0xf1e0b491df0b0be0,0x2df0b01f1e0bd32d,0xdf65f732dfdd0be3,0x42df0eb7f32dfd32,0x5d242df142dfd0f0,0x5d20b8b5d750b8b4,0x90df70f832df275d,0xdf057342df40b42a,0xdf375f0b4413f442,0x42df50b3329f7542,0x2df842df30b3d0f7,0x2df40b4bd3a8f794,0x7745750b57474ca4,0x2dfb42df7f22df4c,0xd6118d0bcb50b4c4,0xd1f58d40bcb40f78,0xb8b35d3b8f200b22,0x9f0b0b78b75c5d70,0x7222500b2200270,0xb2e02002242df077,0x2df000b275d5c778,0x727772e42dfbb2d4,0x2280f20b221e0722,0x8bf42df018d0bcb2,0x3a737a6178d8d20b,0x5b7fa006f719f0b3,0xa3aa0b1c1c23f0b5,0x1dfaa56c5b5b6caa,0x2df0aa0aa152df59,0x32dfa77300006fd4,0x30b306f0b3362f7a,0xa06f0b252df62f,0x90b2258f0b4464f,0x9691df0b5510c0c1,0x85f18d0bcb0021e0,3]) (by decide +kernel)
def n129_d8_5 := Packed.states xRoots6 wBank 10 32 [0x70200b2fc0b0acbf,0x7e058044f8100593,0xe0bf0d47f0d4012,0x20897a008225f802,0x7c0110cbf0447f00,0x1817e580025f8863,0x4010fcbf0c07f004,0x117e168025f87e3f,0x121fc01048bf004b,0x320093e00ccc5f8,0x70041f27c0107cbf,0x25f87c0097a0f8b,0x34bf120012f40e0,0x60097e0081a5e802,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_5 : LevelN true n129_T 8 n129_d8_5 := n129_g8 (decHints n129_P 715 [0x7cb61395f8d30bcb,0x4f00d0f78d166176,0xf0bb0f0b6bf0b557,0xb5500b16610b11a5,0x1e00b0b352dfcbf0,0xd0f160b60d0f00bb,0xf0b5584f000d0f0b,0xb11b5f0b72f0b15,0xf1e00bdbf0b5500b,0xf72ebe2feb00e42d,0x4feb86b552df452d,0xb190df8eb8e2feb3,0x78bf32dfeb8e1dfe,0x752df652df1e278b,0xdf47876b6bebbbbb,0x952df7e1df33852,0x52dfcb66cbe32df0,0xd52dfc52dfb52dfa,0xf7c0dfdb827e52df,0x4062dff52df2ebe2,0xf2e27db26b22bfc4,0x2df26b1e22b2162d,0x2b2462df39f22b26,0x1b44db278b8b716f,0x22166226f0021b33,0xfc2b249f52244288,0x2dffb862dfdb421b,0x2df7b62dfa62df96,0xf962df4422c1f7c6,0x2df1e62df0073ff1,0x9f2211072df666f6,0x2df36f89f79f69f5,0x21772dff1f1bfb67,0xdf972df872df3b22,0xf962df3bfb21ba72,0xc72df3bb72df180d,0x72df3be72dfd72df,0xe1df182df7082dff,0xb41b1bf1f3321b77,0x82dffb962df6b1b1,0xb1df1661382df002,0x82df2482df9e1df3,0xdf180dff1f3b3b25,0x2df882df782df682,0x2dfdb3b5a82df098,0x82dfd82dfc82dfb8,0xf7092df73bf82dfe,0xb73f5599f192df01,0xa9fd82df392df1b1,0x11692df666592df1,0xdf892df792df553b,0x2dfb72dfa92df992,0xc92dfb92dfa9f0c8,0xbf92dfe92dfd92df,0xdf1a2df0a2df4556,0xfdb4a2df3a2df2a2,0x2df7a2dfaceb5a2d,0x2dfdb9a2df3bfb8a,0xfca2dfba2df03baa,0x2df6b56b203bda2d,0xdfba2dfd82dfdbea,0x2df1b2df0b2dffa2,0xb2df4b2df3b2df2b,0x27e32df6b2df75,0x6b8b2df00547b2df,0xdf9b2df33282df6b,0x2df611ab2dfacd82,0x2df042dfe8f166bb,0xb2dfeb2dfdb2dfcb,0x2df1c2df50c2df5f,0xc2df4c2df3c2df2c,0xc2df67c2df6c2df5,0x2f1dbac2df9c2df8,0x2ff52df52f452df5,0x6f5affc262df52f5,0x6c0df772dfa62df5,0xfb92dfe82dfc72df,0xdbac2dffa2dfca2d,0xaf262dfbc2df5af1,0xec2dfdc2dfcc2df5,0xdf0d2dfdbdbfc2df,0x2df3d2df2d2df1d2,0xb26db5d2dfdbdb4d,0xb6dbdb2b2bdbdb12,0xf9b6d2dfea2df2b2,0xbabab062df9b552d,0xdf11b62df4b4b2b2,0x2dfc92dff82dfd72,0xb4b2b2b4b0b2dfda,0x2df8d2df7d2df2b2,0xd2dfbd2dfad2df9d,0xed2df03fe1dd2dfc,0xbb9b2b9bab9b4b9b,0x42df9b702df9b1e1,0xf1e14b2b4bac2df1,0x1e14b0e2df4bfd2d,0xf12b2e2df2b1e2df,0x4e2df44221e13e2d,0x1e22bbc2df5e2df2,0xb27e2df22b26e2df,0xdf31b1b3fb8e2df2,0x2df3b3b44219c482,0x2ae2df224488229e,0x2df2252222bcc2df,0xe2df2b22ce2df2be,0xbfe2dfee2df2b22d,0xffb0f2dffb31b1be,0xb2df3b582df31f2d,0x2df3b3b241030dfc,0xf2df6e21bfb2222f,0xdf22442288222b23,0x2df3bd92df3b2e72,0xf4f2df22bdc2df1b,0xc6f2df2b22b25f2d,0xdf9ddb2df03b200a,0x6b3b3b53b55fd2]) (by decide +kernel)
def n129_d8_6 := Packed.states xRoots6 wBank 10 32 [0x5004272fc07004bd,0x7a170025f8020b17,0x2fc01184bd0b8012,0x25f8360097e08002,0x4bb134012fc0a00,0xb9760082e5f89a0,0x12fc01060bf004,0x25f8022597e25,0x3e004bf000012dc0,0x20217e008585f9,0x70a0012fc01010b7,0x3e040025f8021597,0x2fc010089f020012,0x3f87c0517e00a9a,0x3e2dc000f8bf33,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_6 : LevelN true n129_T 8 n129_d8_6 := n129_g8 (decHints n129_P 714 [0xb0ebb0df42f652df,0xf92dfae1df3b3,0xdf00e92df3b3b552,0x2257d2dfec2df2b2,0xb2b2b6b6b23b23b5,0x2df7f2df55cb0df3,0x3baf2df9f2df3b8f,0xbdf2dfcf2dfbf2df,0xfef2dfac07b2df0e,0x3b003df8a2dfff2d,0xf03b203dfdb103df,0x6b3b0e2df93feb2d,0x6b2403df26b303df,0x2df2b2bef2df6b22,0xfc2df004488f2f75,0x3df503df558d2df,0x903df803df703df6,0x9c2dfa03df162661,0x2bbb2babbbbb2b4b,0x2b66db4b4b2666db,0xbb03df2b222b222b,0xe2bd03dfc03df0e2,0xf2b1e2e03df2bdb1,0x4488bbbb2b2bf03d,0x3df2b2b552b666db,0xb41b1bfbdb2b2b01,0xf1fddeb2210df1f1,0xf113df3b221820df,0xf0400ac313df213d,0x2df6b1e2df7cfb2d,0x13dfddeb413df5a8,0xb56bf92df22b98f5,0xdf5db713df613dff,0x3df552258eb58242,0x5229d2df0d2df581,0x6b08e52b6b54455,0x913dffb7a2df6bac,0x2df0b13dfdba13df,0x3df39f2e2dfa3f0c,0x46b6b5885490df11,0x872df539f4e54455,0x2df53b2df55f72df,0xf554f2df5ad2df1d,0x12b82f5223e5c03d,0x256f8c2df6b16466,0x3df44fa52df2b162,0x8f3d5b1df3d65fc1,0xdfe13dfd13df73fd,0xf7b7b972df59f282,0xf00a2df682df082d,0x5b2d2df1c2df4b2d,0xb6bf13df3b1bd2df,0x9e2df123df023df3,0xf5f2df2f2dfbe2df,0xfb223df503df7f2d,0xd213df423df323df,0x723df623df523df1,0xaa23df923df823df,0x3df0e3d97fab52df,0x9f462dfc23df3db2,0x3dfe23dfd23df554,0x33df133df033dff2,0xdf0001a2df792df2,0xdf13c2df2c2df5b2,0x2df1cd2df0e5b3d2,0xdf5462df7e2df53e,0x3df533df433df333,0x3df603df8f2df63,0x833df733df013dfd,0xdf523df551d933df,0x3dfb33dfa33df623,0xb0fbe33dfd33dfc3,0x43df1570dff33df1,0xdb143dfa33df6b0,0x3df6b343df0243df,0xdfdb643df543df44,0xf1370df4c2df0743,0xfb3943df1beb843d,0x9f543dffba43df22,0xf3b2214d782df336,0xdfb43df623df523d,0x2e43df3d43df3c43,0x523df053dff43df2,0xc52df9643df623df,0x892df4422884af9,0x4d0c4d2df15c2df0,0x2df422411dd2df0c,0x3df552b2b703df9f,0x3df353df1253df15,0x553df6b16379f145,0x1b723df2baf2df2b,0xf753df22fb3653df,0xdf1823df3b216389,0xe2b16611953df853,0xf0bdbb53dfa53df1,0xb2bababa7f0bd52d,0xdf1882df1136f552,0x3dfe53dfd53dfc53,0x992df11ea2dff5,0xf1e2b52b2b56c2df,0xdf063df803dfbf2d,0xfd33df923df55163,0x263dfdb6dbdb153d,0x3df3edb6db6363df,0xdf03f0be52df0b46,0xf55fc16fa30dfa30,0xa92df982df11672d,0x16f8e2df57c2df00,0xcf2df6f2dfee2df5,0x33dfa23df55903df,0x3df0563df0253dfe,0xdf863df763df6b66,0x5a63df16463df963,0x56e2df5d757741df,0x337b222020444040,0x3df47b1e51661445,0x41df547b337b1bb6,0x1e57e2df51ca1ca8,0x57bc63df57b549f,0x554415b5b150]) (by decide +kernel)
def n129_d8_7 := Packed.states xRoots6 wBank 10 32 [0x70203e27c3e010b7,0x683f8023f87c0113,0x104112fe67044bf2,0x25f83a0897a208fe,0x1cbf01c112fc0e04,0x8976050225f8221,0x4172ec1105cbf134,0x225b8000897e08,0x11010b70442c2fc0,0x220113e040224f8,0x53507f1f87f2d47f,0x7a0383a5e83a0697,0x2fc10074bf0b81d2,0x25f83a0c17e0503a,7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_7 : LevelN true n129_T 8 n129_d8_7 := n129_g8 (decHints n129_P 687 [0x48949845443431e4,0x540c414005421e42,0x2e52b5ab550bab55,0x514b515114b52b4b,0x930df65654b55500,0xf583f550b9af554b,0x5511fd5fc1e58e2d,0x42288eb7eb755500,0x9f00acf1f1b1bfb4,0x2411ac2df666db1a,0x52b2b6bef2df2242,0xa33df643df543df5,0xdf278b8b7db463df,0x226f21b331b227b2,0xf2b2d63df52e2166,0x63df54226f02e63d,0x52220162dffc2b2f,0x5d746f7a41df90f2,0x99f0ac073df162df,0x373df273df173df0,0x25524506b473df20,0x73df1661222c337b,0x873df773df673df5,0x73df21e45e2df6b2,0xb2973df26b224b20,0xfb3fb31b1ba73df2,0xb73df3b3b44173df,0xf03b3bef2dfac002,0xdf2099f03b52273d,0xe73df2d73df22c73,0x3b373df03b3b2bfc,0xe26b224252225255,0x25244228a90df281,0xdf2a63df22552522,0x83df5239f2bfcf73,0xe539f55225544880,0xdf1b543df1e5c7f1,0x3b3b7b337b7b2183,0xc1ca2283df2b73df,0x7b55643df462dfa1,0x63df7b483df383df,0xf15b5b1573df00d,0xdf080df780dfaaff,0xf583df973df55462,0x55883df783df683d,0xdf1ba83df983df22,0x23232bfc49f20b83,0x4a33df2922949f5e,0x22120c2673df0024,0xbc83df2b52244288,0x5463df2b0bb0fbb0,0x2b12b2b12b11e4f5,0xb2babbbbb773df00,0x2b983df552e2b552,0x2b2b0efc6fc6fc2b,0x5db16f0b72f83f0b,0xf00e63dffd1160f5,0x30dfd41df02f873d,0xa73df5516f830df7,0x81e4c83dfa83df55,0x338eb77878b8b7dd,0x8cb66cb342df0088,0x83df8ab8d83df882,0x3848747f83dfab8e,0x1bfb1e41b431b41b,0x661400093df4441b,0xf4b44b4193df4fb4,0x2df5342df757293d,0x3df500ac44404044,0x393df16614453309,0x4493df1e421e42e5,0x4593df844424484b,0x5d83df693df4b44b,0x4b1e42200ef2df1e,0xb1e4bab1e5ab0df5,0x3df4b44224bab662,0x56f1e4b893df4479,0x424fb1bfb1b1b4,0xdf993df4393df0ac,0x4543df42513dfa93,0x7b7b5093df4b93df,0x93df5c93df4193df,0x4180df5]) (by decide +kernel)
def n129_d8_8 := Packed.states xRoots6 wBank 10 32 [0x7074042dc00074b7,0x7e0e8044f8100e93,0x1fc7f038432fcaf1,0x5f84a3f81c1297e,0x1c0e2fc691fc0e9a,0x801c5f81c1397e0,0x44d038bf0280e2fc,0x781c0c17e0702e5f,0x3f0000e2dc00038b,0x16e070085b81c161,0x627c0e0acb70a00e,0x3a3f81c0113e0401,0x2dc48028bf2787f2,0x2f0be4f8fe24000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_8 : LevelN true n129_T 8 n129_d8_8 := n129_g8 (decHints n129_P 771 [0x643df555a5e83dfa,0x5005e93df5d93df5,0xf5973df55515b5b1,0xa3df5893df55f93d,0x3e43435544180df0,0x4a33df44494895,0x544b452444140c45,0x5463df5550b5ab55,0xb1e5005154b14b11,0x56f654b2e54b4b52,0x5f83df554b56f556,0x5293df115db5550b,0x693df5a73df1e500,0x3542df84448441e5,0x448b8b1a3df99737,0xb66cb4002a3df477,0xa3df4b44b43a3dfc,0x744219c482df21b4,0xb1b4fb41b441b748,0xe416645a3df00441,0xa3df4b44b46a3df3,0xa3df744558a3df07,0xaa3dfd5f78f13f79,0xa3df1b1b73fba3df,0xf553b3b16614455c,0xb3dffa3dfea3dfb3,0x3b3df2b3df1b3df0,0x19c6b3df5b3dfcc8,0x3df4243003748740,0x1664cc440040447b,0x49b3df8b3df2e484,0x300ccab3df4b44b4,0x308bb3df3b53403b,0x9c6b3df3cb3dfcc0,0x1b41b1bfb3b403b1,0x3b44db3df473f244,0x1b0fb990df8eb3df,0x409c13fb4fb3df4,0x1b19c1c3df30c3df,0x3df4405400ccfb44,0xdf7afa3a3dfa338a,0xf7b7b59f3375f2c3,0xb3f540004b3f6a3d,0xb19b3df8b3df4004,0xf4b73df9e2df15b5,0xdf113344c3df3c3d,0xdf4cc0406c3df5c3,0xf834019c7c3df5b3,0x7c3df33443338c3d,0xdf42469f33894913,0x9c3df14141400ea3,0x644b79f331abab4b,0x1446644bfa3df466,0x33ac3df119c4b141,0x3bc3df33443389c1,0xb3df489f3388841,0xb1ab0b4b0b9c1664,0xe154be4f4b36f11a,0x1151114b001b3df2,0xe9c69c69c115c3df,0xf54f0b4a3df0b112,0xfd672df11de1dfcc,0x2b3df557a3df60f,0xf6c3df5115ab3df0,0x98b8b27497339c3d,0xcb66cb90029f7337,0x3cc3df3895332994,0x1b2278b8b7dc3df1,0x21b331b33db20e,0x44299221662ec3df,0xd3df13fc3df52332,0x2d3df1d3df1b37b0,0xdfcc3dfa3aa4f57c,0xc3df7b37b31e5be2,0xf1330053333d3dff,0xf55135b5b35b4d3d,0x355ce2df29f757ba,0x3a5a2527b444040,0x51166561113e3533,0x32929051df896b49,0x6b742df95919191e,0x1e36b36b424de2df,0xf21211e345454141,0x34d3df2e32522d3d,0x5d3df2e11e]) (by decide +kernel)
def n129_d8_9 := Packed.states xRoots6 wBank 10 32 [0x41f83c1fc480089f,0x4c3f8be3f81c3f87,0x34272fc07034bf0,0x60682e5f8140697e,0x7c0d0089f0000d2d,0x5f9523f8a83f92e3,0xbf0283d2fc100f4,0x696e0007a5f87a0c,0x3d27c3d010b70003,0x22c3f87a0113e040,0x701c3f2fc07168bf,0x543f80e5a17f348f,0x1e6b2fc07094bf9,0x1360fe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_9 : LevelN true n129_T 8 n129_d8_9 := n129_g8 (decHints n129_P 791 [0x6d3df1330df61616,0xc3df110b151df511,0x1fd1511155ee2dfd,0x33100515110d3df1,0x12df91e329298949,0x987791919942df92,0x42df009733728b8b,0x13137d3dfcb66cb8,0x1e3292989498d3df,0x1919ad3df99d3df9,0xbd3df1e3424fe2df,0xdf1e341414cd3df4,0xf321212ed3df2dd3,0xdf1e11e312e3fd3d,0x1bfb3383874710e3,0x334661400cc3441b,0x7229c13137c3df43,0xb2220f2df238b78b,0xdf1e3df241b41b21,0xe3df1b331b1e32e3,0xf134e3df26612003,0x1df3251dfa0f5e3d,0xdf842df76e3df7ee,0xc53493df3f2df1f2,0x3df7e3df0ba3df0c,0x9e3dfa2222c27b8e,0x3311e39e3df3303a,0x3df1ae3df1116613,0xdfcc0034cbd3dfbe,0x3b533b7e3df01e3,0x3df9ce3df30ba3df,0xdf1030dfee3df3de,0x8e3df02e3df0bcd3,0xfe3df1b5cdd3df3b,0x300f3df1b3b3b7b3,0xd3df1030df1f3df3,0xf7d3df3a4f2df0be,0x7b7c3df3aa33fd3d,0x3df003537b34e3df,0xdfd7f71f15b5b39e,0x5f2df2f2dfa8f2f3,0xf3df1113344593df,0x1030df116030df63,0xb110e3df8d3df1e,0xe1fd15e3df19c1bc,0xfbe3dfae3df10001,0x2dffe1df1451df92,0x3f3df1511693df6f,0xf8b8b87337881e41,0xcba42df0088778eb,0xab84f3df9898cb66,0x8ebf76f3df75f3df,0x1b1bfb4421b1bdb8,0x18f3df007f3dff1f,0x411af3df6669f3df,0xdfbf3df551dfb224,0x757ef3dfdf3dfcf3,0x3df44553030a42df,0x14450050cc55227f,0xe5004df5ff3df166,0xf424fb1bfb1b1b41,0x204df47f3df4104d,0xdfcc00442304df1b,0x3404df4ff3df07c3,0x7b7b533a54f3dfa3,0x55b3f500055bf3df,0x515b5b1004df5500,0x333435533504df55,0xf3df424339489534,0xb5ab55114145004c,0x2e15df3df52b5110,0xdf6511511155005,0x3df511e20df556e2,0xef3df5fd5110b55f,0x4c1e5151550059c5,0xdf7070550f1df4c5,0x533704df58b8b604,0xb71e5cb66cb4775,0xb2df3b804df25558,0xb7223b55904df9dd,0x2240402022258b78,0x66140051b331b252,0x3b3ba04dfac55252,0x5b04df73b52273df,0x4df1b1b5ac504407,0xdf35e516615004c0,0xb553b43b060dfd04,0xff04dfcc4ce04df3,0x73b533b7e3df014d,0x1b1b5033075114df,0x16615004cc5214df,0x3e5]) (by decide +kernel)
def n129_d8_10 := Packed.states xRoots6 wBank 10 32 [0x70b8072fc079b4bf,0x7e0d80e5f8200397,0x2fc07060bf028072,0x65f80e2597e2500e,0x10bf000072dc0001,0x397e038085b80e0,0x72fc070acbf0a0,0x38044f8100393e04,0x7f280102fcbc1fc0,0xee488ff378ff370,0x31fe7117e701dc91,0x423f80e3f8463f04,0x887f488771187f4,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_10 : LevelN true n129_T 8 n129_d8_10 := n129_g8 (decHints n129_P 799 [0x66115414df314df6,0xf52273f414df0160,0x514df5a0df4c580d,0x580df5614df3b533,0x4df804df555425ac,0xdfa04df5ac45271,0xf2521814df515258,0x33cc16a14df5914d,0x4df57f2df533b3f4,0x80df580df060dfd0,0xe7f5b7fa5ab14df5,0x3f5d63df5792df00,0xf2df15b5b105535b,0x14df5000c14df558,0xdf000b14df580dfd,0xf04df5cc3534ce14,0xf3b533ea3dff14df,0xdf024dfb14dff60d,0x24df5ea3df353124,0xf9590b14df324df2,0x522892df00b4f564,0x59f2df10c0c104,0xa3df1424df510040,0x9d060dfaf2df613f,0x3df624df524df353,0xdf5166146613b30b,0xc4f574f550b9d314,0x1b3df52b5992df00,0x55bf2df051661511,0xd40df5000724df,0x50b09d9d5165609d,0x5a92df00caf584f5,0x55112b3df5e63df,0xd20df50005cf2df,0x3888b8bfbf74471e,0xf844cb66cb700783,0x4df200824df5e00c,0xfbf7a24df70d1392,0x24df1e044424db88,0x6611e0b24df1b1b8,0xdb44278b8b74e01,0x8816621e01b331b0,0x343844887473e044,0x4df1b41b824df2e4,0x1000a007b0df4492,0x480044b44b1e0466,0x48c91df86b0df884,0x6b46b4b8ab81e084,0x24df44b44b1e02e4,0xdf4b1e07b0df44c,0x4b1e0a04b8b0df8b,0xe3a2e0be33e044b4,0x19191e0292989491,0x11e041411e04246b,0xbb82b884483e0212,0x2b46b18181e08448,0xe0144141411e02e4,0x6006041413e01e11,0xa0df0b94f550b000,0xbdb1df0be91df0b2,0xb25f0b1e02f1df0,0xb8b0b4c770b850df,0x71f1df330b1cf8,0xe0e50df00cb66cb7,0xa0df0bd24df550b1,0xbf24df0be24df0b2,0xb25f0b1e0034df0,0xc73df5df2df850df,0x3e05ce3df5bb3df5,0xf234df525f5134df,0xe0e50dfe50df334d,0x34df25f25f434df1,0xf25f25f634df3e05,0x4c54c7573e0734d,0x66104533cc522ac0,0x580df40005ef2df1,0xf2ff2df8b78b71e0,0x1b331b1e04247b2d,0x834df71e026611e0,0x1df0beb1df0b1cf7,0xdf8a2df499f4ac3f,0x1e0de3dfcb3dfd73,0xdf1b1ba34df934df,0xf16611e0c34dfb34,0x34df3e03b0dfd34d,0x2929894900f34dfe,0x4003df19191e01e3,0x1e341411e01e342,0xe01e31e0a021211e,0xf0b1f1df7044df73,0xdf3cc3b4f1df0bec,0x5ee3df56b3df3ba3,0xdf1b144df1b934df,0xdf3b0df344df244,0xf1e01661000a003b,0x544df43f43f444d,0]) (by decide +kernel)
def n129_d8_11 := Packed.states xRoots6 wBank 10 32 [0x609cbf48c5f08877,0x361397e0804e5f85,0x12c272fc4a09cbf0,0x61584e5f8501397e,0x7c3b1ec3b1fcae1f,0x5f9b23f83c3d83c3,0xbf028162fc10058,0x316e0002c5f82c0c,0x1627c16010b70001,0x1ae3f82c0113e040,0x20b8bf1107f3587f,0x1716e1702e5f81,0x3347f5047f5007f0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_11 : LevelN true n129_T 8 n129_d8_11 := n129_g8 (decHints n129_P 951 [0x4a0df0b951df550b,0xb644df0bf91df0b,0xf0b43f0b1e0744df,0x5e73df5103df2b0d,0xf1e05944df5844df,0xdfb44df543f5a44d,0x1e03b0dfd44dfc44,0xf44df43f43fe44df,0x43f43f054df1e0a0,0xbab550b3e0154df,0xf1e11e01e1bb0b2b,0xe11e01e152b5203d,0x601e13e01e11e05,0xf116609b134df060,0x34df254df016a44d,0x244df3934df02022,0x34df9334df53f10d,0xf354df030344df3d,0xf53f3a0df0b1820d,0xf110454df09b434d,0x4df0554df516e44d,0xf44df22534df2065,0xf0e34df9b634df16,0xf516444df310754d,0x4df093fd50df854d,0x3f34df9734df3095,0x81e4a54df16544df,0xb870074b8f22df88,0xb4c778833868f8b8,0x4dfab8b54dfcb66c,0x6b8b78b7282822c5,0x202db2424403df2,0x252d54df24424402,0x26f1b331b22b24b,0xdf2b2e54df266120,0x28a51df846b48f54,0xb8b42df858844828,0x6b424403df6b4b8a,0x44244b44b45451e4,0xf22b24b252473df2,0x64df454164df064d,0xf5364df4b44b44b2,0x564df75464dfaa0d,0xdb2cf89a0df868f7,0xdf1b1b664df44200,0x864df1a9f00ac764,0x46b46b11964df666,0x64df8a0df44a64df,0x4bdcdc4bc64df55b,0xff64dfe64dfd64df,0x274df8174df8074d,0xc42df85884488448,0x74df6b446b4b8ab8,0xf55574df474df443,0xbdc674dfdc4b8b2d,0x44b45451e4774df4,0x454974df874df44b,0x4df4b44b44ba74df,0x487475c74dfdc5b7,0x441b1b664df30038,0x74df444661400cc4,0xf424e74df4b44b4d,0xc426f4a64df2664d,0x74df4b64dfd54dfa,0x4df442a9f4084dff,0x4df284dfc64df218,0xc334874df064df38,0xf4503dfd74df335c,0xf4284df480df484d,0x5500a5b54dfa584d,0x64df55164dfe54df,0xb3f39e3df5974dfd,0x3dff7f515b5b105,0x84df0005684df556,0x1e04384df0480df7,0x3e4343884df220df,0x4264df2440094890,0xc404a74dfe64df4,0xb52e044703df8414,0x5364df2b55000b5a,0x4b115b74dff64df5,0x55803dfab5051661,0x516b9f604b2e054b,0xb5c54df504bb9f,0xf55464dff54df550,0x74df115c74df074d,0x55903df08f505e,0x2200884df0584df0,0x222a03df228b78b7,0x1221930df2464626,0x1200984df1b331b2,0x30df1222a84df466,0x1b11164467bb2b79,0x16642b00b84df11b,0x11c84df112b9c2df,0x600678d650df756f,0x1331d84df22b84df,0x1dfd3f166b9f641e,0x793dfb03df1b9fd5,0x4df115254df414df,0xf11b9f4e1f84dfe8,0x194df0b84df1094d,0xac03df16294df110,0x5b15bdaf91f6ca6c,0xf1c84df1a84df15b,0x100011494df1394d,0x3df5b1f84dfe84df,0x5b1e10e5b893dfd0,0x4428b78b788225b1,0xb215244626262db2,0x661200594df1b331,0xbb72b7fc12694df2,0xf11b1b144266db88,0x111662b12b00794d,0x11894df112b15544,0x660f51df58d757db,0x1441331522794df0,0x51445f03df166561,0x151e1519d]) (by decide +kernel)
def n129_d8_12 := Packed.states xRoots6 wBank 10 32 [0x7000612dc0a184bf,0x463f8202197e6d0f,0x40362fc109c8bf1,0x43f8213997e1b0fe,0x40172fc0a040bf1a,0x205b8000817e0,0x410010b70402c2fc,0x78201596e140205b,0x7f0400227c080409,0x2e5f8360517e320,0x720c7f06c002dc1b,0x7e288145f8360113,0xfcbf028502fc511,0x41a17e6e0145f814,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_12 : LevelN true n129_T 8 n129_d8_12 := n129_g8 (decHints n129_P 616 [0xca16794df4994df4,0xf1694df15b5ba6c6,0xb94df1a94df1894d,0x3df061df55b15001,0xe25b14411e5b1501,0x271b71b424c94df3,0xb200d94df8b778b2,0x2b22b2e94dfcb66c,0x72210df1f44f94df,0x331b1b241bfb2722,0xe216620a4df0021b,0xa4df2b22b21a4df3,0x227b2c2c0240efb2,0xdf473fd1f73a4df7,0x6a4df2c5a4df44a4,0xa4df0e7b1661222c,0xaa4df9a4df8a4df7,0x272010d0e7bba4df,0x1b001bca4df44272,0x16627b21b00201b2,0xb22ea4dfda4df4e2,0x1b01b7bfa4df2b22,0xb1b7b1b1b02c1b20,0x1b7b0b4df2010d7,0xdfa37b2c1b207b1b,0x1a4df559ff4fae94,0xb0e7b2b4df1b4df5,0xf20027b7b1b01b01,0xb15b5b1ea4dfda4d,0xdf11331b3b4df7b1,0xb7b1b1b05b4df4b4,0x3223332010d7b7b1,0x342469f2929137b3,0xdf121212007a4df3,0x30d12b79fbb2b6b4,0x22b8a4df1b6661b3,0xb4df1221b111b266,0x8b4df332230d1337,0x9a4df33289f1e213,0x6fbb0b2b0b0d1662,0x4df2e1e4f1152b53,0xdf11e4f1112b00aa,0x12e0d60d6fd114b4,0x2df05f0bf94df0b1,0xf60f1152a4df567,0x1fdfa4df00ba4df6,0x476b4df5b4df60f1,0x1b341b1bdb338387,0x44661400514df31b,0x9b4df414614df332,0xb4df13bb4dfab4df,0x1b7b9b4df3b5d5cc,0xb1820df7b7b1b2c,0x4dfab4df113df46f,0x1c31ca1ca3ab8fdb,0xc7b533bb4df213df,0x7b333eb4df7b7b2,0xf3fb4df135b5b130,0x313df5d746f75f1d,0x7b7b40c4df4514df,0xb01ba7ba221b01b0,0x4df116613e37b7b1,0x1df111820df6161c,0x83f183f11bc10b6f,0x60f111fd511cb4df,0x1c4df1fb4df111,0xf5c46f5c274bf5c1,0xdf09f5c8f1df5c4b,0x2270704161df42c4,0x778b7f1df333c4df,0x4df4c4dfcb66cb8b,0x20b77c4df6c4df5c,0xf7cfb2df5425c4bf,0xf5192df9c4df8c4d,0xdf4ac4df99f49c4d,0xcc4df3b5bc4df192]) (by decide +kernel)
def n129_d8_13 := Packed.states xRoots6 wBank 10 32 [0x62fc0a50cbf0d07f,0x665fce80517e0506,0x28182fc331fc0a0,0x25f8303f8140c15e,0x28af02a762fc0a9d,0x2597e250145f89a0,0xa2dc00028bf028,0x50085b8140217e00,0xa0acbf0a00a2fc0,0x100513e040145f8,0x41f46c1fc0a0089f,0x4c2fa4a3bcee3e8d,0x287f3387f3a47f4,0x100fe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_13 : LevelN true n129_T 8 n129_d8_13 := n129_g8 (decHints n129_P 702 [0x92df7161dfdc4df7,0x3bdb3df3b0240ac1,0x6f002ec4df3b33b3,0xdf261df32f16612,0xa82df9f1df3b3b0a,0xdf3beb3df3b993df,0xdff74df804df204,0xdf5563f3bf90dff9,0xf1d4df3b0d4dffc4,0x4d4df3d4df3b2d4d,0x4df4393dfb64dfac,0xa4df7b25d4df1bbc,0x1b6d4df2c1b7b3b6,0xc6a4dfcc4dfac4df,0x3df77f1df7d4df72,0xdf9d4df448d4dfdb,0x7b6a4df01b1b0ad4,0x1df27f16611b001b,0x13dfaf1df1c1df36,0x3f53f714dfa93df4,0xfbd4df2c2c084df5,0xe0ed4dfdd4dfcd4d,0xe4df2b2fd4df1,0x44278b8b70022007,0x2021b331b007b2df,0xdf1e4df4e0220166,0x7c4e4df3e4df62e4,0x5e4df3e0227c161,0x1606612e026e4df,0xffc4df61a3f4e4df,0xe7b1b1b7b7b7e4d,0xe4df5d4df7bbd4df,0x792df23fa4c4dfa8,0x7b009e4df50d4df5,0x7b15b5b10fd4df1e,0x4dffd4df000ae4df,0xe4df5cbe4df0008e,0xb7bde4df7b31b1bc,0x4dfcd4df337a4df3,0xf4dffe4dfee4df8e,0x4df7a4df3360df30,0xdf908e4df2f4df1f,0x4df4892df58f95c4,0x10c0c1020041d,0xdf13f4df2d4df002,0x638a4df15f4df4f4,0x4df3b7b36f4df1b1,0x7f4df1661266139a,0xb6c4df0b7c3e4df,0x53d4df5992df6bf,0x661dd4df11aa4df0,0x9f4df8f4df02b1,0xe7c167c607c002b0,0xdf15f0b7c4df0b00,0xa4df0054d4df5a92,0x1e00e4dfed4df11b,0xf252dd757000e4df,0x533fb422db00461d,0xf522f92df16611e0,0x48f52b1e0522fb3d,0x5e2af4df2521e05,0x522f92df2b2bb21e,0x8f52b1e0522bf4df,0xe022b22b1e01e254,0x2484843e022b22b3,0x4b41e01e46b6b46b,0xb81e0844828284b4,0x2b24b1e024424b8a,0x9e33e044b44b3e02,0x292989491e3a2e0,0xe0424613df19191e,0x23e021211e041411,0xdf12121e05e2ab25,0x1e11e01221522713,0x1213e021211e01e2,0x5d0b55000600602,0xb5c770b18f440b0,0x6cb78b8b7bf1df33,0xf518f7571e020cb6,0xc3df524ac00661d,0x57a2df16611e0533,0x5c75c71e0470df00,0xc1b1b7b00499f4ac,0xf71e020001661022,0xc1df0bbf1df7cf4d,0x3df913dfcf1df0b3,0xf51c3df4df4df40c,0xe7b1b2c1b7b51f3d,0x1e0166101b1ba001,0xff4df41f41fef4df,0]) (by decide +kernel)
def n129_d8_14 := Packed.states xRoots6 wBank 10 32 [0x5caf49c5f08077,0x160b97e2502e5f83,0xac172fc2805cbf1,0x6238305fcf00c17e,0x60b7000182fc471f,0xc13e0c0085b8000,0x48f1fc180089f020,0x40fe000945b8ee3f,0x3f0004b2dd461fcd,0x1e5f8423f842001,0x2000bf000252fc00,0x7e030fe0000c5f86,0x2fc000d8bf000b62,0xa97e0a000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_14 : LevelN true n129_T 8 n129_d8_14 := n129_g8 (decHints n129_P 724 [0x690df0b761df550b,0xb005df0b2a1df0b,0xf0b41f0b1e0105df,0x5f73df5a13df790d,0xf1e05305df5205df,0x5df7b7b541f5294d,0xf41f505df1e07b40,0x5df1e0a0605df41,0xb3e0805df41f41f7,0x1e1bb0b2b0bab550,0x152b5b13df1e11e0,0xe01e11e05e11e01e,0xe4df200600601e13,0x5df11664e020026,0x5df27c905df0165,0xf4df310a05df0166,0x5df1bb05df2c16e,0x2df4216ff4df330c,0x90df72b82f52247b,0xf33fb400db22dd71,0x6d05df1a9f00acf1,0x4df1e211e05df66,0x5df552b2b184dfa,0x215df115df015dff,0xb31b1bf05df315df,0x4df0415df7b337b7,0xfa1c1ca2515df228,0xb7b00015df55d63d,0x15b5b10fd4df7b37,0x84df0615dfd42df0,0xfd4df815df715df3,0x2903e23230002000,0xc20200115df44292,0xb0fbb0b2e0220120,0xe4f00215df552b0b,0x2bbb002b16612b11,0x2f1682f602b2e00e,0xb72f83f0b02b82f8,0xf00315df55e63df0,0x2df000e4dffd1160,0x7ab4b72e00e4dfe4,0x814df1331624611,0x8c2dfab4b16624b0,0x915df11554df4b4b,0x4df78d650df7fc11,0x3316006a15df4481,0xd12df16682f621e1,0xf905df4e4dff42df,0xa182f1e1b15df182,0xb5b1915df516ca6c,0x1d15df1c15df15,0x75b1e11e5b1b15df,0x1466db221abab74b,0x64b14b00914df133,0xb14ba14df1e21116,0x6f7db1e1e15df114,0x5df4914df17c8d74,0x21337b066017c4f1,0xdf7c1221667c6112,0x1a1c1ca17c3e1025,0x5df7b5b5be15df15,0x5b1025df0017b112,0x5b1220e5b115b15b,0xaa7df1dfa45fa5b1,0x5fae1faaa225dfa0,0xf2c3dfc13df19fa4,0x4861df4325df2f3d,0xb425df970dfdb4df,0xdfaa707aaa8b3cf8,0x77a725df625df525,0x25df825dfcb66cb3,0x54a25dfa45f90b79,0xc25dfaa3dfb25df4,0x3c3df4b25dff13df,0x1b4dfe25dfd25df5,0xba3dff25dfa70df,0x5dfa035df5b14303,0xa3df023df0330413,0x504df4c3df235dfa,0xf535df435df335df,0x7635df63f2b4df63,0xf935df835df735df,0xaa3df77a35df861d,0xdf22b35dfe13dfcc,0x44df3350d35dfc35,0xdf37f16613003009,0xfcf4a1df680df961,0xdf3b123df3bef1df,0xf404df558a3dfc93,0x4dfcdcd484dfd04d,0xd415df7e4df63f0b,0x5dff35dfe35dfcdc,0x45df245df145df04,0xfd74dfcc445df7b3,0x545df4235df4ff3d,0xd4df1b335dfd25df,0xca645df5a4df7b2b,0xb1b7b435df223df1,0xb01b27b07b02c7b7,0x25df323df15b07b7,0x4df2c5a4df535dfe,0x745dfd70df3b]) (by decide +kernel)
def n129_d8_15 := Packed.states xRoots6 wBank 10 32 [0x429c00010b70547f,0x565b8500016e0000,0x89f0200027c000,0x796e108005b800,0x48002dc00094b700,0x16c5b8000316e1,0x414000b7000362dc,0x416e020ee0002a5b,0x2dc00164b70005,0x44b8100012e040,0x21fd291fe791fc00,0x5a3f9083fa542fcf,0x770007f9ec7f2,0x958be]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_15 : LevelN true n129_T 8 n129_d8_15 := n129_g8 (decHints n129_P 1245 [0x4e13df73cf845df7,0x2c07b5a4df945df4,0xb001b00405df1b1b,0x1b45df666a45df11,0x423df5a1dfc70df1,0xdf5d4df1e2c283df,0xdfc45df55f55f515,0x5dff45dfe45dfd45,0xdf255df3a155df05,0xb455df353aa33355,0x915b5b37b3555df7,0xf06f00962f9525df,0x4f35df4ea3df523d,0xdf27a4df400b14df,0x1e12008e4df2d45,0xbe30655df10011,0x5df9292989491e3a,0x23df1919a25df922,0x4635df4c25df4246,0x2745df2645df4141,0xa85f625df1e12121,0xffa3df723df6ca6c,0xf5b11755df51045d,0x55df7b1e45df8a4d,0x3065b6605b15b7b8,0x55df10015b1665b3,0xc6ca5b15b3a55df9,0x55df7bb55df353a6,0x35b003d55df37b3c,0x3df15b95f725df5b,0xa4df145df0b3df82,0x5b165b6133f45df9,0x110ba5f0b825df0b,0x51b3df923dfff1df,0xdf5115c3df5245df,0x4dfe4f055df2baa4,0x101166100e4f114b,0xb65b605b1010001e,0xb5f0b925df0b03e5,0x23df002df0b35f0b,0x3df5345df52b3dfa,0xf584df053f3df56c,0xdf60f155dffdba4d,0x60f60ffb4df5b4,0xdfaaa655df011e01,0xf152dfae55dfae55,0xdf065dff55dfb23d,0xdf265df5faf5165,0xaa1c5cf1c365df97,0xf465df525df225df,0x6c5b5b6c3aaa565d,0xae55df765df665df,0xc1c4cf865df55eaf,0x1dfa65dfaa965df1,0x57f6c5b5b6cc8fdd,0xa3caae55dfa6cfaa,0xfc65dfb65dfc23df,0x2fa25df870dfd65d,0x75dff65dfe65df6,0xfeafa275dfa175df,0xdf375dfb65dff55d,0x75df7b7bd23dfe35,0x3df8b3df575df554,0x3df333df15b5b19b,0xdf5375df675df558,0x5df775dfea3dfc25,0xbf5a75df975df87,0xf55433dfb75dfa5a,0x75df770df4e5675d,0xa70dfe75dfd75dfc,0x35df085df55f75df,0xb185df153005445e,0xf285dfa5515b5b55,0x85dffaf485df385d,0x33dfb3f375dfaa5,0xf483df785df685df,0xdf00355985df885d,0x61df3af15b5b19e3,0xdf065df7cf680dff,0x3df633df533dfc65,0xdf55375dff93df68,0xdcd684dfc14dfa85,0xd85dfc85dfb85dfc,0xdcd615df9e4df63f,0xe85dff35df635dfc,0xa195df095dff85df,0xf50e7b1e5a5295df,0xf55b3f5495df395d,0x5df55515b5b1004d,0x4cfa595dfa5544a8,0x75df5695df5d23df,0xc45df795dfb85dfc,0xdfda4df895df7b7b,0x5df7b7b15b5b1ea4,0xdf7a4df645df7b79,0x5dfb95dfa95df995,0xfe70df071df77fc9,0xfad65df265dfca1d,0xce95df1ca1cad95d,0x783df833df733df1,0xfc85dfd75df0a3df,0xf483df50a5dff95d,0xf120dfd14df51a5d,0xb2c7b7b784df120d,0xdff70df715df1e7,0x3007b222cc45dff7,0x3a5df2a5df15b5b1,0x5033dfa5cf4a5dfa,0xb2c7b795df5a5df5,0xe5b6a5df17b007b7,0x70df8a5df17a5df0,0x883df933dfda1dfc,0xc795dfd85dfe75df,0x5dfae4dfd70df2c2,0x5df745df55f55f81,0xa5dfaa5df9a5dfd4,0x91e3a30be3ca5dfb,0xdf19191e02929894,0x1e041411e0424a33,0x5df6ca6ca3e02121,0xf151b33dfe65df46,0x1fa5df1ea5dfda5d,0x7b15b1e85df775df,0x7b1b5df10b5df7b1,0xb5b15b9a5df995df,0x15b1a55df955df15,0x1a6c6ca5b110e5b1,0xdf13b5df12b5df15,0xf5b15b0035b5b4b5,0x33df15bf65df565d,0xa95dff85df875dfc,0xa5b10e5b111aa5df,0x5df5115b5b16ca6c,0xf6b5df115b5b115b,0x30e5b15b5b117b5d,0xb5b3e05b15b5b101,0xbb0f0b28f550b05,0x75df0b665df0b8cf,0x3df1e010b8b5df10,0xf5975df5983df5d3,0x1e019b5df515095d,0xfba5df2a5dfb95df,0xe01bb5dfab5df1e4,0x5b001015bcb5df11,0x38f550b05b0de5b0,0x65df0b9cf0b72f0b,0xe33df1e0175df0b7,0x5df5a75df5a83df5,0xc95df884df2e0519,0x2e060fca5df3a5df,0xb8b29498000655df,0xcb66cb7007733798,0x8487473e0332994,0x46611e01e3424fb0,0x8b8b73e0334043df,0xb331b00db5df4427,0x3e033166201b1b01,0x191e01e329298949,0x1e01e3424143df19,0xe021211e01e34141,0xb55000600601e33,0xb00cd1df0b1b1df,0xbacf8b8b0b1bf44,0x1e0cb66cb7007a77,0xdf00471df51bf757,0x611e0533cc522343,0x55b3df5443df16,0xf7eb5df71e0470df,0x4fb5df4343dfac,0x6101b1b02c1b1b7b,0xf2ea7a73e07b7b16,0x3df4ba3df4cc543d,0xe7b1b2c1b7b5337c,0x30005b665b03001,0x43df02fea001e5b3,0x5e35df5b3f549f56,0xc45df7b7b1e5b1e0,0x1e5b0301e5b1e07b,0xb0b2b0bab550b3e0,0x5743df1e11e01e1b,0x11e05e11e01e152b,0x600601e13e01e]) (by decide +kernel)
def n129_d8_16 := Packed.states xRoots6 wBank 10 32 [0x71247f0687e0687f,0x85b8080113e210f,0x10b6068042d81a0,0x20216f3e0085b926,0x4c042dc42010b712,0x20044b8100212e5,0x4761fcdd1fc601fc,0x79243f9203fa963f,0x1f1887f1487f1e07,0x13ea60104f9aa041,0x227c520209f02078,0x7e968fe040be040c,0x27e1fe7d1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_16 : LevelN true n129_T 8 n129_d8_16 := n129_g8 (decHints n129_P 1329 [0x300f392929894933,0x91919a32df93c91e,0x700307928b8b9894,0xdf2338cb66cba779,0x89490c5df1313255,0xf93c91e300f32929,0x424843df19191c5d,0xc4e14df1e38c3df3,0xdf460df2e3414143,0x55df3212123c2be4,0x2c5df1e11e312e33,0x33424fb338387471,0x244661400cc34000,0xe4df414f04df4333,0x73c5df1313455dfc,0x5df2a43df238b78b,0xdf6b24245c5df24c,0xe4df33323353ff14,0x1b1b00301b2212d,0xdf13555df26611b0,0x14d110c164d66c5,0xb112c5df0c5df11,0x6c5df13c5df151bc,0x102df110b0100fd1,0xf116b4df5119c3df,0xe3000655df01d10d,0x55df332839300f91,0x3c92929894933132,0x2989491919252df9,0x5df1191962f00929,0x38c5df2e300f337c,0xe3355df2e39c5df3,0xdf93c92929894912,0xf424b43df1919ac5,0xe4df414143c4024d,0xc5df1e1212123c2e,0x491e3a7e300f331b,0x90b9292900f8900f,0x4c43df11900f190b,0xf414140b4124df42,0xf1e1212120b2fe4d,0x949534342e31cc5d,0x24dc5df414524338,0x5df8351414140054,0x455df3334343338c,0x424e43df33894913,0xdf244141400ea3df,0xc5df10f4df414224,0xf32322e39c5df23e,0xdf2f43df2929555d,0x5df24240d5df2fc5,0xf4df3353f324df1d,0x2121200360df2121,0xb3332323332d5df1,0xf424e43df2929137,0x12007a4df332053d,0xd5df12122f4df212,0xbab550b01000fe13,0x3df1e01e1bb0b2b0,0x1e11e01e152b515,0xc4d0c10c4d1012e,0xd0c4d0c4d0c50c0b,0x1bc5df7c5df10104,0x1ec5df151cc5df0b,0x55df03d5df12d5df,0xa10df0b2bf550b06,0xdf5253df1e0bcf0b,0xf117ab4b75e05c83,0x24df63364b22453d,0xab1ab4b36634b004,0x854df4b114b553df,0xdf11755df3f4df11,0x44453df7bb2b7030,0x5f4df61b1b6112b,0xb111b1b16621b2b0,0x1855df1221b05df2,0xf78d650df7c50df1,0x5f4df4d5df44424d,0x16001060c5d5df22,0xdfe5f13664d6315b,0x14d17b4df4d11ac3,0x4d6e1a55df955df1,0x424fb33888387471,0x4661400524df3663,0x79c1333b55df4133,0xf26d5df22238b78b,0xf624df6b24247d5d,0x61b221333233a54d,0x61b2008d5df1b663,0x50df1333c55df1b6,0x302df38d7650df79,0xdf4524df753df15b,0xc27b443bc3df49d5,0x65b6aa5b38b4df22,0x35b5b665b65b1330,0xb75b5b15b10e5b2e,0x14b22953df117ab4,0xab00166506006133,0x514b314df112b4b1,0x72793f1e15b5df11,0x2a53df228b28b78b,0xb2424bd5df2ad5df,0x11e27f4df22198f6,0x1b31b21b26b5df22,0x298f1060622323,0x4953df7bb2b70626,0x600611b1b1112b4,0x112bb53df001662b,0xb5df112b12b3e4df,0xdf9b10b1e1a3f117,0xbb5ab59bab111352,0xb5df119bbbb0f9b1,0x50b06060b18d3e18,0xf1155151e12b5ab5,0x152b55dd5df1cd5d,0x6065153e1ed5df51,0xf53df110bab4b0b0,0xb6006151e14b2b4b,0x24df1151112b4b1a,0xb93f119b5df114b7,0xbb0bb0fc9f2b0b1b,0xdf2b063df540df2b,0xe5df2bfd5df1cd5,0x2b1e11e5df2b52b5,0xab5df1e12b8f4df1,0x198f3e1640df2b11,0xdf0bbb2b0b06062b,0x612b3e12b55f53,0xf112b1112b163df6,0xa3f11bb5df2b9f4d,0x1bb0bb0f0bab550b,0xe152b5463df1e05e,0x3e01e11e05e11e05,0x3df00ab5ab757666,0x6610660133152266,0xb71e011005763df1,0x11e04242e5df8b78,0x266106601b331b2,0x2b4663dfbb72b71e,0x661066011b1b1004,0x1e011001]) (by decide +kernel)
def n129_d8_17 := Packed.states xRoots6 wBank 10 2 [0x4bc774b877]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l8_17 : LevelN true n129_T 8 n129_d8_17 := n129_g8 (decHints n129_P 82 [0x191e01e329298949,0x1e01e3424863df19,0xa021211e01e34141,0xbab550b3e01e31e0,0xe5b1e01e1bb0b2b0,0x1e01e152b5963df1,0xa01e5b1e01e11e5b,0x3e01e5b1e0]) (by decide +kernel)
def n129_d8 : List (List Nat) := ((((n129_d8_0 ++ n129_d8_1) ++ (n129_d8_2 ++ n129_d8_3)) ++ ((n129_d8_4 ++ n129_d8_5) ++ (n129_d8_6 ++ (n129_d8_7 ++ n129_d8_8)))) ++ (((n129_d8_9 ++ n129_d8_10) ++ (n129_d8_11 ++ n129_d8_12)) ++ ((n129_d8_13 ++ n129_d8_14) ++ (n129_d8_15 ++ (n129_d8_16 ++ n129_d8_17)))))
theorem n129_l8 : LevelN true n129_T 8 n129_d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n129_l8_0 n129_l8_1) (LevelN_append n129_l8_2 n129_l8_3)) (LevelN_append (LevelN_append n129_l8_4 n129_l8_5) (LevelN_append n129_l8_6 (LevelN_append n129_l8_7 n129_l8_8)))) (LevelN_append (LevelN_append (LevelN_append n129_l8_9 n129_l8_10) (LevelN_append n129_l8_11 n129_l8_12)) (LevelN_append (LevelN_append n129_l8_13 n129_l8_14) (LevelN_append n129_l8_15 (LevelN_append n129_l8_16 n129_l8_17)))))
def n129_x8 := toC16 n129_d8
set_option maxHeartbeats 0 in
theorem n129_len8 : 546 = n129_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n129_g9 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 546) (nx := n129_x8) hs n129_cfg n129_l8 n129_len8 rfl
def n129_d9_0 := Packed.states xRoots6 wBank 10 32 [0x70307f0247f04c7f,0x7e178fe028fe1c8f,0x1fc3e1fc011fc0b1,0x3f81c3f83a3f822,0x1c7f0f47f0347f12,0xb0fe138fe500fe0,0x4101fc611fc2e1fc,0x789a3f8143f8363f,0x7f1287f0607f05c7,0xfe000ee000fe258,0xbe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l9_0 : LevelN true n129_T 9 n129_d9_0 := n129_g9 (decHints n129_P 3029 [0xe78c6e76b776b3e7,0x42d6b6b46b4e77d2,0x45420f5410f46b44,0xf0e6b44b4ad4b6b,0x48b8b6b6b8b451f3,0xf56b43434e0f46b,0x4b64cb4b6b405047,0x40f9d0df44bdcb46,0x40df240df4bc3f55,0xb90f45480f61f4b2,0x240df550f4b44b44,0xa0f02f1e76b75f0f,0x871f866f88bdd8b8,0xf0881f76f92f8383,0x6ab68cbaba2f80d3,0x91f01fe76b777cb8,0x86f888f3fe3fb2f8,0x812f8a1fc2f8d9f8,0xf96f8ab822fabd2f,0xfb6f04fc90df88a6,0xd6fab6d6dabc6fe9,0x8abd01df80af8f9f,0xbe6f6d6d14fab8ab,0xdf6b2a0ff6f78b7a,0xb1f277707f26b111,0xf511df17f21b21b2,0xcbbb27f201af0232,0x5e78b4e7cb26bb62,0xd0df2e737f2e72af,0x7f223af57f2247f8,0xbe2f34f77ff11df6,0xdf2c1f1e2bbededb,0x1df01f2bb2bb2421,0xb2bb87f2721df262,0xbbf2feded42fbb2b,0x42444f5e73773be7,0xf6b2e34af2e397f3,0xdf2e34141403f4a7,0xf8b31b38b31b36d0,0xf3777212126af211,0x331df2e312e3231d,0xcb36363cb3330303,0xb971f8737113f1e1,0x28b9b1f27af96b86,0xdf731df77754f98b,0x31df90931df09831,0x8c77cb969b69cb1a,0x8af2e737772af5e7,0x31df8828c31df4e7,0x1874f864f8b7f33d,0x3d0df2384f328ab8,0xf2bb212341df294f,0x3641df3541df441d,0xaf313841df1741df,0xc7fc0fc0fa41df19,0xe707703e78afae71,0xf5a4f5d41df5aaf1,0x6b2e0051df2e05ba,0x51df58c0df5151df,0xe0fc0dffc0dfd7f2,0x8b0e7f0451df2,0xf8c0df8c0dfb4f8b,0xe0951df0caf4e0c4,0x8c0dff7fa51df032,0xcb5e077708f8c0df,0xdf707cb0660060cb,0xb6bdaf6b0b81fd51,0xb32f061dff51df0,0x1df161df0b8b5d8b,0x3361df30b831df26,0xbcb8d777461df0b,0x5e77d77cb0b6d0f6,0x1df18f4e704e737f,0x61df861df761df66,0x61dffafb61dfeaf9,0xfd0ff61df0bf00d,0xc0df38f28f071dfd,0x471df01bfbc0dfb,0xd0f771df671df2bf,0x5f00f4fd1f21fd0f,0xfd0fd71dfc71df0,0xf0081df31fe71dfd,0xbf281df7eb03bfd0,0x6beba0f481df7eb4,0xfebebddebeb91f6b,0xebc31dfeb44feb47,0xdfdbdbeb18febaaf,0xe6b58f23f5bf7c0,0xbfb1ba81df15f6bf,0xd81dfc81dfb81df1,0xbf9bf08bf07bf33f,0xdb66491dfdb1bbfa,0xbcbf1691df591df6,0x6b6b23f5bfdbf6b6,0xc91df0cffbf6bebf,0x91df6be91df1cf6b,0xdb2a1df2cf68f6bf,0xa1df4a1df3cf6bdb,0x5cf7a1df4cffbfb5,0xca1df7cf6cf9a1df,0xf9cf8cfda1dfdbdb,0xf3b1dfbcf1b1dfac,0x1df5b1dfdbdb4b1d,0xcf8b1dfdbdb78f6b,0x782828b2f846b48c,0xf85884488b8748b4,0xbf6b6b4b8ab8661d,0x51e46b6b46b46b2d,0x26b58f244b44b454,0x422b24b25288f244,0x4bb1df51b434341b,0x1464b6414b6b4050,0xeb1df454db1dfdcf,0x30df5ecf4b44b44b,0x28b28b27250c1df9,0xb6b21c1df23f5bf7,0xc1df21b232321b26,0xcf4c1df0203c1df2,0x2d6b212b6262b12f,0xf22a90df2f3fe3f2,0x1df2d41df3e2a90d,0xb223f5bf2b2bb276,0xf6b227c1df35f0e6,0xc2b6b9c1df6b8c1d,0xdf2ac1df1e22bfcf,0x2b2dc1dfcc1dfbc1,0x45f2e1fec1df22b2,0xdf2b22b22b1d1df2,0xf8742b65ffcfc2d1,0xc1df1e6b4786b475,0xb4a8f41b41b46b41,0x6464b14b8f504056,0x7f8190df8844814b,0xab8861df85884485,0x435f0e6b46b6b4b8,0xb45485f5462f46b4,0x4a5f6b44b495f4b6,0x4bcd1df55b5ff1f4,0xc8fdd1df4b56f56f,0x4b44b44bfd1df454,0x851e1df56f50e1df,0x44871f8742e1df47,0x97f383af8990df88,0x61df8a4f8d31df83,0x5f3e1df33318ab89,0xb44e1df41bfb1b41,0x1df04c5f5e1df6b6,0x64b64118e1df407e,0x36b347c1df4ebf14,0xae1df49e1df6b433,0xd5ffb33d8f44b414,0x1fe1dfee1dfde1df,0x31f1df0f1df19c9c,0xf1df13f1df32f1df,0xc6f1df15f1df3134,0xf896b4917f1df9c9,0xf3733372e3292986,0x6b1919eaf9598f1d,0x6b3e36b36b424fbf,0x331b2e3414145453,0x52af1df9f1df31b3,0x6e3bf1df1e321212,0x1df11e30303cf1df,0x1df1e133663363df,0x2dfff1df33731ef,0x1b3102df33771e30,0x30303e31b333e5f3,0xf4913636333302df,0x7f2e32929d9f8910,0xf1919b61df9baf9b,0x2e362f424c91df0c,0x341414f8f4e8f36b,0x212702df2602df1e,0x11e312e3802df321,0xa02df8741902df1e,0x41b6b6b4333786b4,0x2df6b4b02df6b1b,0x4b14f5f504056b41,0x85c0df8844811646,0xab8faf858833867f,0x6b3336b446b46b18,0x3d02df44b4145453,0xf02df55e02dff1f3,0x12df1e20dfe20df1,0x31212df353112df0,0xdfe20df5312df131,0xf75512df574c1412,0x2f520f54c81f612d,0x1df4c5a0df4ca1fc,0x4c64f4ca7f4cf1,0x9b0df9d9d4cd61df,0x12df533f712df000,0x12df52c1df912df8,0xc12df35c5fb12dfa,0x12df6b6b5d12df53,0x91df1cf1569d651e,0x9e1df85f58c1df5e,0xdf6b50006b05e8f5,0x22df022df59d5f12,0x222df060df060df1,0x9d9d422df322df00,0x722df622df522df,0xa22df922df822df0,0xdfc22dfb22df9d9d,0x84480e22df9d0d22,0xe0844877f84b0df8,0x8ab8f22df0700072,0x3e06b02e46b46b4b,0x44032df44b44b06b,0x2e0132df2e05b0df,0x40dfa40df4b232df,0x432df009f4e04ba,0x44b44b532df032e,0x660060632df18e,0xe0832df732df0070,0xa32df00019f00771,0x32df31e0b32df000,0xe0e32dfd32df1e0c,0x50bf32df10060664,0x34f0b3a0df0b12f5,0xf0b1e074f0b03f0b,0xf5f91dfba0df0b93,0x5f8f5ae1df59c1d,0xf593f5042df06b2e,0xdfd50df242df142d,0x3f93f342df1e0d50,0x3f542df3e0442df9,0x2df8743e029f93f9,0xf0e6b4000786b474,0xdf0e6b4942df842d,0x434346b4b42dfa42,0x64b1419f6b5c42df,0xf8d2f846b4814b64,0xf0088448e2f86a0d,0x6b468f6b4b8ab80b,0xb06b0006b51e46b4,0xa0df44d42df44b44,0xf4bf42df00e42df7,0x152df06f4bb9fb9,0xf4b44b44b252df40,0x710452dfb9f0352d,0x9bad4b9bcb171cb1,0x1e1bb9b2b9b22fab,0xe6f61df9b151df9b,0x111552df11166612,0x102e1313111652df,0x1df2cf616752df10,0xdf1e195f4b2b4b2a,0x13e64b042df4bf12,0x2b952df2b852df2e,0xe6161e1a52df11e6,0x678cb4cb8741e612,0x2df114b52df11466,0x4011414343414c5,0xf846b48616d52df1,0xf8588448bb82b896,0x42b43cf6b1e6071d,0x412e61645451e46b,0x112e62b55e52df14,0x1e612e61414f52df,0x2062df272a6f2bd2,0x51df22332e2b1f27,0xf162df12bb228f22,0x6b39f262df26b215,0xf33d8fa5f224a1df,0xdf032df022dfd02d,0x1b10d0d1d42df142,0x26f0216f462df3e,0xe1b1262b621149f2,0xb212962df2862df4,0x2df3b62dfa62df22,0xf313e62df173f3c6,0x9f0d0d072df1f62d,0x84f2e32929894915,0x98b38b3738b37373,0x5a1df191938f9d7f,0xdf6b2e369f2e3424,0x1b41414242df4122,0x1b2121289f279f7e,0x3672df6e336f30e,0xf1e1336363133303,0xc04f5c40f5c1772d,0xf75c972df872df75,0xc1f5c5d5c32fa72d,0xbf005c94f5c11f5c,0x72dfd90df7c7c5c1,0xd72df6bc72df33fb,0xf4cf6bf72dfe72df,0x1dfd5fb5fac1df88,0x22dfe02df602dfaf,0xc7c852dfe42df002,0x6f082df000e52df7,0x82df1b7b1b182df1,0x582df482df382df2,0x7c67c1782df682df,0xb79f862df1882df6,0x82df000982df07b7,0xf7c7ca82df582df4,0xd82dfc82dfb82d,0xc092dff82dfe82df,0x392df99f192df7c7,0x5e2b6f2520a9f7c0,0x8b07070471df2e0,0x1df2b2bb28b08b07,0x1df5bc1df225cf7a,0xdf0592df2e0522de,0x2b792df06b2e0692,0xe0982df01e2598f5,0x4e022b22b0682df3,0x2df0301b0001b01b,0x92df18e022b22b89,0x92df070006600609,0x2df0006b0007000a,0x1b1b1e0c92df00b9,0xe92dfd92df001b0,0xbf92df10060664e,0x21df0b46f0be9f55,0x1e0341df0b6af0b4,0xa1df390df0ba3f0b,0x5dc1dfcc1df56cf9,0xf1e05702df5ee1df,0x9f962df5a3f5952d,0xdf00a2df2e02c2c8,0xe02a2dfa3fa3f1a2,0xa2dfa3fa3f3a2df3,0xf2728b28b2723e04,0xac6b26b5a2df2c1d,0x232321b20007a2df,0x92df582df482df1b,0x2c3f212b6262b12c,0x2bf0451df06e2c6f,0x227cf2b2bb2671df,0x2df22fe1dfcd1df,0xf2bf42df00322dff,0xf482df1e22b82f82,0x22b00a2df000582d,0x2009a2df8a2df22b,0x2df2b22b22baa2df,0x4b9b0ca2df82f0ba,0x9bcb171cb171ab9b,0x9bb4f9b1e1bb9b2b,0xdf16b1111e6771df,0x4b2b4bca1df11da2,0xb342df4b422df1e1,0x2e11b11b1114e64,0xdf1e1616ea2df101,0x13e62b1a2df2ba82,0x1e612e61e1fa2df1,0x26b112728b28b272,0x2321b26660b2df11,0x1b2df10201121b23,0x2c4f6e2ab24b2616,0x4b22da1df12e621f,0x442df4b522df1221,0xf2b82df1e212e64b,0x2b2df12e61622a2d,0x1fa1e612e6161212,0xdf7a01fa1cad6fa6,0xf5b2df7a4b2df3b2,0xdfaa231df3aa831d,0xbad1fa0a541df441,0xfec1dfdcf8cf6ca5,0xb2dfc5f6b2dfdd1d,0x2df9b2df8b2df6b7,0xf31f1df0f1df6bab,0xf012df802df3bf1d,0xb106f00622df112d,0xb2df16fbb2df15b5,0xb7beb2dfdb2df1bc,0xb36f3b62dfa62df1,0x18a2df00c82df1e7,0x65b1133300015b5b,0xb2df33000301165b,0x1e5b1c2df10c2dff,0xf5b03c2df12c2df3,0x1caf9fa80fa04c2d,0x2dfa5c2dfa621dfa,0xcf6ca5baf4fa0a6c,0xc2dfc8fe1fdb1df9,0xac2df9c2df8c2df7,0x52df152df00722df,0xfbc2dff52df5b5ba,0xd82df7bdc2dfcc2d,0x5b5bfa2df9a2df00,0xf0c2dffb2df2b2df,0x2df5b5bfc2dfec2d,0xf5b02d2df1d2df0d,0x1e32929894903d2d,0x194d2df0700072e0,0xdf2e01e3424acf19,0x1e341416b2e05d2,0x16d2df01b0001b2e,0x3ec2df033e030212,0x600607d2df18e01e,6]) (by decide +kernel)
def n129_d9_1 := Packed.states xRoots6 wBank 10 9 [0x7010770107f0b07f,0x3e040fe158fe140f,0x14d1fc0217c081]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l9_1 : LevelN true n129_T 9 n129_d9_1 := n129_g9 (decHints n129_P 719 [0xb00070008d2df070,0xb01b0009d2df0006,0xdfbd2df00ad2df01,0x2df10060664e0cd2,0x270df0b0af550bdd,0x641df330b721df0b,0xb1df10b370df11e0,0xe05332f1df545f51,0x33c62df1370df511,0x370df370df11e02c,0x3733e03131032e01,0x771e3fd2dfed2df3,0x1b30e2df3336b333,0x330001b3331e2df3,0x94913636333bd2df,0x41df2e300f329298,0x24bcf191905f0097,0xf212df2e33f1df34,0x373f34141400822d,0x1200e82df360df2e,0xc2dffb2df33212,0x1011331333130300,0xe2df3e2df302e2df,0x6e2df35e2df00f34,0x2df38e2df37e2df3,0xd2df0c2dffb2df9e,0xdf00f90f00f1313c,0x7f00f260df00fd01,0xf4d1c71df0000f8,0xd1dfeb1df3b1df10,0x2df00922dffd1df1,0xf00f82df14d4d125,0xae2df114d4d1aa2d,0xb9b4b9b0be2df4d0,0x71cb171bb9b2b9ba,0xf9b841df13131cb1,0xb1df1e6d71df9bf7,0x2df16b1114b2b4b4,0xdf11334f1df111ce,0xe6164b542df4ba22,0x11b1de2df11b1111,0x2b092df1133e62df,0x1166612e62b3a2df,0xdf1636ee2df10101,0x1e61633e613131c2,0x36b33373cb3cb373,0xf2df31b3fe2df33,0xf30303336661b333,0x3292989496361f2d,0x6e71df908f99af2e,0xf1df34245b1df12e,0xe6429f4b22df1e35,0x2192df1e3f62df31,0x32c2df31e624a2df,0xb4b9b1e613e6361e,0x172e1bb9b2b9bab9,0x1631f009bcb171cb,0x14b2b4b6b1df12e6,0x22df112f2df16b4e,0x2df5e12e6164b00c,0xb0099f114f2df13f,0xf1311131e12e6162,0xe612e61611001d2d,0xfc9f50fc9f06e601,0x42fc9f540dfc9f14,0x5f2df1a41df11c9f,0x8f081df00c9f1c9f,0xdf0e1df2d1dfecf7,0x6f2df1312df116f1,0x2df00d22df17f2df,0xf1640df11072df35,0x392df19f2df8f2d,0xdf3c2df1e1ba2df0,0x3fe6ae2df1002d2,0xce6fbcf0fbcaf2df,0xbc13fbcf2fbc83fb,0xf8b1df3bf00bcc7f,0xf1df1e1df65f0c1d,0x412df902dfef1df7,0xf59f452df00e22df,0x2df00a9ffdfd772d,0xdf003d2df4c2dfca,0xcb0cb070be2df2e2,0xbf2df0006b00070,0xdf2df000cf2df00,0xf2df11e0ef2df31e,0xb550baf2df601e6f,0x61e01e1bb0b2b0ba,0x61e01e152b5ccf1e,0xe63e01e61e01e11e,0x2e602]) (by decide +kernel)
def n129_d9 : List (List Nat) := (n129_d9_0 ++ n129_d9_1)
theorem n129_l9 : LevelN true n129_T 9 n129_d9 := (LevelN_append n129_l9_0 n129_l9_1)
def n129_x9 := toC16 n129_d9
set_option maxHeartbeats 0 in
theorem n129_len9 : 41 = n129_d9.length := by decide +kernel
def n129_d10_0 := Packed.states xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l10_0 : LevelN true n129_T 10 n129_d10_0 := levelStep_fast (nl := 41) (nx := n129_x9) (decHints n129_P 64 [0x10f72d78b77d78c7,0xcb76730f7ad720f7,0x3f40fbd70fe0f51f,0xf0f50f90f80f61fc,0x2f71f66f66a0f02f,0x2fd3f81f76f1b1b9,0xff3fe3fb2f6691fa,0x6612fa1fc2fd9f86,0x4fa6f6696f22fd2f,0]) n129_cfg n129_l9 n129_len9 rfl (by decide +kernel)
def n129_d10 : List (List Nat) := n129_d10_0
theorem n129_l10 : LevelN true n129_T 10 n129_d10 := n129_l10_0
set_option maxHeartbeats 0 in
theorem n129_L : LowN true n129_R n129_T 11 := lowSearch n129_B n129_l10 (by decide +kernel)

def raw : Nat := 12318436661686952160
def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [13]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n129_T) (V := 13) (p0 := 16) (p1 := 50) (p2 := 54) (p3 := 62)
    (by decide +kernel) (by decide +kernel) n129_B n129_L h hlt

end PEqualNP.Outside.V_meta_128685__k13

theorem PEqualNP.Outside.V_meta_128685__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12318436661686952160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12318436661686952160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128685__k13.upper, PEqualNP.Outside.V_meta_128685__k13.lower⟩
