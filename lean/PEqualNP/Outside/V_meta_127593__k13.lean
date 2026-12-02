import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127593__k13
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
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

def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)

theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm1OK T p0 p1 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm1OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt1
    have h0 : C.gates.countP isNot = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

theorem tooSmall_zero_not {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)


def w0 := 12297829382473034410
def w1 := 12731870419501494448
def w2 := 16927600444109941482
def w3 := 17361641481138401520
def w4 := 17216961135462248174
def w5 := 4919131752989213764
def w6 := 13889313184910721216
def w7 := 3472328296227680304
def w8 := 14757395258967641292
def w9 := 9838263505978427528
def w10 := 17506321826814554866
def w11 := 15046755950319947984
def w12 := 17651002172490708212
def w13 := 17072280789786094828
def w14 := 5497853135693827148
def w15 := 14468034567615334600
def w16 := 3617008641903833650
def w17 := 723401728380766730
def w18 := 5787213827046133840
def w19 := 3038287259199220266
def w20 := 12153149036796881064
def w21 := 6076574518398440532
def w22 := 868082074056920076
def w23 := 2459565876494606882
def w24 := 11574427654092267680
def w25 := 18085043209519168250
def w26 := 18229723555195321596
def w27 := 16204198715729174752
def w28 := 15914838024376868060
def w29 := 18374966859414961920
def w30 := 70369817935872250
def w31 := 768438411859724970
def w32 := 6147507294877799760
def w33 := 67555025218437360
def w34 := 1080880403494997760
def w35 := 12249977906276641280
def w36 := 18422818335611355050
def w37 := 17294086455919964160
def w38 := 18442521884633399280
def w39 := 18446462603027742720
def w40 := 57421771435671756
def w41 := 12144141700101089416
def w42 := 8102099357864587376
def w43 := 5832250510525092080
def w44 := 3074316605982386858
def w45 := 18216212550151634124
def w46 := 922126094231669964
def w47 := 3526372316402430192
def w48 := 3029279922503428618
def w49 := 13902824189954408688
def w50 := 3674993371882992384
def w51 := 3458817291183992832
def w52 := 9259542123273814144
def w53 := 9799982325021313024
def w54 := 8574984534393648896
def w55 := 15924971278159633664
def w56 := 11529390970613309440
def w57 := 6845575888801652480
def w58 := 4957412933946328268
def w59 := 14699973487531969536
def w60 := 13835269164735971328
def w61 := 4539697694678990592
def w62 := 9982943851654580874
def w63 := 14916149568230969088
def w64 := 2497847057451721386
def w65 := 9847833801217706154
def w66 := 14902075604643794638
def w67 := 17510262536618963712
def w68 := 17197820544983690922
def w69 := 13892690936171643084
def w70 := 18432388630850633676
def w71 := 18062524867779689130
def w72 := 18374686483949813760
def w73 := 18446727516610621680
def w74 := 1085086035472220160
def w75 := 1152641060690657520
def w76 := 307375364743889988
def w77 := 18446726485818470400
def w78 := 1152640029898506240
def w79 := 71776119077928960
def w80 := 17365598692207165440
def w81 := 1148435428713435120
def w82 := 18442240478376099840
def w83 := 18379172491392184320
def w84 := 18442505391958978800
def w85 := 17365862574997893120
def w86 := 1081145317077876720
def w87 := 18442256971050520320
def w88 := 18378908608601456640
def w89 := 18374950366740541440
def w90 := 18442241509168251120
def w91 := 1081144286285725440
def w92 := 1085350949055099120
def w93 := 17361376567555522560
def w94 := 17365863605790044400
def w95 := 72041032660807920
def w96 := 18374702976624234240
def w97 := 18379188984066604800
def w98 := 17294102948594384640
def w99 := 67818908009165040
def w100 := 1085366410937368320
def w101 := 17294087486712115440
def w102 := 17293822573129236480
def w103 := 264913582878960
def w104 := 18446463633819894000
def w105 := 1080863910820577280
def w106 := 18446479095702163200
def w107 := 18442520853841248000
def w108 := 71777149870080240
def w109 := 280375465148160
def w110 := 17361640450346250240
def w111 := 1085102528146640640
def w112 := 17361657973812822000
def w113 := 17361377598347673840
def w114 := 18446742978492890880
def w115 := 17721934948970067440
def w116 := 12587190073825341102
def w117 := 18226345803934399728
def w118 := 12658122850304700330
def w119 := 6124988953138320640
def w120 := 229687085742687024
def w121 := 765623619142290080
def w122 := 4968672104816067828
def w123 := 14754017507706719424
def w124 := 18014673391583296000
def w125 := 382811809571145040
def w126 := 918748342970748096
def w127 := 427848493050103280
def w128 := 932259348014435568
def w129 := 17582321230185296896
def w130 := 792645629229665024
def w131 := 18154287110368066544
def w132 := 13474975696904305408
def w133 := 17601461820663854148
def w134 := 13524516048731159472
def w135 := 5711777382218878788
def w136 := 3673304496252531450
def w137 := 18028747355170470450
def w138 := 15875430926332779600
def w139 := 5826620925090222300
def w140 := 4551519824092217130
def w141 := 17555862178641408930
def w142 := 15402545749803718080
def w143 := 6704836252929907980
def w144 := 360293467831665920
def w145 := 864704322795998208
def w146 := 12610271374108307200
def w147 := 1083695196212432650
def w148 := 17365019232399323388
def w149 := 1012762419733073422
def w150 := 8608480056630015744
def w151 := 47851476196393130
def w152 := 17361553176610775200
def w153 := 18413248040372076424
def w154 := 18394107449893519172
def w155 := 18420003542893920160
def w156 := 18446639212082995360
def w157 := 18397485201154441040
def w158 := 18446550907555369040
def w159 := 187647121205930
def w160 := 17339123139398922400
def w161 := 281105609588650
def w162 := 17316604797659443280
def w163 := 18446463333172183210
def w164 := 18446650250148948650
def w165 := 5787390436101386480
def w166 := 18422817605466914560
def w167 := 12297641735351828480
def w168 := 71776849222369450
def w169 := 17361464872083148880
def w170 := 18374967589559402410
def w171 := 11574515958619894000
def w172 := 18398892232440938240
def w173 := 18429010879589711808
def w174 := 17307597460963651632
def w175 := 3472540227093983472
def w176 := 18432387754677305088
def w177 := 18374967890207113200
def w178 := 12297828652328593920
def w179 := 6148914326164296960
def w180 := 6148820867675914240
def w181 := 14757170082422194176
def w182 := 10342674360942759816
def w183 := 17870556004450629632
def w184 := 504410854964332288
def w185 := 11577242446809702570
def w186 := 17940362863843014904
def w187 := 720586935663331840
def w188 := 18431262713763659720
def w189 := 14738254668489084040
def w190 := 18378344610675883788
def w191 := 18228597638108347640
def w192 := 14756269341880667336
def w193 := 18443647801720373236
def w194 := 68680942305411316
def w195 := 17312101129311547456
def w196 := 1082006320581971716
def w197 := 56295854348697800
def w198 := 790956753599204090
def w199 := 14701099404618943492
def w200 := 866956156969946120
def w201 := 1128731879691390890
def w202 := 13890439101997695172
def w203 := 3377751260921868
def w204 := 18445336677350834170
def w205 := 289360691352306692
def w206 := 19140590478557252
def w207 := 14703351238792891404
def w208 := 18410996206198128512
def w209 := 14178673876263027908
def w210 := 11719107999768421026
def w211 := 12288259087233755784
def w212 := 12295014589755599520
def w213 := 1084258154755919628
def w214 := 3684563667122271010
def w215 := 12259548201515919906
def w216 := 71776943711649984
def w217 := 18389041707765399552
def w218 := 4557430618215890688
def w219 := 54308109123907824
def w220 := 17361429550272098352
def w221 := 17216886076613765802
def w222 := 14757394382794312704
def w223 := 13889101254044418048
def w224 := 18446674533894045888
def w225 := 211930866303168
def w226 := 4557361348983324672
def w227 := 18446463479201071308
def w228 := 225176545447116
def w229 := 18374967735588290508
def w230 := 868294004923223244
def w231 := 14757183328101338124
def w232 := 14699974363705298124
def w233 := 17732923536900096
def w234 := 13455119822572105776
def w235 := 3472480621537835706
def w236 := 13455272147882261178
def w237 := 18446515585744318512
def w238 := 71776325236359216
def w239 := 14974187289516638208
def w240 := 17733129695330352
def w241 := 4222124651642880
def w242 := 14355223815585792
def w243 := 9757796331596458
def w244 := 16927554084232937664
def w245 := 57420895262343168
def w246 := 67553994426286080
def w247 := 13889359544787725034
def w248 := 18428729679490842624
def w249 := 18446743803126611904
def w250 := 3689292520605548544
def w251 := 144865785184168618
def w252 := 18229445395933298688
def w253 := 70931694147600384
def w254 := 17578393774649966592
def w255 := 68398419356614656
def w256 := 3472275313511104512
def w257 := 18229498378649874480
def w258 := 4557414331699900464
def w259 := 13510798885257216
def w260 := 58265320192671744
def w261 := 18229670572478745804
def w262 := 14974412466062085324
def w263 := 18084972565897067194
def w264 := 18429011085748142064
def w265 := 13889366167627297008
def w266 := 18084954904991541930
def w267 := 17307598285597372656
def w268 := 17348130682253144304
def w269 := 18432107379212156928
def w270 := 12320347380615129770
def w271 := 14770906057852898508
def w272 := 14758239683897969868
def w273 := 17216923606038006988
def w274 := 14757432788391882478
def w275 := 2459715994191571626
def w276 := 17361588498421825728
def w277 := 71776995251257548
def w278 := 17361654726817545468
def w279 := 723578337436019370
def w280 := 14757382013288497344
def w281 := 3689345503322124336
def w282 := 14757448241684217084
def w283 := 18446687779573189836
def w284 := 614750729487779976
def w285 := 9836011671804479616
def w286 := 4918005835902239808
def w287 := 6149102338357657600
def w288 := 12297829379609722880
def w289 := 281470681743360
def w290 := 18084767257870336000
def w291 := 18422537230001831850
def w292 := 18446556422293422080
def w293 := 18446744069414584320
def w294 := 3617006434290642992
def w295 := 6149102336926023680
def w296 := 6148914689804861440
def w297 := 17339122452204154880
def w298 := 6125175870115086080
def w299 := 3688504376926679856
def w300 := 6149008514797120170
def w301 := 18446650245854003200
def w302 := 18446650250148904960
def w303 := 18446744073709486080
def w304 := 18446556425156689920
def w305 := 6149102338352152320
def w306 := 12297923206033571840
def w307 := 6147694899049332720
def w308 := 18446744073692839680
def w309 := 187651416107690
def w310 := 18446650245854046890
def w311 := 18374966859430690800
def w312 := 18446556426571633920
def w313 := 12297923203170304000
def w314 := 18446650247285637120
def w315 := 12297829382472990720
def w316 := 18446462598732840960
def w317 := 6148820870539182080
def w318 := 6148914694099763200
def w319 := 12297923206033615530
def w320 := 12297641735351872170
def w321 := 6148914329027608320
def w322 := 281473545054890
def w323 := 18446556426588323840
def w324 := 12297641736783462400
def w325 := 187649984473770
def w326 := 281474976645120
def w327 := 12297829379609766570
def w328 := 6147694899049289040
def w329 := 18446639207788052480
def w330 := 11574532513023918080
def w331 := 18445335603609009920
def w332 := 361976815754936320
def w333 := 18446468117765816320
def w334 := 275951648832250
def w335 := 18085043205308416000
def w336 := 275955859520250
def w337 := 18084767257870400250
def w338 := 18422537230001766400
def w339 := 4289396650
def w340 := 281109898919850
def w341 := 18085032171453214960
def w342 := 22519028934246640
def w343 := 12297641732488560640
def w344 := 18446744072277852160
def w345 := 281406257299440
def w346 := 6149085781258793200
def w347 := 6149102338273505520
def w348 := 3689348814691381296
def w349 := 281470681805040
def w350 := 12297641736699310320
def w351 := 14974415777431342284
def w352 := 4294901760
def w353 := 1085273682593426090
def w354 := 12297829379778152970
def w355 := 18446650246106647050
def w356 := 3472330503840870962
def w357 := 187647121162240
def w358 := 18446744069414628010
def w359 := 17361641477096079360
def w360 := 4042322160
def w361 := 18442334280461866320
def w362 := 18446556426335703120
def w363 := 18446462602775101440
def w364 := 187651163486970
def w365 := 18446744070846218240
def w366 := 11574515955924992000
def w367 := 5787125525213409520
def w368 := 6148820870370816240
def w369 := 3617008641870147632
def w370 := 6147507297740455920
def w371 := 18084954904823070720
def w372 := 1085367505901322240
def w373 := 6148909175066849520
def w374 := 12297917684137390320
def w375 := 12659524724935557120
def w376 := 17361658034195005440
def w377 := 18446462601596108800
def w378 := 281470681787050
def w379 := 18446462603027786410
def w380 := 18446462600164474880
def w381 := 2863311530
def w382 := 17723165736189296640
def w383 := 6149091298860134640
def w384 := 12297652773417781770
def w385 := 12249978636421081770
def w386 := 12297829382461893120
def w387 := 18446462603011031040
def w388 := 281470681808640
def w389 := 18446650248717314730
def w390 := 6148914691236495360
def w391 := 281410551218160
def w392 := 18442240478376165360
def w393 := 17723165732147036160
def w394 := 12295013902560832000
def w395 := 6147506951280416000
def w396 := 6149091298860072960
def w397 := 18446650250148907530
def w398 := 6148820870370754560
def w399 := 3689345503271596080
def w400 := 3472331607647465520
def w401 := 6872211557990727680
def w402 := 6872316418017198080
def w403 := 47850746051952640
def w404 := 730144440490
def w405 := 18446744073456906480
def w406 := 1085102592318504960
def w407 := 17361652519204354810
def w408 := 18085043209350738160
def w409 := 5787213829741015280
def w410 := 18422818335600213760
def w411 := 18446744072277895850
def w412 := 18374966859426103210
def w413 := 12252792698994076170
def w414 := 18446727512315658240
def w415 := 18446479155831767040
def w416 := 723401731075648170
def w417 := 18446727516610560000
def w418 := 1085086039514480640
def w419 := 71777214293606640
def w420 := 18446462603027804400
def w421 := 18446462598985482240
def w422 := 18446479160126668800
def w423 := 17361376567808163840
def w424 := 18446727516357980400
def w425 := 264917625139440
def w426 := 18446742978476179200
def w427 := 71777214294589440
def w428 := 18374966859431673600
def w429 := 17361658038237327600
def w430 := 17361376567555584240
def s0_T := 1880844493789993498
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,8,16]
def s0_QM : List Nat := [1,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w4,w3],[w5,w0,w3],[w0,w6,w3],[w7,w0,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T := 1736164148113840152
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16]
def s1_QM : List Nat := [1,2,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s1_d_2 : List (List Nat) := [[w9,w4,w3],[w0,w8,w10],[w0,w8,w11],[w0,w8,w12],[w0,w1,w8],[w0,w13,w3],[w14,w0,w3],[w0,w15,w3],[w16,w0,w3],[w17,w18,w8],[w8,w2,w3],[w19,w8,w3],[w20,w8,w3],[w21,w8,w3],[w22,w7,w0]]
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 15 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w9,w0,w8,w3],[w0,w8,w4,w3],[w23,w0,w8,w3],[w5,w0,w8,w3],[w24,w0,w8,w3],[w0,w8,w3,w25],[w17,w0,w8,w3],[w18,w0,w8,w3],[w0,w6,w8,w3],[w0,w8,w3,w26],[w22,w0,w8,w3],[w7,w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 15) (nx := s1_x_2) (decHints s1_P 18 [12734510242861429248,28423090]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 12 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 12) (nx := s1_x_3) (decHints s1_P 12 [204618808509216]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T := 434041037028460038
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8,16,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w25,w26],[w17,w22]]
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w8,w3,w25],[w17,w8,w3],[w0,w3,w26],[w22,w0,w3]]
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 4 [4112]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T := 3182967604875373612
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32]
def s3_QM : List Nat := [1,2,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w8,w27],[w28,w3]]
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w8,w4,w3],[w23,w8,w3],[w24,w8,w3],[w18,w8,w3]]
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T := 164946853241684554
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (50115,4,[0,3,1],false) := mkEqSlice (src := 1) (dst := 2) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (43605,5,[1,2,0],false) := mkEqSlice (src := 0) (dst := 3) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (255,4,[1,0,2],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(50115,4,[0,3,1],false),(43605,5,[1,2,0],false),(52428,4,[0,2,3],false),(255,4,[1,0,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(3,1,2)]),(2,[]),(1,[(2,1,2)]),(3,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,6,9],[0,2,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,64,512]
def s4_QM : List Nat := [1,4,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 6 6 4095 4 12 4096 68736258049 281474976710655 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[3,1,0,5,7,6,2,4,8,9]]
def s4_d_3 : List (List Nat) := [[w14,w0,w3,w29],[w17,w18,w8,w29]]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w24,w0,w8,w3,w29],[w0,w8,w3,w25,w29],[w17,w0,w8,w3,w29],[w18,w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 10 [293953757522]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 4 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 4) (nx := s4_x_4) (decHints s4_P 16 [16150471342981140960,7731]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T := 2893606913523066920
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32]
def s5_QM : List Nat := [1,2,4,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w9,w24],[w17,w23]]
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w9,w0,w3],[w23,w0,w3],[w24,w0,w8],[w17,w0,w8]]
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 4 [4112]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T := 12948046500200494
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32]
def s6_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 4095 4 12 4096 68736258049 281474976710655 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T := 3327647950551526958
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
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T := 770127287490185904
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (39321,4,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (43605,4,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(39321,4,[0,2,3],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(43605,4,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(1,[(1,0,1)]),(3,[]),(1,[(2,0,1)]),(2,[(2,0,1)]),(1,[(0,0,2)]),(2,[(0,0,2)]),(2,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,5,7,9,11],[0,1,2,3,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,32,128,512,2048]
def s8_QM : List Nat := [1,2,4,8,64,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,0,2,4,13,9,10,11,12,3,5,6,7,8,14,15],[16,17,18,19]]
def s8_d_3 : List (List Nat) := [[w30,w0,w8,w3],[w31,w8,w3,w29],[w32,w8,w3,w29],[w33,w34,w0,w8]]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 4 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w24,w0,w8,w3,w29],[w0,w8,w3,w25,w29],[w17,w0,w8,w3,w29],[w18,w0,w8,w3,w29],[w35,w0,w8,w3,w29],[w0,w8,w3,w29,w36],[w0,w8,w37,w3,w29],[w0,w8,w3,w29,w38],[w33,w0,w8,w3,w29],[w34,w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 4) (nx := s8_x_3) (decHints s8_P 34 [1301744807430951425,146419932775756208,262722]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 10 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 10) (nx := s8_x_4) (decHints s8_P 25 [3696113101591942400,8893302004944753376,139]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T := 39070638895976074
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (2863289685,6,[1,2,0,3],false) := mkEqSlice (src := 0) (dst := 4) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(202116108,3,[0,3,4],false),(3233857728,3,[0,3,4],false),(2863289685,6,[1,2,0,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,7,9,10,11,14,15,17,19,23],[0,2,4,5,6,8,12,13,16,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,128,512,1024,2048,16384,32768,131072,524288,8388608]
def s9_QM : List Nat := [1,4,16,32,64,256,4096,8192,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 3 3 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,1]]
def s9_d_5 : List (List Nat) := [[w0,w8,w3,w29,w39]]
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 6 [1114144]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T := 166072770328658510
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (255,3,[1,0,2],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceD := [(3855,3,[0,1,3],false),(255,3,[1,0,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,64,512]
def s10_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,1,3]]
def s10_d_3 : List (List Nat) := [[w17,w0,w8,w29],[w40,w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 4 [12816]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T := 12442509728149187756
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,128]
def s11_QM : List Nat := [1,2,16,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T := 1074687859516641002
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,512,1024,2048]
def s12_QM : List Nat := [1,4,16,256,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T := 11890299134164522
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (2576980377,6,[0,3,2,4],false) := mkEqSlice (src := 0) (dst := 1) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (2779096485,6,[0,3,1,4],false) := mkEqSlice (src := 0) (dst := 2) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (1426085120,4,[1,2,4],false) := mkSlice (w := 8) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (65535,5,[0,3,1,2],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(2576980377,6,[0,3,2,4],false),(2779096485,6,[0,3,1,4],false),(1426085120,4,[1,2,4],false),(202116108,3,[0,3,4],false),(65535,5,[0,3,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,9,10,11,12,13,17,19,21],[0,2,4,6,7,8,14,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,512,1024,2048,4096,8192,131072,524288,2097152]
def s13_QM : List Nat := [1,4,16,64,128,256,16384,32768,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 5 5 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[2,3,0,1,4]]
def s13_d_6 : List (List Nat) := [[w0,w8,w3,w29,w39]]
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 22 [4746827086551724514,1090995800113473]) s13_cfg (LevelN_nil true s13_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T := 7668058320836127338
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,64]
def s14_QM : List Nat := [1,4,16,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 4 4 16 4369 65535 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3,4]]
def s14_d_1 : List (List Nat) := [[w0,w6]]
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 1 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w0,w6,w8],[w0,w6,w3],[w0,w6],[w22,w0,w8],[w7,w0,w3]]
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 1) (nx := s14_x_1) (decHints s14_P 2 [0]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 5 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 5) (nx := s14_x_2) (decHints s14_P 5 [274960]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T := 2938643597002025160
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s15_B s7_B s7_L (by decide +kernel)
def s15_Z : List SliceD := [(61680,4,[0,1,3],false),(43690,4,[1,2,3],false),(65280,4,[0,1,2],false),(52428,3,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2)]),(0,[(2,0,1)]),(2,[]),(2,[(0,0,1)]),(2,[(0,0,2)]),(1,[(2,1,2)]),(3,[]),(2,[(2,0,2)]),(1,[]),(2,[(2,0,1)]),(0,[(0,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,6,7,11,13],[0,1,2,4,5,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,64,128,2048,8192]
def s15_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,3,1,7,9,2,12,14,5,17,18,13,15,16,19,20],[24,26,21,22,28,30,4,6,23,25,27,40,8,29,31,34],[35,42,43,48,51,10,32,33,11,36,37,38,39,41,44,45],[46,47,49,50,52,53,54,55,56,57,58,59]]
def s15_d_2 : List (List Nat) := [[w41,w6,w37]]
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 1 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w42,w0,w8,w37],[w9,w24,w6,w29],[w33,w9,w24,w8],[w9,w0,w6,w37],[w0,w8,w11,w37],[w23,w0,w6,w37],[w43,w0,w8,w37],[w6,w8,w2,w37],[w19,w6,w8,w37],[w44,w8,w3,w29],[w0,w6,w37,w45],[w46,w0,w6,w37],[w47,w0,w8,w37],[w48,w8,w3,w29],[w0,w49,w8,w37],[w46,w50,w0,w3],[w44,w8,w37,w3],[w41,w8,w37,w3],[w46,w51,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 1) (nx := s15_x_2) (decHints s15_P 6 [6447648]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 19 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w52,w0,w8,w3,w29],[w42,w0,w8,w3,w29],[w53,w0,w8,w3,w29],[w54,w0,w8,w3,w29],[w9,w24,w8,w3,w29],[w9,w35,w8,w3,w29],[w9,w0,w6,w3,w29],[w7,w9,w0,w3,w29],[w9,w0,w8,w37,w3],[w33,w9,w0,w8,w3],[w0,w8,w11,w3,w29],[w0,w8,w55,w3,w29],[w23,w0,w6,w3,w29],[w23,w0,w8,w37,w3],[w33,w23,w0,w8,w3],[w14,w0,w8,w3,w29],[w56,w0,w8,w3,w29],[w57,w0,w8,w3,w29],[w24,w0,w6,w8,w29],[w33,w24,w0,w8],[w58,w0,w8,w3,w29],[w43,w0,w8,w3,w29],[w35,w0,w59,w8,w3],[w35,w0,w8,w37,w3],[w6,w8,w2,w3,w29],[w19,w0,w8,w3,w29],[w19,w6,w8,w3,w29],[w19,w8,w3,w29],[w0,w60,w8,w3,w29],[w61,w0,w8,w3,w29],[w0,w6,w8,w37,w29],[w0,w6,w8,w37],[w62,w0,w8,w3,w29],[w0,w8,w63,w3,w29],[w64,w0,w8,w3,w29],[w47,w0,w8,w3,w29],[w0,w59,w8,w37,w3],[w65,w0,w8,w3,w29],[w0,w49,w8,w3,w29],[w50,w0,w8,w37,w3],[w31,w0,w8,w3,w29],[w46,w0,w8,w3,w29],[w56,w0,w8,w37,w3],[w31,w0,w8,w37,w3],[w0,w60,w8,w37,w3],[w0,w8,w37,w3,w45],[w46,w0,w8,w37,w3],[w51,w0,w8,w37,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 19) (nx := s15_x_3) (decHints s15_P 108 [121791507530973797,2499661767179180838,2069122684808210521,2689970845306061472,10498536298039546491,12851872218787549440,12690021128878451470,3196318929842635439,772012995656030386]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 48 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w9,w0,w8,w3,w29],[w23,w0,w8,w3,w29],[w24,w0,w8,w3,w29],[w35,w0,w8,w3,w29],[w0,w6,w8,w3,w29],[w7,w0,w8,w3,w29],[w0,w59,w8,w3,w29],[w50,w0,w8,w3,w29],[w0,w8,w37,w3,w29],[w0,w8,w37,w3],[w33,w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 48) (nx := s15_x_4) (decHints s15_P 234 [3610498701954785843,5457161238328126243,15785460497528275835,7776498518160912931,12880604653761541632,1242010399191130178,4941060944487498551,17016312162016105180,1011820877333979076,14321500554425076739,15065388478044975111,1495860449097495476,1784302946150779918,1374597343241294371,2720739998917827598,13914082619837058081,13632029157307441177,1152338613705387218,12686778757803965440,1653923399515319]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 11 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 11) (nx := s15_x_5) (decHints s15_P 26 [3116791881916484422,10020644733943130368,0]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T := 12172289627275438316
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s16_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T := 9404222468949967490
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,128]
def s17_QM : List Nat := [1,4,8,16,32,64]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 63 2 6 64 65 4095 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3]]
def s17_d_1 : List (List Nat) := [[w17,w9],[w23,w24]]
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 2 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w9,w0,w3],[w23,w0,w3],[w24,w0,w8],[w17,w0,w8]]
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 2) (nx := s17_x_1) (decHints s17_P 4 [272]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 4 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 4) (nx := s17_x_2) (decHints s17_P 4 [12816]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T := 4485090715960753726
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32]
def s18_QM : List Nat := [1,64,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 7 5 3 8 4681 32767 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,3]]
def s18_d_1 : List (List Nat) := [[w8,w10],[w66,w3]]
set_option maxHeartbeats 0 in
theorem s18_l_1 : LevelN true s18_T 1 s18_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 0) rfl rfl (by decide +kernel)
def s18_x_1 := toC16 s18_d_1
theorem s18_n_1 : 2 = s18_d_1.length := rfl
def s18_d_2 : List (List Nat) := [[w8,w4,w3],[w23,w8,w3],[w8,w3,w25],[w17,w8,w3]]
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 2) (nx := s18_x_1) (decHints s18_P 2 [16]) s18_cfg s18_l_1 s18_n_1 rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 4 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 4) (nx := s18_x_2) (decHints s18_P 4 [12816]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T := 3236448666506636522
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (43690,4,[3,1,2],true) := mkSlice (w := 1) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (3855,3,[1,0,3],false) := mkSlice (w := 0) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s19_B s7_B s7_L (by decide +kernel)
def s19_Z : List SliceD := [(21845,4,[1,2,3],false),(43690,4,[3,1,2],true),(65280,4,[0,1,2],false),(52428,4,[0,2,3],false),(3855,3,[1,0,3],false),(61680,3,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(0,0,2)]),(1,[(0,1,0),(3,2,0)]),(1,[(0,1,0)]),(2,[]),(0,[(0,0,1)]),(1,[(3,2,0)]),(0,[(0,0,2)]),(3,[]),(4,[]),(1,[]),(0,[]),(5,[]),(0,[(2,0,1)]),(1,[(0,2,0)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,5,6,7,10,11,13],[0,2,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,32,64,128,1024,2048,8192]
def s19_QM : List Nat := [1,4,16,256,512,4096,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 14 14 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[3,7,8,2,4,11,9,10,14,5,15,16,18,6,17,21],[0,1,12,19,20,13,22,23]]
def s19_d_3 : List (List Nat) := [[w34,w0,w6,w59]]
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [27483]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w61,w0,w8,w3,w29],[w0,w6,w59,w3,w29],[w34,w0,w6,w8,w29],[w0,w8,w3,w67,w29],[w22,w0,w8,w37,w29],[w59,w8,w68,w3,w29],[w64,w59,w8,w3,w29],[w34,w0,w59,w8,w3],[w46,w0,w8,w3,w29],[w0,w69,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 1) (nx := s19_x_3) (decHints s19_P 11 [142022564988931]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 10 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w0,w6,w8,w3,w29],[w22,w0,w8,w3,w29],[w0,w59,w8,w3,w29],[w0,w8,w37,w3,w29],[w34,w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 10) (nx := s19_x_4) (decHints s19_P 111 [148075921942012468,2608499742863397248,12745509631636295905,3102478333347837009,76000030725841120,12834046325581689931,8382152544463364097,5427041579645579541,57376]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 5 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 5) (nx := s19_x_5) (decHints s19_P 24 [1880358429343047959,1855487803403]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T := 2948213892241303786
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (43690,4,[3,1,2],true) := mkSlice (w := 1) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s20_B s5_B s5_L (by decide +kernel)
def s20_Z : List SliceD := [(43690,4,[3,1,2],true),(52428,3,[0,2,3],false),(61680,3,[0,1,3],false),(65280,4,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,5,6,7,11,13],[0,2,4,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,32,64,128,2048,8192]
def s20_QM : List Nat := [1,4,16,256,512,1024,4096,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,3,2,4]]
def s20_d_3 : List (List Nat) := [[w19,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w0,w6,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 1) (nx := s20_x_3) (decHints s20_P 3 [320]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 1 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 1) (nx := s20_x_4) (decHints s20_P 14 [226060832473172448]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T := 4390513680654941422
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s21_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (43690,4,[3,1,2],true) := mkSlice (w := 1) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (61455,4,[0,1,2],false) := mkEqSlice (src := 2) (dst := 3) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (13107,3,[2,0,3],false) := mkSlice (w := 0) s21_B s11_B s11_L (by decide +kernel)
def s21_Z : List SliceD := [(21845,4,[1,2,3],false),(43690,4,[3,1,2],true),(61455,4,[0,1,2],false),(61680,4,[0,1,3],false),(13107,3,[2,0,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(3,1,0),(0,2,0)]),(1,[]),(2,[]),(3,[]),(1,[(3,1,0)]),(1,[(0,2,0)]),(0,[]),(4,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,5,6,7,10,11,12,13],[0,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,32,64,128,1024,2048,4096,8192]
def s21_QM : List Nat := [1,16,256,512,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 9 9 63 10 6 64 18300341342965825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,2,4,3,9,10,6,7,8,1,5,11]]
def s21_d_3 : List (List Nat) := [[w0,w8,w37,w70],[w50,w0,w8,w37]]
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 3 [2304]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 2 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w0,w8,w3,w29,w70],[w50,w0,w8,w3,w29],[w0,w8,w37,w29]]
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (decHints s21_P 21 [432451553821078529,3363854]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 3 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 3) (nx := s21_x_4) (decHints s21_P 27 [1657623799024517392,3995673129419234]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T := 1072132594493094634
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1431655765,7,[1,2,3,4],false) := mkSlice (w := 0) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (16711935,4,[2,0,1,4],false) := mkSlice (w := 0) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (2290649224,4,[4,2,3],true) := mkSlice (w := 3) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (572662306,4,[4,2,3],true) := mkSlice (w := 1) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (1426085120,4,[1,2,4],false) := mkSlice (w := 8) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (202116108,3,[3,0,4],false) := mkSlice (w := 2) s22_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (3425946675,7,[0,1,2,4],false) := mkEqSlice (src := 1) (dst := 3) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (4278190335,5,[0,1,2,3],false) := mkEqSlice (src := 3) (dst := 4) s22_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (858980352,4,[0,2,3],false) := mkSlice (w := 16) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (3422604288,4,[0,2,4],false) := mkSlice (w := 10) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_12 : SliceProp true s22_R s22_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_13 : SliceProp true s22_R s22_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s22_B s21_B s21_L (by decide +kernel)
def s22_Z : List SliceD := [(1431655765,7,[1,2,3,4],false),(16711935,4,[2,0,1,4],false),(2290649224,4,[4,2,3],true),(572662306,4,[4,2,3],true),(1426085120,4,[1,2,4],false),(808464432,3,[0,3,4],false),(202116108,3,[3,0,4],false),(3425946675,7,[0,1,2,4],false),(4278190335,5,[0,1,2,3],false),(855651072,3,[0,2,4],false),(858980352,4,[0,2,3],false),(3422604288,4,[0,2,4],false),(858993459,6,[0,2,3,4],false),(3435973836,6,[0,2,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_13
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2),(1,0,4)]),(0,[(0,1,2),(2,0,4)]),(1,[]),(0,[(0,1,2),(3,2,3)]),(2,[(3,2,0)]),(3,[(3,2,0)]),(4,[]),(2,[(0,2,0)]),(5,[]),(6,[]),(7,[(1,2,3),(0,1,3)]),(8,[]),(7,[(3,2,3),(0,1,3)]),(0,[(0,1,2),(0,2,3),(1,1,5)]),(9,[]),(10,[]),(2,[]),(3,[]),(11,[]),(0,[(0,1,2),(0,4,3)]),(0,[(0,1,2),(3,4,3)]),(0,[(0,1,2),(1,4,3)]),(0,[(1,1,3)]),(7,[(1,2,3)]),(12,[(0,1,2)]),(0,[(3,1,3)]),(7,[(3,2,3)]),(0,[(0,1,2),(0,2,3)]),(7,[(0,1,3)]),(0,[(3,1,2),(3,4,3)]),(0,[(3,1,2),(0,4,3)]),(0,[(0,1,3),(3,4,2)]),(0,[(3,1,3),(0,2,3)]),(0,[(1,1,3),(0,2,3)]),(0,[(1,1,3),(0,2,4)]),(0,[(2,1,3),(3,4,2)]),(0,[(3,1,3),(3,4,2)]),(13,[(3,1,3),(0,2,3)]),(0,[(3,1,3),(2,2,3)]),(0,[(0,2,3),(1,1,4)]),(0,[(0,2,3),(2,1,4)]),(0,[(2,2,3),(1,4,1)]),(0,[(2,2,3),(3,4,1)]),(0,[(0,1,2)]),(13,[]),(12,[]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(13,[(3,1,3)]),(0,[(0,2,3)]),(13,[(0,2,3)]),(0,[(2,2,3)]),(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,5,6,7,9,11,12,13,14,15,21,22,23,25,26,27],[0,2,4,8,10,16,17,18,19,20,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,32,64,128,512,2048,4096,8192,16384,32768,2097152,4194304,8388608,33554432,67108864,134217728]
def s22_QM : List Nat := [1,4,16,256,1024,65536,131072,262144,524288,1048576,16777216,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 54 54 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[6,2,15,8,9,0,4,5,16,3,25,14,22,18,11,1],[44,45,47,32,50,29,43,7,20,34,46,53,55,56,58,31],[54,59,78,79,87,88,63,64,65,66,82,83,35,57,60,61],[62,68,69,24,71,73,74,76,77,81,86,89,91,92,97,102],[48,12,70,72,26,75,80,33,94,95,96,98,99,100,101,38],[52,10,17,27,28,84,93,36,41,67,90,103,104,13,19,21],[23,30,37,39,40,42,85,49,51,105,106,107,108,109,110,111],[112,113,114]]
def s22_d_4 : List (List Nat) := [[w8,w3,w71,w72,w73],[w74,w8,w3,w71,w72],[w75,w0,w8,w3,w72]]
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 3 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w76,w37,w3,w71,w29,w39],[w8,w3,w71,w29,w39,w77],[w78,w8,w3,w71,w29,w39],[w79,w8,w37,w3,w71,w39],[w8,w3,w71,w29,w39,w73],[w74,w8,w3,w71,w29,w39],[w8,w3,w71,w72,w39],[w79,w8,w3,w71,w39],[w0,w3,w45,w29,w39,w77],[w78,w0,w3,w45,w29,w39],[w46,w78,w0,w3,w29,w39],[w79,w46,w0,w37,w3,w39],[w0,w8,w37,w3,w80,w39],[w78,w0,w8,w3,w29,w39],[w81,w0,w8,w3,w39],[w0,w8,w37,w3,w82,w39],[w75,w0,w8,w3,w29,w39],[w0,w8,w37,w3,w72,w73],[w0,w8,w3,w29,w83,w39],[w74,w0,w8,w37,w3,w72],[w0,w8,w37,w84,w39],[w0,w8,w37,w3,w85,w39],[w86,w0,w8,w3,w29,w39],[w0,w8,w3,w29,w87,w39],[w0,w8,w3,w29,w88,w73],[w74,w0,w8,w3,w29,w88],[w33,w0,w8,w3,w80,w39],[w33,w0,w8,w3,w72,w73],[w33,w0,w8,w3,w89,w39],[w33,w74,w0,w8,w3,w72],[w0,w8,w3,w72,w90,w39],[w0,w8,w3,w80,w29,w39],[w91,w74,w0,w8,w3,w29],[w91,w0,w8,w3,w29,w73],[w79,w91,w0,w8,w3,w39],[w92,w0,w8,w3,w29],[w74,w0,w8,w3,w72,w29],[w0,w8,w93,w29,w84,w39],[w0,w8,w93,w94,w29,w39],[w95,w0,w8,w3,w72,w29],[w74,w0,w8,w3,w96,w29],[w74,w0,w8,w3,w72,w97],[w74,w0,w8,w98,w3,w72],[w79,w0,w8,w98,w3,w39],[w99,w74,w0,w8,w29,w39],[w74,w0,w8,w72,w29,w84],[w99,w74,w0,w8,w72,w29],[w74,w100,w0,w8,w3,w29],[w74,w0,w8,w101,w29,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 3) (nx := s22_x_4) (decHints s22_P 81 [98067048828048565,10505713878448196380,2162914612508452369,3198107427203871043,1378934980687365041,4251463197257708318,7354096940070650802]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 49 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w8,w37,w3,w71,w29,w39],[w8,w3,w71,w29,w39],[w0,w37,w3,w45,w29,w39],[w46,w0,w37,w3,w29,w39],[w34,w0,w8,w37,w3,w39],[w0,w8,w102,w3,w29,w39],[w0,w8,w37,w3,w29,w39,w77],[w78,w0,w8,w37,w3,w29,w39],[w78,w0,w8,w3,w29,w39],[w0,w8,w37,w3,w38,w39],[w0,w8,w37,w3,w29,w39,w73],[w74,w0,w8,w37,w3,w29,w39],[w0,w8,w37,w3,w72,w39],[w79,w0,w8,w37,w3,w39],[w0,w8,w93,w3,w29,w38,w39],[w103,w0,w8,w3,w29,w38,w39],[w0,w8,w3,w29,w82,w39],[w0,w8,w3,w29,w104],[w0,w8,w3,w29,w88,w39],[w0,w8,w3,w29,w88],[w33,w34,w0,w8,w3,w39],[w33,w0,w8,w3,w29,w39,w73],[w33,w74,w0,w8,w3,w29,w39],[w33,w0,w8,w3,w72,w39],[w105,w0,w8,w3,w29,w39],[w34,w0,w8,w3,w29,w39,w106],[w34,w0,w8,w3,w80,w29,w39],[w0,w8,w3,w80,w29,w39],[w34,w0,w8,w93,w3,w29,w39],[w103,w34,w0,w8,w3,w29,w39],[w0,w8,w93,w3,w29,w107,w39],[w91,w0,w8,w93,w3,w29,w39],[w91,w0,w8,w3,w29,w39],[w74,w0,w8,w93,w3,w29,w39],[w74,w0,w8,w93,w3,w29],[w0,w8,w93,w3,w29,w73],[w0,w8,w93,w3,w72,w29,w39],[w79,w0,w8,w93,w3,w29,w39],[w0,w8,w3,w72,w29,w73],[w0,w8,w3,w89,w29,w39],[w0,w8,w3,w89,w39],[w108,w0,w8,w3,w39],[w0,w8,w3,w96,w29,w39],[w103,w74,w0,w8,w3,w29],[w74,w0,w8,w3,w29,w97,w39],[w74,w0,w8,w98,w3,w29,w39],[w0,w8,w98,w3,w29,w39],[w74,w0,w8,w3,w72,w29,w39],[w74,w0,w8,w3,w72,w29],[w109,w74,w0,w8,w3,w29],[w79,w74,w0,w8,w3,w29,w39],[w0,w8,w3,w72,w29,w84,w39],[w0,w8,w3,w29,w84,w39],[w99,w0,w8,w3,w72,w29,w39],[w99,w0,w8,w3,w29,w39],[w0,w8,w110,w3,w29,w39],[w111,w0,w8,w3,w29,w39],[w0,w8,w3,w112,w29,w39],[w0,w8,w113,w3,w29,w39],[w0,w8,w3,w94,w29,w39],[w0,w8,w101,w3,w29,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 49) (nx := s22_x_5) (decHints s22_P 1043 [5770734101130084705,3251058160517046542,7428513211421189991,7801294552556790887,5548720413831861601,16234144822005694805,5425477584294778320,1289356737454060884,5898622682325454356,3671562762492579861,1303652871112589669,6720199419409523009,14822130405210960146,3492092181832670411,1244361130941939971,15006521784982701056,3832311752558915862,9290954427188962445,9366031761730595841,17423019657452632095,3535904128196731281,4183572589778639825,12877648741259972880,15982503474768145858,15453662343888634946,431783718937703431,16151046541939704292,16169441354139714113,4846739662543681137,2179882819966780540,5171291274845663712,1094902549878857868,3750232916320525835,58609202925468909,4468169660194426032,8169900693261249843,12759563485104365873,12350389341117344810,1147296421161428907,309866372178907963,103971268637573377,14129134305800151361,4842850929930411993,14137940750972961843,12754475696512889673,13853651968008130808,2242805876231684346,2237770865013178918,12760216370421957163,1167860711219601086,3724795274034543665,13741022546304904882,2531888448473784862,16157527961524894769,2437330453115318511,4616543068380534117,4695303938336826385,230866453446000883,2610134162208514289,1590147097108283151,15785132156139938168,140473674304123155,1013099774349541410,17609346325303521520,3598624650636162065,4751299943483982882,4680102970621116914,4692484810205098123,7077236824844730881,3535059710448468839,144449727423906353,16246286326547214561,1814739561905917952,8072234283707600449,221310801292838518,1155004483857556512,2522071995337815296,7450473110957793024,4827930269102236007,1015129009340962386,4910068409011814656,3460583614307107762,4229194532759073248,5766426623520923668,18282683025264896]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 61 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w0,w8,w37,w3,w29,w39],[w0,w8,w3,w29,w38,w39],[w33,w0,w8,w3,w29,w39],[w34,w0,w8,w3,w29,w39],[w0,w8,w93,w3,w29,w39],[w0,w8,w3,w29,w39,w73],[w103,w0,w8,w3,w29,w39],[w74,w0,w8,w3,w29,w39],[w0,w8,w3,w72,w29,w39],[w0,w8,w3,w29,w39,w114],[w109,w0,w8,w3,w29,w39],[w79,w0,w8,w3,w29,w39]]
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 61) (nx := s22_x_6) (decHints s22_P 764 [6668623078799817541,6078651688187286812,12882619420873806160,1153236274550854213,13977831911654478989,1012114048233317334,17298585781330002881,2176329682916270305,12923932549443494624,3949933117107612466,1009384689969791869,12682714928386485765,781391157036994059,4662363737743950078,15928339769856873184,9448922010592023008,14393991750708372353,3529462075779653928,12752787869872959739,13919274817967693375,1158284096632065539,5514575588276810784,13026578687774640197,5206802949640533191,2612723586172864578,14977616680146922562,4756068371837266633,12840060655373044162,5972386750203110177,2531906048265179939,14725401005604123171,11755254983222862067,4399782773882228514,9391146713959375408,8873256903470502436,1099409308535489060,5832676214798819909,2604243748168994589,3526848751278572580,4049358011580625634,17307335531627164216,3524690933759221521,3399718687733949354,14109001111897182012,4680118673206295241,12828981482843287330,9318099039942646537,3003903153080933121,108405810762265131,3417125882076138799,17012278408794600190,3598975280035781888,4602715252845581327,16150104024070283344,2162341357250355377,2306756900982555106,16290929529806923232,1458922285160338865,5904815088427417378,72080817012015648,80538127539765280,10642533826841207312,16150155107874971141,11075161222224569328,10378827437152667904,3111427350495015056,1221004234995053067,254443335458]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_x_7 := toC16 s22_d_7
theorem s22_n_7 : 12 = s22_d_7.length := rfl
def s22_d_8 : List (List Nat) := [[w0,w8,w3,w29,w39]]
set_option maxHeartbeats 0 in
theorem s22_l_8 : LevelN true s22_T 8 s22_d_8 := levelStep_fast (nl := 12) (nx := s22_x_7) (decHints s22_P 42 [872304606981151515,872304263133072411,6587459396612852763,2043608847572753259,13573089778168769836,56524]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 9 := lowSearch s22_B s22_l_8 (by decide +kernel)

def s23_T := 39066240849463946
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,6,14),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (65280,3,[1,0,2],false) := mkSlice (w := 8) s23_B s11_B s11_L (by decide +kernel)
def s23_Z : List SliceD := [(3233857728,3,[0,3,4],false),(65280,3,[1,0,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,7,9,11,14,15,17,19,23],[0,2,4,5,6,8,10,12,13,16,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,128,512,2048,16384,32768,131072,524288,8388608]
def s23_QM : List Nat := [1,4,16,32,64,256,1024,4096,8192,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 2 2 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1]]
def s23_d_5 : List (List Nat) := [[w0,w8,w3,w29,w39]]
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 4 [4352]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T := 464440798376756850
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (255,3,[2,0,1],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (52428,4,[2,3,0],false) := mkSlice (w := 2) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (42405,5,[1,3,0],false) := mkEqSlice (src := 0) (dst := 2) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(255,3,[2,0,1],false),(65280,4,[0,1,2],false),(52428,4,[2,3,0],false),(42405,5,[1,3,0],false),(13107,3,[0,2,3],false),(21845,4,[1,2,3],false),(3855,4,[3,0,1],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(3,[(3,2,0)]),(5,[]),(1,[(1,0,2)]),(2,[(1,2,0)]),(6,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,4,5,6,9,10],[0,2,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,16,32,64,512,1024]
def s24_QM : List Nat := [1,4,8,128,256,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 10 10 1023 6 10 1024 1127000493261825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,2,1,3,4,6,9,11,12,10,8,13,14,15,5,7],[16,17]]
def s24_d_4 : List (List Nat) := [[w0,w8,w3,w12,w29],[w5,w8,w3,w25,w29],[w34,w0,w8,w25,w29],[w0,w8,w3,w115,w29],[w0,w116,w8,w3,w29],[w0,w8,w68,w3,w29],[w0,w8,w3,w117,w29],[w0,w118,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 14 [5629654960574752]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 8 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w5,w0,w8,w3,w29],[w0,w8,w3,w25,w29],[w119,w0,w8,w3,w29],[w22,w0,w8,w3,w29],[w0,w59,w8,w3,w29],[w34,w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 8) (nx := s24_x_4) (decHints s24_P 108 [1014438153409467409,4704754503326847927,288514050722652977,1959628925866881035,2167379320032334900,433946590932445956,288515178388119584,537296898]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 6 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 6) (nx := s24_x_5) (decHints s24_P 24 [798969080193585429,2964166156721]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T := 459374171485374048
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (43690,4,[2,3,1],false) := mkSlice (w := 1) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (52428,4,[2,3,0],false) := mkSlice (w := 2) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s25_B s2_B s2_L (by decide +kernel)
def s25_Z : List SliceD := [(21845,4,[1,2,3],false),(43690,4,[2,3,1],false),(13107,4,[0,2,3],false),(52428,4,[2,3,0],false),(3855,4,[3,0,1],false),(61680,4,[0,1,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[5,6,9,10],[0,1,2,3,4,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [32,64,512,1024]
def s25_QM : List Nat := [1,2,4,8,16,128,256,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 6 6 4095 4 12 4096 68736258049 281474976710655 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2,3,4,5]]
def s25_d_6 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 24 [3616971111906938896,1414804018]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T := 465566715463730806
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (255,4,[2,0,1],false) := mkSlice (w := 0) s26_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (42405,4,[1,3,0],false) := mkEqSlice (src := 0) (dst := 2) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (50115,4,[0,3,1],false) := mkEqSlice (src := 1) (dst := 2) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(21845,3,[1,2,3],false),(255,4,[2,0,1],false),(65280,4,[0,1,2],false),(13107,3,[0,2,3],false),(42405,4,[1,3,0],false),(50115,4,[0,3,1],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,1,0)]),(2,[]),(1,[(1,2,0)]),(3,[]),(4,[]),(5,[]),(1,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,16,32,64,512,1024]
def s26_QM : List Nat := [1,8,128,256,2048,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 8 8 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[1,2,0,4,3,8,9,5,10,6,7]]
def s26_d_4 : List (List Nat) := [[w0,w8,w4,w3,w29],[w0,w8,w3,w25,w29],[w0,w8,w3,w26,w29]]
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 7 [17043458]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 3 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 3) (nx := s26_x_4) (decHints s26_P 25 [10629341823776207442,3785359632]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T := 626009900357519536
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (43605,5,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (52275,4,[0,2,1],false) := mkEqSlice (src := 1) (dst := 3) s27_B s3_B s3_L (by decide +kernel)
def s27_Z : List SliceD := [(43690,4,[1,2,3],false),(43605,5,[0,1,2],false),(52428,4,[0,2,3],false),(52275,4,[0,2,1],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,2)]),(2,[]),(3,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[4,5,7,11],[0,1,2,3,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,32,128,2048]
def s27_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 4 4 4095 4 12 4096 68736258049 281474976710655 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,2,5,1,4,3,6,7]]
def s27_d_3 : List (List Nat) := [[w46,w0,w3,w29],[w33,w34,w0,w8]]
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 2 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w0,w8,w37,w3,w29],[w0,w8,w3,w29,w38],[w33,w0,w8,w3,w29],[w34,w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 2) (nx := s27_x_3) (decHints s27_P 10 [146381422896]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 4 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 4) (nx := s27_x_4) (decHints s27_P 10 [129898569654288]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T := 481892513224853168
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (43690,4,[2,1,3],false) := mkSlice (w := 1) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (21845,5,[1,3,2],false) := mkSlice (w := 0) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (52428,5,[0,2,3],false) := mkSlice (w := 2) s28_B s1_B s1_L (by decide +kernel)
def s28_Z : List SliceD := [(43690,4,[2,1,3],false),(13107,4,[0,2,3],false),(65280,4,[0,1,2],false),(3855,4,[3,0,1],false),(21845,5,[1,3,2],false),(52428,5,[0,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(2,0,2)]),(2,[(1,1,2)]),(3,[]),(4,[(0,2,1),(1,0,3)]),(4,[(1,2,1),(3,0,3)]),(4,[(2,2,1),(3,2,1)]),(0,[(0,1,2),(1,3,0)]),(0,[(0,1,2)]),(0,[(2,1,0)]),(0,[(2,1,0),(3,3,2)]),(4,[(0,2,1)]),(5,[]),(4,[(1,2,1)]),(4,[(2,2,1)]),(4,[(3,2,1)]),(5,[(1,0,1)]),(5,[(3,0,1),(3,3,2)]),(5,[(1,0,2),(3,1,3)]),(5,[(3,0,2)]),(4,[(0,0,2),(3,3,1)]),(5,[(0,1,2)]),(4,[(2,0,2)]),(5,[(1,1,2)]),(4,[(0,0,1)]),(4,[(2,0,1),(1,3,2)]),(5,[(0,1,2),(1,0,3)]),(2,[(1,0,2)]),(4,[(0,2,1),(2,0,3)]),(2,[(2,1,2)]),(3,[(3,1,0)]),(5,[(1,1,2),(3,0,3)]),(4,[(1,2,1),(0,0,3)]),(3,[(0,2,0)]),(5,[(2,1,2),(3,1,2)]),(5,[(3,1,2)]),(4,[]),(5,[(3,0,1)]),(5,[(1,0,2)]),(4,[(0,0,2)]),(4,[(2,0,1)]),(5,[(2,1,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,5,7,9,10],[0,1,2,3,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,32,128,512,1024]
def s28_QM : List Nat := [1,2,4,8,64,256,2048,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 44 44 2047 5 11 2048 17600780175361 36028797018963967 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,2,5,14,13,6,38,17,44,47,54,15,37,45,46],[48,49,50,23,8,10,11,51,52,53,63,73,25,56,58,60],[18,65,70,71,21,78,79,24,81,82,26,3,4,16,55,57],[59,61,62,64,66,67,68,72,74,76,77,80,83,85,36,19],[69,20,75,22,27,28,30,32,34,84,86,87,88,39,40,41],[42,7,9,12,29,31,33,35,43]]
def s28_d_2 : List (List Nat) := [[w120,w121,w34]]
set_option maxHeartbeats 0 in
theorem s28_l_2 : LevelN true s28_T 2 s28_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 1) rfl rfl (by decide +kernel)
def s28_x_2 := toC16 s28_d_2
theorem s28_n_2 : 1 = s28_d_2.length := rfl
def s28_d_3 : List (List Nat) := [[w34,w122,w0,w8],[w0,w123,w3,w124],[w46,w0,w115,w29],[w32,w8,w3,w67],[w8,w71,w117,w29],[w121,w34,w81,w8],[w125,w34,w81,w8],[w126,w34,w81,w0],[w120,w34,w81,w0],[w127,w34,w0,w8],[w128,w34,w0,w8]]
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 1) (nx := s28_x_2) (decHints s28_P 2 [153]) s28_cfg s28_l_2 s28_n_2 rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 11 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[w0,w8,w37,w12,w29],[w34,w0,w8,w12,w29],[w0,w8,w3,w129,w29],[w130,w0,w8,w3,w29],[w0,w8,w3,w131,w29],[w0,w132,w8,w3,w38],[w34,w0,w132,w8,w3],[w0,w8,w3,w133,w29],[w0,w134,w8,w3,w29],[w122,w0,w8,w3,w29],[w33,w34,w5,w0,w8],[w135,w0,w8,w3,w29],[w0,w8,w25,w117,w29],[w136,w0,w8,w3,w29],[w0,w59,w8,w3,w124],[w0,w8,w3,w137,w29],[w40,w0,w8,w3,w124],[w0,w123,w3,w25,w29],[w0,w8,w3,w124,w38],[w34,w0,w8,w3,w124],[w0,w8,w138,w3,w29],[w18,w0,w8,w117,w29],[w139,w0,w8,w3,w29],[w140,w0,w8,w3,w29],[w0,w8,w3,w67,w36],[w0,w8,w3,w141,w29],[w0,w6,w8,w115,w29],[w22,w0,w8,w115,w29],[w0,w8,w37,w115,w29],[w34,w0,w8,w115,w29],[w0,w8,w142,w3,w29],[w143,w0,w8,w3,w29],[w119,w0,w8,w3,w67],[w46,w119,w0,w3,w29],[w0,w8,w3,w67,w38],[w34,w0,w8,w3,w67],[w22,w32,w8,w3,w29],[w0,w8,w37,w117,w29],[w34,w0,w8,w117,w29],[w59,w8,w3,w71,w29],[w34,w81,w0,w8],[w33,w34,w0,w118,w8],[w33,w144,w34,w0,w8],[w33,w145,w34,w0,w8],[w33,w34,w0,w69,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 11) (nx := s28_x_3) (decHints s28_P 70 [15433853661701021712,17368609808770343376,265751617016082801,17418518202953695506,2311958638943751041,13744349135034786651,0]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 45 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w0,w8,w3,w12,w29],[w0,w132,w8,w3,w29],[w5,w0,w8,w37,w3,w29],[w5,w0,w8,w3,w29,w38],[w33,w5,w0,w8,w3,w29],[w34,w5,w0,w8,w3,w29],[w22,w0,w8,w3,w25,w29],[w0,w59,w8,w3,w25,w29],[w40,w0,w8,w3,w25,w29],[w0,w8,w3,w25,w29,w38],[w34,w0,w8,w3,w25,w29],[w0,w8,w3,w124,w29],[w0,w146,w8,w3,w29],[w18,w0,w59,w8,w3,w29],[w40,w18,w0,w8,w3,w29],[w0,w6,w8,w3,w29,w36],[w22,w0,w8,w3,w29,w36],[w147,w0,w8,w3,w29],[w0,w8,w3,w115,w29],[w119,w0,w6,w8,w3,w29],[w22,w119,w0,w8,w3,w29],[w119,w0,w59,w8,w3,w29],[w119,w0,w8,w37,w3,w29],[w34,w119,w0,w8,w3,w29],[w61,w0,w8,w3,w29],[w0,w8,w3,w67,w29],[w22,w0,w8,w3,w29,w38],[w22,w34,w0,w8,w3,w29],[w0,w8,w3,w117,w29],[w0,w59,w8,w37,w3,w29],[w34,w0,w59,w8,w3,w29],[w0,w8,w3,w148,w29],[w8,w3,w71,w29],[w46,w0,w3,w29],[w34,w0,w8,w3,w29],[w32,w8,w3,w29],[w0,w123,w3,w29],[w33,w34,w0,w8],[w34,w0,w118,w8,w3,w29],[w144,w34,w0,w8,w3,w29],[w145,w34,w0,w8,w3,w29],[w34,w0,w69,w8,w3,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 45) (nx := s28_x_4) (decHints s28_P 488 [11683660940460299232,12758701754550195168,2397328119834544054,16934678442080739435,5810716690657595394,94588269613003792,5397138855017296,5502554389815771469,5765176141636096082,377744938578944006,7084808985483740430,225797099816549245,12758852789238448368,1513566816508589770,13046646765007252736,8479439110397979,2162202926701934095,293887121898594331,8939888278745697488,1507902132556070995,771524289933063052,446135210912568069,2463998273684442192,1779820257150562579,1779230480264922630,1278085794842643246,2396197562359093954,7404693064180810305,1284022740383043680,2288126862442683406,17011243893510750996,2729469474435043107,2279086458679714622,11390131352887140601,16428481604037439971,16299145119864848481,13902629306805231105,2292603639633417698,6786378448091815468,3526353262853885851,9275641787153773327,5696913869379866464,2245910837748022508,1]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 42 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w5,w0,w8,w3,w29],[w0,w8,w3,w25,w29],[w18,w0,w8,w3,w29],[w0,w8,w3,w29,w36],[w119,w0,w8,w3,w29],[w0,w6,w8,w3,w29],[w22,w0,w8,w3,w29],[w0,w59,w8,w3,w29],[w40,w0,w8,w3,w29],[w0,w8,w37,w3,w29],[w0,w8,w3,w29,w38],[w33,w0,w8,w3,w29],[w34,w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 42) (nx := s28_x_5) (decHints s28_P 479 [2368947145058292448,32053243186229472,6603601269788581383,6642942354709835883,14822978822797853563,1009879488176260357,2368946185085148674,16365525807491367136,16149400423531410641,5490439715383468149,135744468885054239,1216047628797423107,16172514235937968352,7826285957831188594,5836913250798509090,4752938211875086593,2004349365513282043,1157440574224523569,1517447070155550229,14180924609690394945,8948900129197136092,16231272214669695171,1639925736931114944,1454121793754352958,1156894942610710817,2383264120011887888,2171796185936949729,3798095048859325457,5900563730649657358,4599040824084503842,3081360319606557758,16949889955091648035,2309819011387237147,68137707171333052,3081555275539419362,2381880977700954190,16382738449235501618,6403031726135909921,4805869622401233132,3134754990474720299,3115033162460903096,2525995141646111628,220]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 13 = s28_d_6.length := rfl
def s28_d_7 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 13) (nx := s28_x_6) (decHints s28_P 24 [13094118384108803143,15041658659441769286,707]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T := 2170205185142300190
def s29_R : List Nat := [0,1,2]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,16]
def s29_QM : List Nat := [1,32,64,128]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 15 4 4 16 4369 65535 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,3,4]]
def s29_d_1 : List (List Nat) := [[w4,w3]]
set_option maxHeartbeats 0 in
theorem s29_l_1 : LevelN true s29_T 1 s29_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 0) rfl rfl (by decide +kernel)
def s29_x_1 := toC16 s29_d_1
theorem s29_n_1 : 1 = s29_d_1.length := rfl
def s29_d_2 : List (List Nat) := [[w0,w4,w3],[w8,w4,w3],[w4,w3],[w23,w8,w3],[w5,w0,w3]]
set_option maxHeartbeats 0 in
theorem s29_l_2 : LevelN true s29_T 2 s29_d_2 := levelStep_fast (nl := 1) (nx := s29_x_1) (decHints s29_P 2 [0]) s29_cfg s29_l_1 s29_n_1 rfl (by decide +kernel)
def s29_x_2 := toC16 s29_d_2
theorem s29_n_2 : 5 = s29_d_2.length := rfl
def s29_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 5) (nx := s29_x_2) (decHints s29_P 5 [274960]) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T := 7523377975159973992
def s30_R : List Nat := [0,1,2]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,5,6],[0,1,2,4,7])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,32,64]
def s30_QM : List Nat := [1,2,4,16,128]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 31 3 5 32 1057 32767 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,2,3,6,4,5,7,8,9,10,11]]
def s30_d_1 : List (List Nat) := [[w9,w27],[w24,w15],[w20,w6]]
set_option maxHeartbeats 0 in
theorem s30_l_1 : LevelN true s30_T 1 s30_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 0) rfl rfl (by decide +kernel)
def s30_x_1 := toC16 s30_d_1
theorem s30_n_1 : 3 = s30_d_1.length := rfl
def s30_d_2 : List (List Nat) := [[w9,w4,w3],[w0,w8,w27],[w149,w0,w8],[w24,w8,w25],[w0,w15,w3],[w16,w0,w3],[w0,w6,w26],[w20,w8,w3],[w21,w8,w3]]
set_option maxHeartbeats 0 in
theorem s30_l_2 : LevelN true s30_T 2 s30_d_2 := levelStep_fast (nl := 3) (nx := s30_x_1) (decHints s30_P 6 [2232576]) s30_cfg s30_l_1 s30_n_1 rfl (by decide +kernel)
def s30_x_2 := toC16 s30_d_2
theorem s30_n_2 : 9 = s30_d_2.length := rfl
def s30_d_3 : List (List Nat) := [[w9,w0,w8,w3],[w0,w8,w4,w3],[w23,w0,w8,w3],[w5,w0,w8,w3],[w24,w0,w8,w3],[w0,w8,w3,w25],[w17,w0,w8,w3],[w18,w0,w8,w3],[w0,w6,w8,w3],[w0,w8,w3,w26],[w22,w0,w8,w3],[w7,w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 9) (nx := s30_x_2) (decHints s30_P 12 [79664751255808]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 12 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 12) (nx := s30_x_3) (decHints s30_P 12 [205163950584336]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T := 502159020790384376
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s31_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (3855,5,[0,1,3],false) := mkSlice (w := 0) s31_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s31_B s29_B s29_L (by decide +kernel)
def s31_Z : List SliceD := [(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(3855,5,[0,1,3],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,4,5,6,7,9,10],[0,1,2,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [8,16,32,64,128,512,1024]
def s31_QM : List Nat := [1,2,4,256,2048,4096,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 5 5 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[2,0,1,3,4]]
def s31_d_6 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 22 [16150226160320586017,503591987]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T := 29958427688726280
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (50529027,4,[0,3,4],false) := mkSlice (w := 0) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (65280,4,[2,0,1],true) := mkSlice (w := 8) s32_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (1347440720,4,[1,3,4],false) := mkSlice (w := 4) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (16711935,7,[4,0,1,2],false) := mkSlice (w := 0) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (3435921408,4,[0,2,3],false) := mkSlice (w := 18) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (2694881440,4,[3,4,1],false) := mkSlice (w := 5) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (1145324612,4,[2,3,4],false) := mkSlice (w := 2) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s32_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (3435973836,7,[0,2,3,4],false) := mkSlice (w := 2) s32_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (4042322160,7,[0,1,3,4],false) := mkSlice (w := 4) s32_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (2863311530,6,[3,4,1,2],false) := mkSlice (w := 1) s32_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (65535,6,[3,0,1,2],false) := mkSlice (w := 0) s32_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_12 : SliceProp true s32_R s32_T (16711680,4,[0,1,2],false) := mkSlice (w := 16) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_13 : SliceProp true s32_R s32_T (4026593280,4,[0,1,4],false) := mkSlice (w := 12) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_14 : SliceProp true s32_R s32_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) s32_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_15 : SliceProp true s32_R s32_T (3233857728,4,[3,4,0],false) := mkSlice (w := 6) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_16 : SliceProp true s32_R s32_T (61680,4,[3,0,1],false) := mkSlice (w := 4) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_17 : SliceProp true s32_R s32_T (13369548,4,[4,0,2],false) := mkSlice (w := 2) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_18 : SliceProp true s32_R s32_T (15728880,4,[4,0,1],false) := mkSlice (w := 4) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_19 : SliceProp true s32_R s32_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s32_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_20 : SliceProp true s32_R s32_T (3435934515,8,[0,2,3,1],false) := mkEqSlice (src := 1) (dst := 4) s32_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_21 : SliceProp true s32_R s32_T (4042264335,7,[0,1,3,2],false) := mkEqSlice (src := 2) (dst := 4) s32_B s31_B s31_L (by decide +kernel)
def s32_Z : List SliceD := [(50529027,4,[0,3,4],false),(65280,4,[2,0,1],true),(1347440720,4,[1,3,4],false),(16711935,7,[4,0,1,2],false),(3435921408,4,[0,2,3],false),(2694881440,4,[3,4,1],false),(1145324612,4,[2,3,4],false),(858993459,6,[0,2,3,4],false),(3435973836,7,[0,2,3,4],false),(4042322160,7,[0,1,3,4],false),(2863311530,6,[3,4,1,2],false),(65535,6,[3,0,1,2],false),(16711680,4,[0,1,2],false),(4026593280,4,[0,1,4],false),(168430090,4,[1,3,4],false),(3233857728,4,[3,4,0],false),(61680,4,[3,0,1],false),(13369548,4,[4,0,2],false),(15728880,4,[4,0,1],false),(1431655765,6,[1,2,3,4],false),(3435934515,8,[0,2,3,1],false),(4042264335,7,[0,1,3,2],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_21
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,1,2),(3,4,0)]),(4,[]),(5,[]),(0,[(2,0,1)]),(3,[(3,1,3),(0,2,3)]),(6,[]),(3,[(0,1,2),(3,4,3)]),(7,[]),(8,[(1,0,2)]),(7,[(1,2,3)]),(9,[(1,2,3)]),(10,[]),(3,[(0,1,2)]),(11,[(0,1,2)]),(7,[(3,2,3)]),(12,[]),(9,[(3,2,3)]),(8,[(3,2,3)]),(3,[(3,1,2),(3,4,3)]),(3,[(0,1,3)]),(0,[(1,0,1)]),(10,[(1,0,1)]),(13,[]),(10,[(3,0,1)]),(10,[(0,2,3)]),(8,[(3,0,1)]),(3,[(3,1,3)]),(14,[]),(15,[]),(11,[(0,2,3)]),(7,[(2,0,2)]),(16,[]),(7,[(0,0,3)]),(11,[]),(17,[]),(7,[(1,0,3)]),(7,[(2,0,3)]),(18,[]),(3,[(3,1,0)]),(19,[(1,2,3)]),(19,[(3,2,3)]),(8,[(0,1,3),(1,4,2)]),(20,[]),(8,[]),(3,[(3,1,2)]),(19,[]),(9,[]),(20,[(1,0,2)]),(20,[(2,0,2)]),(3,[(0,1,0)]),(3,[(0,2,3)]),(3,[(0,2,0)]),(21,[]),(8,[(2,1,2)]),(8,[(0,1,3)]),(3,[(0,3,0)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,8,9,10,11,13,14,17,19,21,22],[0,1,2,4,5,6,7,12,15,16,18,20,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,256,512,1024,2048,8192,16384,131072,524288,2097152,4194304]
def s32_QM : List Nat := [1,2,4,16,32,64,128,4096,32768,65536,262144,1048576,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 60 60 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,2,5,6,3,11,15,14,9,19,31,26,37,12,18],[8,20,49,23,13,50,7,25,47,4,21,22,29,66,67,35],[46,16,63,27,65,32,60,61,62,64,30,68,54,17,38,40],[42,70,71,72,75,76,77,56,10,24,28,33,34,48,69,73],[74,78,79,84,85,86,89,53,90,95,96,97,101,102,103,55],[57,108,58,36,39,41,43,44,45,51,80,81,82,83,52,87],[88,91,92,93,94,98,99,100,104,105,106,107,59,109,110,111],[112,113,114]]
def s32_d_6 : List (List Nat) := [[w42,w0,w8,w3,w29,w39,w114],[w79,w42,w0,w8,w3,w29,w39],[w150,w0,w8,w3,w29,w39],[w0,w1,w8,w3,w29,w39,w114],[w79,w0,w1,w8,w3,w29,w39],[w151,w18,w6,w8,w29,w39],[w18,w0,w6,w8,w29,w39,w114],[w79,w18,w0,w6,w8,w29,w39],[w151,w8,w152,w3,w29,w39]]
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 85 [76597554877308944,1074958777231344160,12745749981345087747,2502632204994354731,649091330340404059,13484433850547580451,47906]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 9 = s32_d_6.length := rfl
def s32_d_7 : List (List Nat) := [[w42,w0,w8,w3,w29,w39],[w0,w8,w3,w29,w153,w39],[w9,w0,w8,w3,w29,w39,w114],[w79,w9,w0,w8,w3,w29,w39],[w0,w1,w8,w3,w29,w39],[w0,w8,w3,w29,w154,w39],[w5,w0,w8,w3,w29,w39,w114],[w79,w5,w0,w8,w3,w29,w39],[w0,w8,w3,w29,w155,w39],[w0,w8,w3,w29,w39,w156],[w24,w8,w3,w29,w36,w39],[w24,w0,w8,w3,w29,w39,w114],[w79,w24,w0,w8,w3,w29,w39],[w0,w8,w3,w29,w157,w39],[w0,w8,w3,w29,w39,w158],[w151,w18,w8,w3,w29,w39],[w18,w0,w6,w8,w29,w39],[w18,w0,w8,w3,w29,w39,w114],[w79,w18,w0,w8,w3,w29,w39],[w159,w8,w3,w29,w36,w39],[w0,w8,w160,w3,w29,w39],[w161,w0,w8,w3,w29,w39],[w0,w8,w162,w3,w29,w39],[w0,w8,w3,w29,w39,w163],[w151,w8,w3,w29,w39,w164],[w151,w0,w6,w8,w3,w29,w39],[w103,w151,w0,w8,w3,w29,w39],[w165,w0,w8,w3,w29,w39],[w0,w8,w3,w29,w166,w39],[w167,w0,w6,w8,w3,w29,w39],[w40,w0,w8,w3,w29,w39,w164],[w0,w8,w152,w3,w29,w39],[w168,w0,w8,w3,w29,w39],[w0,w8,w169,w3,w29,w39],[w0,w8,w3,w29,w170,w39],[w159,w0,w6,w8,w3,w29,w39],[w159,w40,w0,w8,w3,w29,w39],[w159,w33,w0,w8,w3,w29,w39],[w171,w0,w8,w3,w29,w39],[w0,w8,w3,w29,w172,w39],[w0,w8,w3,w29,w173,w39],[w103,w0,w6,w8,w29,w39],[w0,w6,w8,w3,w29,w39,w114],[w79,w0,w6,w8,w3,w29,w39],[w0,w8,w174,w3,w29,w39],[w175,w0,w8,w3,w29,w39],[w0,w8,w3,w29,w176,w39],[w0,w8,w3,w29,w39,w104],[w103,w33,w0,w8,w29,w39],[w0,w8,w3,w29,w107,w39],[w0,w8,w3,w29,w177,w39],[w178,w0,w8,w3,w29,w39,w114],[w179,w0,w8,w3,w29,w39,w114],[w0,w8,w110,w3,w29,w39],[w0,w8,w101,w3,w29,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 9) (nx := s32_x_6) (decHints s32_P 2592 [2368924053435064544,6782462683105992928,2957965399210086368,1526177312806019584,72075202076368926,1157707683102458128,1009088899877769218,6614020504597773281,72359972640593169,4769930596879025051,146704550894738291,138462834012667570,4755850765353136848,16999737302660100132,1492323475833899827,5418950836507470862,2324103967634357067,2604242632060183520,220118989504644132,14393720317163733262,1454117613940772544,72079447336168978,72340172906168592,16216900412048933136,1249689216334017337,4107565516305019669,3477696150680517049,1023637504527441968,4908928754532327425,3513022320845271810,1251654035450545331,878417411025482517,1310004402110604291,40815052204152110,1153203048574681105,1215989560849207552,5342467634862633118,16146286692065747746,14355442909065266,2449993390253678643,16146340431513457152,16452815274440401952,10058987827005375520,2604246749206617673,16437728651520516674,5842730820786829441,12970649587243029297,298408249218099265,1047975456736479497,4944954089698716443,2308534769404649793,3798424240222903042,12768572532739065011,628447521394966758,3319735864373936162,76562293510381074,1153203048319877904,711865613575917569,16291739156829306914,13514110303994627,2306408171612282883,5917220973955777024,11395459597747675666,13383323882361413157,1971272795238938043,13754058262158777179,15285256580910559237,16148973696653237295,9816821533825171906,3680867343515988891,12833886816501287681,588918502980259468,12805351971313813769,1302149422116090294,12691707357051494410,5418757701391571841,7749590161332464524,6564941397950667534,5625190422022361852,90038535300661530,4688825572892214606,16150154626025394753,2585451019476459568,72392811955179745,1289188622976753889,7931786799646380862,2315941062060822035,1009099877564682769,1504219872257773058,2166897801621025310,2167144097594282515,18307152347573261072,1820709761044231956,1216708651438363742,9009476036243968,2603082956012523043,13092213278524837667,16292511971585625632,50143988255144336,12817822951605541377,1235078185853003563,1234617486595330818,1009107643149258258,1009384667129974274,2387209078859435522,10561554747626479634,4473532460479680994,1373613349003665947,2451081975751905390,2368929832500928513,2306450085896135603,2530498996588622363,9365570647636418842,1374182908709503225,72815025259088658,16226998585324012337,217018174234923504,16149983993467575043,4769946227169091649,16154658501339164640,11761728782883545104,63385750676259041,16443619572237541633,18308050693939015186,12835298383524847620,16150154626025410080,3720219736895709216,16222776340098130730,86378948303380818,2378148022915760353,3080657858428157921,9376495395653419038,13106093232590290978,3682275033652338208,1378676750895222305,3463549666040025856,2396217496579452931,3805844523552153905,2389756714445312785,16213556804334981121,16222332077068128545,1009947613377716518,1009384681357032962,1315404111969271297,3334712312352218592,4734375310657667809,3531069510345626036,1301555754965250785,16213435503089812478,1432177753524932786,1157712145506369792,1241603719020220417,16216900476724125952,414014761082015753,16149400154895933488,1009701331882467346,9483344629110256099,1518083487893172780,14094860562911658291,4265756818404913978,2314903205602603056,2612666353297087363,1010127152559661057,2893194288012964859,2273274767659434011,3797858051981358268,12919537815096987987,3869495559379203263,1232647101399040859,274772216668795163,76001602410774894,2368964735318417424,1216008047191661536,11385437479752480224,14358390780276227,2167407976289147675,364792738064896992,1153220576081416209,14368285042737410,3314950675918494491,76564560936501505,1153502051042328833,72075323131617502,6775068733435937182,16215351252191216097,72389654623740194,4504703485346064,76579894221410305,1183156975715475726,1158234473979843118,72075255765537024,16145422398044307472,6778401781344099856,4375213069550436811,14636197279062668049,13597266798853561224,1275382034005171729,593914418371617089,16145598041052782874,3314930873204269088,4468138513390439939,16145598041177563418,6773695387021664288,737]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_x_7 := toC16 s32_d_7
theorem s32_n_7 : 55 = s32_d_7.length := rfl
def s32_d_8 : List (List Nat) := [[w9,w0,w8,w3,w29,w39],[w5,w0,w8,w3,w29,w39],[w24,w0,w8,w3,w29,w39],[w18,w0,w8,w3,w29,w39],[w0,w8,w3,w29,w36,w39],[w151,w0,w8,w3,w29,w39],[w167,w0,w8,w3,w29,w39],[w0,w8,w3,w29,w39,w164],[w159,w0,w8,w3,w29,w39],[w180,w0,w8,w3,w29,w39],[w0,w6,w8,w3,w29,w39],[w40,w0,w8,w3,w29,w39],[w0,w181,w8,w3,w29,w39],[w33,w0,w8,w3,w29,w39],[w0,w8,w93,w3,w29,w39],[w103,w0,w8,w3,w29,w39],[w0,w8,w3,w29,w39,w114],[w79,w0,w8,w3,w29,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 55) (nx := s32_x_7) (decHints s32_P 1282 [13548525350960511842,6943536898871445072,8215164268617110198,652371998775865970,14322011972638935305,9250505800748091085,6942686526200266848,466514400620447177,661471231464476740,2374527318825175305,265818515846598444,5165643362722668603,4623868264487070469,8874013379885822466,651061556163126308,2943304497813914114,8894715070637957256,5832847966771147344,9739077075746337392,48699724250556226,126131583409979563,6989529308595356162,1217503400661629767,4903037974515625559,12949559431213946171,17434649208599558931,16245909970850443649,7013554945162416818,2889102803886347193,8868202373577117999,3013157169310278321,17400545632062428949,5851012734788379280,8875225843126899217,1739147471639263585,5848791833032011560,12747176160252209009,2021995471352965922,13984259313316368785,1114437696819244564,3510402478055847752,7150368474321074740,3405903341622174643,3978220208136861750,7073795088286429045,2893606407708025779,8312091479088900143,8625080443301602087,11755205310345065138,2500062884770607347,12770931011452353059,1520579810882426483,16461908668604422959,4661983071658316146,12766344941413978292,7450645799110787344,9995740313787850875,13479004926884567760,7278861561258303728,13141605305914100783,459608368972072450,9271645552907783606,2241985512096264363,433841430034081283,414718563667871240,1513686319352523542,12745292631984107857,99320397406016781,12930784706065794305,4751381496180442631,9250505789956955921,5863953833094475872,6929741509765905249,8863894419699404897,12698750204400568075,284055554145715715,9799922883347815632,1360104812981850448,64599950537912400,8210255832682531512,9801811569561774848,6922789851663242224,8210082874968638384,2589939956805862064,3102558001795764912,8102177696686543536,12709223035469593355,9465102980708893362,12254025895202796296,48132298059232076,9664455110801163011,4452427955454882480,3680867356617724611,17821860491920360433,1599115508271252257,12768572532688380219,5860617483181974513,1703118588043662001,12784095448161942439,6130853846587021474,1111099987434666876,7740335298576716118,11624095317339739643,365385830682]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_x_8 := toC16 s32_d_8
theorem s32_n_8 : 18 = s32_d_8.length := rfl
def s32_d_9 : List (List Nat) := [[w0,w8,w3,w29,w39]]
set_option maxHeartbeats 0 in
theorem s32_l_9 : LevelN true s32_T 9 s32_d_9 := levelStep_fast (nl := 18) (nx := s32_x_8) (decHints s32_P 40 [8983462846538701756,15208389018746736325,13318689854141939126,13046739071791384013,13012364343770]) s32_cfg s32_l_8 s32_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 10 := lowSearch s32_B s32_l_9 (by decide +kernel)

def s33_T := 470633342355113608
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (3855,5,[0,1,3],false) := mkSlice (w := 0) s33_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (42405,4,[1,0,3],false) := mkEqSlice (src := 0) (dst := 2) s33_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s33_B s2_B s2_L (by decide +kernel)
def s33_Z : List SliceD := [(3855,5,[0,1,3],false),(43690,4,[1,2,3],false),(42405,4,[1,0,3],false),(52428,4,[0,2,3],false),(65280,4,[0,1,2],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,1)]),(2,[]),(3,[]),(4,[]),(1,[(3,1,2)]),(3,[(3,1,2)]),(0,[(3,0,2)]),(4,[(3,2,0)]),(0,[(3,1,2)]),(4,[(3,2,1)]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(0,1,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[3,7,9,10],[0,1,2,4,5,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [8,128,512,1024]
def s33_QM : List Nat := [1,2,4,16,32,64,256,2048,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 15 15 4095 4 12 4096 68736258049 281474976710655 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,5,1,4,17,16,6,15,18,19,20,7,12,23,24,3],[21,22,25,14,13,26,2,8,9,10,11,27,28,29,30]]
def s33_d_2 : List (List Nat) := [[w182,w35,w8],[w182,w0,w59]]
set_option maxHeartbeats 0 in
theorem s33_l_2 : LevelN true s33_T 2 s33_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 1) rfl rfl (by decide +kernel)
def s33_x_2 := toC16 s33_d_2
theorem s33_n_2 : 2 = s33_d_2.length := rfl
def s33_d_3 : List (List Nat) := [[w0,w8,w183,w29],[w184,w0,w8,w29],[w34,w53,w0,w8],[w9,w35,w59,w3],[w34,w9,w35,w8],[w34,w9,w0,w59],[w182,w0,w8,w29],[w34,w58,w0,w8],[w34,w185,w35,w8],[w34,w64,w0,w8],[w34,w0,w69,w59]]
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 2) (nx := s33_x_2) (decHints s33_P 7 [91248416]) s33_cfg s33_l_2 s33_n_2 rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 11 = s33_d_3.length := rfl
def s33_d_4 : List (List Nat) := [[w9,w0,w8,w186,w29],[w0,w8,w186,w29],[w53,w0,w8,w3,w29],[w54,w0,w8,w3,w29],[w9,w35,w8,w3,w29],[w9,w0,w59,w3,w29],[w34,w9,w0,w8,w29],[w58,w0,w8,w3,w29],[w35,w0,w59,w8,w3],[w34,w35,w0,w8],[w64,w0,w8,w3,w29],[w34,w0,w59,w8],[w187,w34,w0,w8,w29],[w34,w185,w0,w8,w29],[w145,w34,w0,w8,w29],[w34,w0,w69,w8,w29]]
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 11) (nx := s33_x_3) (decHints s33_P 58 [2991292868879285168,587361955167451778,12683181733987822432,989860703516706736,8457054761649]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 16 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w9,w0,w8,w3,w29],[w35,w0,w8,w3,w29],[w0,w59,w8,w3,w29],[w34,w0,w8,w29]]
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 16) (nx := s33_x_4) (decHints s33_P 96 [4612166183346507299,1959788982137923601,11170812962218384186,1014068651702231115,1237146464812249499,10020844651609295619,13884794196509903537,3320192379236584963,123307]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 4 = s33_d_5.length := rfl
def s33_d_6 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 4) (nx := s33_x_5) (decHints s33_P 19 [3755441416979882791,8577073]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T := 4379817468328688840
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s34_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s34_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (61455,4,[0,2,1],false) := mkEqSlice (src := 2) (dst := 3) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s34_B s18_B s18_L (by decide +kernel)
def s34_Z : List SliceD := [(43690,4,[1,2,3],false),(21845,5,[1,2,3],false),(61455,4,[0,2,1],false),(52428,4,[0,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(1,[]),(2,[(2,0,1)]),(1,[(0,1,2),(1,1,2),(0,0,4)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(3,[(1,0,1)]),(1,[(2,1,2)]),(2,[(1,0,1)]),(1,[(0,1,2)]),(3,[(1,0,2)]),(1,[(3,1,2)]),(2,[]),(1,[(0,1,2),(1,1,2)]),(1,[(1,1,2),(0,0,3)]),(0,[]),(3,[]),(1,[(0,0,1)]),(1,[(2,0,1)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(1,1,2)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[3,6,7,10,11,12,13],[0,1,2,4,5,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8,64,128,1024,2048,4096,8192]
def s34_QM : List Nat := [1,2,4,16,32,256,512,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 24 24 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,3,6,14,17,18,1,2,4,9,10,25,11,13,27,8],[12,68,26,28,29,30,34,23,24,37,39,44,48,50,52,55],[56,63,71,73,15,7,31,33,40,42,45,47,49,53,57,59],[60,61,62,64,66,70,76,32,35,36,38,41,43,46,51,58],[65,67,72,74,75,77,19,20,21,22,54,69,80,81,82,5],[16,78,79,83,84,85,86]]
def s34_d_2 : List (List Nat) := [[w8,w37,w188],[w15,w59,w37],[w30,w8,w148],[w6,w189,w37],[w147,w8,w190],[w8,w37,w191],[w192,w37,w38]]
set_option maxHeartbeats 0 in
theorem s34_l_2 : LevelN true s34_T 2 s34_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [992]) s34_cfg (LevelN_nil true s34_T 1) rfl rfl (by decide +kernel)
def s34_x_2 := toC16 s34_d_2
theorem s34_n_2 : 7 = s34_d_2.length := rfl
def s34_d_3 : List (List Nat) := [[w8,w3,w129,w12],[w8,w3,w29,w193],[w194,w8,w3,w12],[w194,w8,w3,w29],[w194,w8,w3],[w8,w195,w29,w154],[w196,w8,w3,w29],[w196,w8,w29,w154],[w196,w8,w29],[w8,w3,w133,w29],[w5,w8,w37,w38],[w122,w8,w3,w29],[w135,w8,w3,w29],[w22,w15,w3,w29],[w8,w3,w29,w188],[w197,w8,w3,w29],[w15,w59,w3,w29],[w15,w8,w37,w29],[w34,w15,w8,w29],[w136,w8,w3,w29],[w59,w8,w37,w25],[w30,w59,w8,w3],[w8,w148,w25,w29],[w8,w174,w25,w29],[w40,w8,w37,w25],[w40,w30,w8,w3],[w8,w37,w25,w38],[w198,w8,w37,w29],[w30,w8,w37,w29],[w30,w8,w3,w38],[w199,w8,w3,w29],[w140,w8,w3,w29],[w6,w189,w3,w29],[w6,w8,w37,w36],[w147,w6,w8,w29],[w8,w3,w190,w36],[w8,w3,w67,w36],[w200,w8,w3,w29],[w22,w8,w37,w36],[w22,w147,w8,w29],[w40,w189,w3,w29],[w8,w3,w191,w29],[w189,w8,w37,w3],[w33,w189,w8,w3],[w8,w37,w36,w38],[w201,w8,w37,w3],[w147,w8,w37,w3],[w147,w8,w29,w38],[w202,w8,w3,w29],[w203,w0,w8,w37],[w8,w37,w71,w38],[w8,w37,w38,w204],[w0,w123,w8,w37],[w192,w3,w29,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 7) (nx := s34_x_2) (decHints s34_P 51 [793155834116269920,8072614899692342235,12721262778043611904,17332860593618794937,6794049]) s34_cfg s34_l_2 s34_n_2 rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 54 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[w8,w3,w12,w29],[w8,w3,w29,w154],[w5,w8,w37,w3,w29],[w5,w8,w3,w29,w38],[w33,w5,w8,w3,w29],[w34,w5,w8,w3,w29],[w6,w8,w3,w25,w29],[w22,w8,w3,w25,w29],[w15,w8,w3,w29],[w59,w8,w3,w25,w29],[w40,w8,w3,w25,w29],[w8,w37,w3,w25,w29],[w8,w37,w25,w29],[w8,w3,w25,w29,w38],[w33,w8,w3,w25,w29],[w34,w8,w3,w25,w29],[w34,w8,w25,w29],[w30,w8,w3,w29],[w6,w8,w3,w29,w36],[w22,w8,w3,w29,w36],[w59,w8,w3,w29,w36],[w40,w8,w3,w29,w36],[w189,w8,w3,w29],[w8,w37,w3,w29,w36],[w8,w37,w3,w36],[w8,w3,w29,w36,w38],[w33,w8,w3,w29,w36],[w33,w8,w3,w36],[w34,w8,w3,w29,w36],[w147,w8,w3,w29],[w6,w8,w2,w3,w29],[w22,w0,w6,w3,w29],[w0,w60,w8,w3,w29],[w0,w8,w3,w29,w173],[w61,w0,w8,w3,w29],[w0,w6,w8,w37,w29],[w34,w0,w6,w8,w29],[w205,w22,w8,w3,w29],[w0,w8,w3,w29,w190],[w203,w0,w8,w3,w29],[w0,w8,w3,w67,w29],[w22,w0,w8,w37,w29],[w22,w34,w0,w8,w29],[w59,w8,w68,w3,w29],[w40,w0,w59,w3,w29],[w0,w8,w3,w117,w29],[w47,w0,w8,w3,w29],[w0,w59,w8,w37,w3],[w33,w0,w59,w8,w3],[w206,w40,w8,w3,w29],[w0,w8,w3,w148,w29],[w0,w8,w174,w3,w29],[w40,w0,w8,w37,w3],[w40,w33,w0,w8,w3],[w8,w37,w3,w71,w29],[w46,w0,w8,w3,w29],[w0,w8,w37,w3,w38],[w0,w8,w37,w29,w38],[w0,w8,w37,w38],[w8,w3,w29,w38,w204],[w0,w123,w8,w3,w29],[w0,w207,w8,w3,w29],[w0,w69,w8,w3,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 54) (nx := s34_x_3) (decHints s34_P 301 [10032747885746983202,14824912139731446956,15977364909153373184,15064556902940732768,17005861289004941247,12741263871006478576,13835322637231660047,13851961979799925184,8613715249051217266,17365801129279005050,3259513198482296345,6723101234741690504,17296303182339100781,11352830683615685968,709268359437530639,467366852884963178,7354121551641878785,12684123838245529614,9784869277980757522,3620050784399458328,630523744631042418,3530842390800369105,18070923724500762882,7069679450199294240,13261344707935531026,17337874484111608262,18018770772180975760,13641949733640980368,257]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 63 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w5,w8,w3,w29],[w8,w3,w25,w29],[w8,w3,w29,w36],[w0,w6,w8,w3,w29],[w22,w0,w8,w3,w29],[w0,w59,w8,w3,w29],[w40,w0,w8,w3,w29],[w0,w8,w37,w3,w29],[w0,w8,w3,w29,w38],[w33,w0,w8,w3,w29],[w34,w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 63) (nx := s34_x_4) (decHints s34_P 318 [4614852904203059425,13309183300323136084,12970592621918730937,17139871239053294788,4296912328719851,13818645394781854700,2097566212014870341,16225695677244706604,12345775812980444929,15402914686877747983,1107125903724646195,15213815680197263644,17370314475371550407,1081318356581240000,14776253567900643654,3085812324769714416,1288301139307443470,17782479850776561856,16212903750519825040,106709394407105131,2012507600871048735,2819013398775991552,2245951768360193869,13741534365880361457,129219562621940188,3598973214164527391,3537863393536060211,18269868606428421922,4183686783181991017,17447808257812011139,14967602496031994801,9814361036453343933]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 11 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 11) (nx := s34_x_5) (decHints s34_P 23 [16247630729895064289,15836252066504463280,769228]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T := 29273844261322856
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (255,5,[0,1,2],false) := mkSlice (w := 0) s35_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s35_B s2_B s2_L (by decide +kernel)
def s35_Z : List SliceD := [(52428,4,[0,2,3],false),(43690,4,[1,2,3],false),(255,5,[0,1,2],false),(61680,4,[0,1,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,0,1)]),(2,[(0,0,2)]),(2,[(0,1,2)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,5,6],[0,1,2,4,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [8,32,64]
def s35_QM : List Nat := [1,2,4,16,128,256,512,1024,2048,4096,8192,16384,32768]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 7 7 8191 3 13 8192 67117057 549755813887 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,12,11,13]]
def s35_d_3 : List (List Nat) := [[w0,w8,w3,w208],[w9,w24,w6,w29]]
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 3 [16]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 2 = s35_d_3.length := rfl
def s35_d_4 : List (List Nat) := [[w52,w0,w8,w3,w29],[w42,w0,w8,w3,w29],[w9,w24,w8,w3,w29],[w9,w0,w6,w3,w29],[w14,w0,w8,w3,w29],[w24,w0,w6,w8,w29],[w19,w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 2) (nx := s35_x_3) (decHints s35_P 14 [36310826876940327]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 7 = s35_d_4.length := rfl
def s35_d_5 : List (List Nat) := [[w9,w0,w8,w3,w29],[w24,w0,w8,w3,w29],[w0,w6,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 7) (nx := s35_x_4) (decHints s35_P 74 [1288069361515823360,12684127827437175065,13047264440361492753,3508481316168619312,13757254340576102,1590]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 3 = s35_d_5.length := rfl
def s35_d_6 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 3) (nx := s35_x_5) (decHints s35_P 24 [653270513226354695,4269212303875]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def s36_T := 29390392493894248
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (3422604288,4,[0,2,4],false) := mkSlice (w := 10) s36_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (168430090,3,[1,3,4],false) := mkSlice (w := 1) s36_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (2863289685,7,[1,2,3,0],false) := mkEqSlice (src := 0) (dst := 4) s36_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s36_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (255,5,[0,1,2],false) := mkSlice (w := 0) s36_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (65535,7,[3,0,1,2],false) := mkSlice (w := 0) s36_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (4278190335,7,[0,1,2,3],false) := mkEqSlice (src := 3) (dst := 4) s36_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_7 : SliceProp true s36_R s36_T (572662306,3,[2,3,4],false) := mkSlice (w := 1) s36_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_8 : SliceProp true s36_R s36_T (4026593280,4,[0,1,4],false) := mkSlice (w := 12) s36_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_9 : SliceProp true s36_R s36_T (3284386755,6,[1,3,0,4],false) := mkEqSlice (src := 1) (dst := 2) s36_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_10 : SliceProp true s36_R s36_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s36_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_11 : SliceProp true s36_R s36_T (3425946675,7,[0,2,4,1],false) := mkEqSlice (src := 1) (dst := 3) s36_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_12 : SliceProp true s36_R s36_T (4027576335,7,[0,1,4,2],false) := mkEqSlice (src := 2) (dst := 3) s36_B s33_B s33_L (by decide +kernel)
def s36_Z : List SliceD := [(3422604288,4,[0,2,4],false),(168430090,3,[1,3,4],false),(2863289685,7,[1,2,3,0],false),(2863311530,6,[1,2,3,4],false),(255,5,[0,1,2],false),(65535,7,[3,0,1,2],false),(4278190335,7,[0,1,2,3],false),(572662306,3,[2,3,4],false),(4026593280,4,[0,1,4],false),(3284386755,6,[1,3,0,4],false),(4294901760,7,[0,1,2,3],false),(3425946675,7,[0,2,4,1],false),(4027576335,7,[0,1,4,2],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_12
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1),(1,0,1),(0,3,5)]),(3,[(3,1,0)]),(4,[]),(2,[]),(5,[(0,1,2),(0,4,3)]),(6,[(0,0,1),(0,4,2)]),(7,[]),(3,[(1,0,1)]),(5,[(0,1,2),(3,4,3)]),(6,[(0,0,1),(3,4,2)]),(8,[]),(5,[(0,1,2),(0,2,3)]),(6,[(0,0,1),(0,1,2)]),(2,[(1,1,3)]),(5,[(0,1,3),(3,4,2)]),(6,[(0,0,2),(3,4,1)]),(5,[(0,1,3),(0,2,3)]),(6,[(0,0,2),(0,1,2)]),(2,[(1,0,3)]),(5,[(0,2,3),(2,1,4)]),(6,[(0,1,2),(2,0,4)]),(4,[(0,1,2),(1,1,2)]),(2,[(0,0,1),(1,0,1)]),(9,[]),(5,[(0,2,3),(1,2,3)]),(2,[(1,0,1),(0,3,4)]),(4,[(0,0,1)]),(5,[(1,2,0),(0,1,4)]),(4,[(0,0,2)]),(5,[(1,3,0),(0,1,4)]),(5,[(0,1,2)]),(3,[]),(6,[(0,0,1)]),(4,[(2,0,1)]),(5,[(2,1,2)]),(5,[(0,1,3)]),(6,[(0,0,2)]),(4,[(2,0,2)]),(5,[(2,1,3)]),(5,[(2,1,0)]),(4,[(0,1,2)]),(2,[(0,0,1)]),(5,[(0,2,3)]),(6,[(0,1,2)]),(2,[(1,0,1)]),(5,[(1,2,3)]),(5,[(2,2,3)]),(5,[(3,2,3)]),(5,[(1,2,0)]),(10,[]),(5,[(1,3,0)]),(11,[]),(12,[]),(5,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[3,5,6,9,11,13,14,19,21,22],[0,1,2,4,7,8,10,12,15,16,17,18,20,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [8,32,64,512,2048,8192,16384,524288,2097152,4194304]
def s36_QM : List Nat := [1,2,4,16,128,256,1024,4096,32768,65536,131072,262144,1048576,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 56 56 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0,1,12,4,3,8,5,33,9,6,16,51,56,28,30,32],[44,13,37,60,61,63,42,48,49,10,23,26,57,58,59,62],[35,36,64,65,66,67,68,70,39,40,72,2,7,11,14,15],[17,18,19,20,21,22,24,25,27,29,31,34,38,69,41,71],[43,45,73,46,47,74,75,76,50,77,52,53,54,55]]
def s36_d_5 : List (List Nat) := [[w20,w0,w6,w29,w39]]
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 14 [229798215422208]) s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 1 = s36_d_5.length := rfl
def s36_d_6 : List (List Nat) := [[w52,w0,w8,w3,w29,w39],[w9,w0,w8,w3,w186,w29,w39],[w42,w9,w0,w8,w3,w29,w39],[w42,w0,w8,w3,w29,w39],[w9,w0,w6,w3,w29,w39],[w7,w9,w0,w3,w29,w39],[w0,w8,w11,w3,w29,w39],[w23,w0,w6,w3,w29,w39],[w24,w0,w8,w13,w3,w29,w39],[w14,w24,w0,w8,w3,w29,w39],[w14,w0,w8,w3,w29,w39],[w24,w0,w6,w8,w29,w39],[w22,w24,w0,w8,w29,w39],[w0,w209,w8,w3,w29,w39],[w17,w0,w6,w8,w29,w39],[w19,w0,w8,w3,w29,w39],[w0,w6,w26,w29,w39],[w20,w0,w8,w3,w29,w39],[w210,w0,w8,w3,w29,w39],[w62,w0,w8,w3,w29,w39],[w211,w0,w8,w3,w29,w39],[w212,w0,w8,w3,w29,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 1) (nx := s36_x_5) (decHints s36_P 367 [6994988582467354849,1730597582827368726,63402242816873744,206801704960569648,4688248389267177792,1153343980862046689,5555718172530708736,2167040730312400945,4675089373912372192,6499538897680077824,1228920716257203267,15358451292959674592,1306571941491529686,1369111951989149712,72868081513345421,1154066243620364574,1014741562170736912,2284978792560700829,1130698256667181501,244938068224705790,5899745271104930432,7364230026135601172,135457642663527507,2456678485374407454,144152572383665665,2162065465175517982,4251417702578533987,253]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
def s36_x_6 := toC16 s36_d_6
theorem s36_n_6 : 22 = s36_d_6.length := rfl
def s36_d_7 : List (List Nat) := [[w9,w0,w8,w3,w29,w39],[w23,w0,w8,w3,w29,w39],[w24,w0,w8,w3,w29,w39],[w17,w0,w8,w3,w29,w39],[w151,w0,w8,w3,w29,w39],[w0,w6,w8,w3,w29,w39],[w0,w8,w3,w26,w29,w39],[w22,w0,w8,w3,w29,w39],[w7,w0,w8,w3,w29,w39],[w0,w8,w3,w29,w70,w39],[w0,w8,w3,w29,w38,w39]]
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 22) (nx := s36_x_6) (decHints s36_P 581 [3180985827657138400,6218126600410510652,3118539624595850134,11170344025397171200,5445608425038844384,12745187987798333771,16170421079330930180,5124538324140351536,6659817095092154439,10088353168768504800,3545370915025207708,2388052881382446715,2498391073016068929,1908254810120106428,1221516168017351186,4693015802631320082,1595984159264740132,1302142910884573555,15861151282409576215,5629817435375594732,7155659117133955840,4818924453025231328,16365522279277147184,1446131766540578817,12398879267953579023,5832560709081353233,1421763105882382929,18167524656437114291,16145492969189924901,6988373153481302305,301185986223153888,16211867979522509854,17356933300092067885,2711436485987786896,12841225017002877019,4766141168475120220,2440992009415770114,2327835303895650784,6570201065667698178,1288199930850949344,161568677239578654,17501021308574572990,71496851215540416,3665963297548680707,16144052128242863375,16375898451824614947,280071166700682753,12906757107737490222,0]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
def s36_x_7 := toC16 s36_d_7
theorem s36_n_7 : 11 = s36_d_7.length := rfl
def s36_d_8 : List (List Nat) := [[w0,w8,w3,w29,w39]]
set_option maxHeartbeats 0 in
theorem s36_l_8 : LevelN true s36_T 8 s36_d_8 := levelStep_fast (nl := 11) (nx := s36_x_7) (decHints s36_P 42 [10048502492875048731,10103767166855898931,1295280981736108063,3509203644233485107]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 9 := lowSearch s36_B s36_l_8 (by decide +kernel)

def s37_T := 11325141567421480
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (1426085120,4,[1,2,4],false) := mkSlice (w := 8) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s37_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (21845,4,[3,1,2],false) := mkSlice (w := 0) s37_B s5_B s5_L (by decide +kernel)
def s37_Z : List SliceD := [(1426085120,4,[1,2,4],false),(808464432,3,[0,3,4],false),(21845,4,[3,1,2],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[3,5,10,11,12,13,19,21],[0,1,2,4,6,7,8,9,14,15,16,17,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [8,32,1024,2048,4096,8192,524288,2097152]
def s37_QM : List Nat := [1,2,4,16,64,128,256,512,16384,32768,65536,131072,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 3 3 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0,1,2]]
def s37_d_6 : List (List Nat) := [[w0,w8,w3,w29,w39]]
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 18 [149201391931363296,16644182558]) s37_cfg (LevelN_nil true s37_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 7 := lowSearch s37_B s37_l_6 (by decide +kernel)

def s38_T := 200413241481364168
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s38_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (43605,5,[1,2,0],false) := mkEqSlice (src := 0) (dst := 3) s38_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (50115,4,[0,1,3],false) := mkEqSlice (src := 1) (dst := 2) s38_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s38_B s5_B s5_L (by decide +kernel)
def s38_Z : List SliceD := [(43690,4,[1,2,3],false),(43605,5,[1,2,0],false),(50115,4,[0,1,3],false),(3855,4,[0,1,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_3
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,2)]),(2,[]),(3,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [8,64,128,512]
def s38_QM : List Nat := [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 4 4 4095 4 12 4096 68736258049 281474976710655 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0,3,2,5,1,4,6,7]]
def s38_d_3 : List (List Nat) := [[w213,w0,w8,w29],[w40,w50,w0,w3]]
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
def s38_x_3 := toC16 s38_d_3
theorem s38_n_3 : 2 = s38_d_3.length := rfl
def s38_d_4 : List (List Nat) := [[w0,w59,w8,w3,w29],[w0,w8,w3,w29,w70],[w40,w0,w8,w3,w29],[w50,w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 2) (nx := s38_x_3) (decHints s38_P 10 [220419330624]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
theorem s38_n_4 : 4 = s38_d_4.length := rfl
def s38_d_5 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 4) (nx := s38_x_4) (decHints s38_P 15 [1685280987570771424,30]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 6 := lowSearch s38_B s38_l_5 (by decide +kernel)

def s39_T := 12166660041840568536
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s39_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (61680,4,[3,1,0],true) := mkSlice (w := 4) s39_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (255,3,[1,2,0],false) := mkSlice (w := 0) s39_B s11_B s11_L (by decide +kernel)
def s39_Z : List SliceD := [(13107,4,[2,0,3],false),(61680,4,[3,1,0],true),(255,3,[1,2,0],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_2
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,2,1)]),(1,[]),(2,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[3,4,6,7,11,13,15],[0,1,2,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [8,16,64,128,2048,8192,32768]
def s39_QM : List Nat := [1,2,4,32,256,512,1024,4096,16384]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0,1,2,4,5,3,6]]
def s39_d_3 : List (List Nat) := [[w214,w0,w3,w29],[w0,w8,w162,w29]]
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 0 []) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
def s39_x_3 := toC16 s39_d_3
theorem s39_n_3 : 2 = s39_d_3.length := rfl
def s39_d_4 : List (List Nat) := [[w23,w0,w3,w29],[w0,w8,w3,w29,w36],[w151,w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 2) (nx := s39_x_3) (decHints s39_P 8 [1093669120]) s39_cfg s39_l_3 s39_n_3 rfl (by decide +kernel)
def s39_x_4 := toC16 s39_d_4
theorem s39_n_4 : 3 = s39_d_4.length := rfl
def s39_d_5 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := levelStep_fast (nl := 3) (nx := s39_x_4) (decHints s39_P 20 [6774931518086197728,1188130]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 6 := lowSearch s39_B s39_l_5 (by decide +kernel)

def s40_T := 10995706271387654296
def s40_R : List Nat := [0,1,2]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
def s40_Z : List SliceD := []
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := fun _ h => by cases h
def s40_C : List (Nat × List (Nat × Nat × Nat)) := []
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [8,16,128]
def s40_QM : List Nat := [1,2,4,32,64]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 0 0 31 3 5 32 1057 32767 s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0,1,2,3]]
def s40_d_1 : List (List Nat) := [[w16,w0],[w21,w8]]
set_option maxHeartbeats 0 in
theorem s40_l_1 : LevelN true s40_T 1 s40_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 0 []) s40_cfg (LevelN_nil true s40_T 0) rfl rfl (by decide +kernel)
def s40_x_1 := toC16 s40_d_1
theorem s40_n_1 : 2 = s40_d_1.length := rfl
def s40_d_2 : List (List Nat) := [[w0,w8,w25],[w18,w0,w8],[w0,w8,w26],[w7,w0,w8]]
set_option maxHeartbeats 0 in
theorem s40_l_2 : LevelN true s40_T 2 s40_d_2 := levelStep_fast (nl := 2) (nx := s40_x_1) (decHints s40_P 2 [16]) s40_cfg s40_l_1 s40_n_1 rfl (by decide +kernel)
def s40_x_2 := toC16 s40_d_2
theorem s40_n_2 : 4 = s40_d_2.length := rfl
def s40_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxHeartbeats 0 in
theorem s40_l_3 : LevelN true s40_T 3 s40_d_3 := levelStep_fast (nl := 4) (nx := s40_x_2) (decHints s40_P 4 [12816]) s40_cfg s40_l_2 s40_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 4 := lowSearch s40_B s40_l_3 (by decide +kernel)

def s41_T := 784201251077360354
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (43690,4,[2,3,1],true) := mkSlice (w := 1) s41_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_1 : SliceProp true s41_R s41_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s41_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_2 : SliceProp true s41_R s41_T (255,3,[2,0,1],false) := mkSlice (w := 0) s41_B s11_B s11_L (by decide +kernel)
def s41_Z : List SliceD := [(43690,4,[2,3,1],true),(52428,4,[0,2,3],false),(255,3,[2,0,1],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_2
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,1)]),(1,[]),(2,[]),(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,5,6,7,9,11],[0,2,3,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [2,32,64,128,512,2048]
def s41_QM : List Nat := [1,4,8,16,256,1024,4096,8192,16384,32768]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[1,0,2,5,3,4,6]]
def s41_d_3 : List (List Nat) := [[w40,w215,w3,w29],[w40,w33,w0,w3]]
set_option maxHeartbeats 0 in
theorem s41_l_3 : LevelN true s41_T 3 s41_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 0 []) s41_cfg (LevelN_nil true s41_T 2) rfl rfl (by decide +kernel)
def s41_x_3 := toC16 s41_d_3
theorem s41_n_3 : 2 = s41_d_3.length := rfl
def s41_d_4 : List (List Nat) := [[w40,w0,w3,w29],[w0,w8,w3,w29,w38],[w33,w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 2) (nx := s41_x_3) (decHints s41_P 9 [13724876881]) s41_cfg s41_l_3 s41_n_3 rfl (by decide +kernel)
def s41_x_4 := toC16 s41_d_4
theorem s41_n_4 : 3 = s41_d_4.length := rfl
def s41_d_5 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 3) (nx := s41_x_4) (decHints s41_P 20 [6187967955885887504,156448]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 6 := lowSearch s41_B s41_l_5 (by decide +kernel)

def s42_T := 787016043794795244
def s42_R : List Nat := [0,1,2,3]
def s42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s42_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SliceProp true s42_R s42_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s42_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SliceProp true s42_R s42_T (52275,4,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s42_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_3 : SliceProp true s42_R s42_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s42_B s11_B s11_L (by decide +kernel)
def s42_Z : List SliceD := [(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(52275,4,[0,1,2],false),(3855,3,[0,1,3],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_3
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[]),(2,[]),(0,[]),(3,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [4,8,32,64,128,512,2048]
def s42_QM : List Nat := [1,2,16,256,1024,4096,8192,16384,32768]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[2,0,4,6,5,1,3,7,8]]
def s42_d_3 : List (List Nat) := [[w212,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s42_l_3 : LevelN true s42_T 3 s42_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 0 []) s42_cfg (LevelN_nil true s42_T 2) rfl rfl (by decide +kernel)
def s42_x_3 := toC16 s42_d_3
theorem s42_n_3 : 1 = s42_d_3.length := rfl
def s42_d_4 : List (List Nat) := [[w0,w3,w29,w70],[w0,w8,w3,w29,w38],[w34,w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s42_l_4 : LevelN true s42_T 4 s42_d_4 := levelStep_fast (nl := 1) (nx := s42_x_3) (decHints s42_P 8 [101909777]) s42_cfg s42_l_3 s42_n_3 rfl (by decide +kernel)
def s42_x_4 := toC16 s42_d_4
theorem s42_n_4 : 3 = s42_d_4.length := rfl
def s42_d_5 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := levelStep_fast (nl := 3) (nx := s42_x_4) (decHints s42_P 23 [16145987483151241232,35555172403]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 6 := lowSearch s42_B s42_l_5 (by decide +kernel)

def s43_T := 13170542986054282
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,6,14),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s43_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_1 : SliceProp true s43_R s43_T (2863311530,6,[4,3,2,1],true) := mkSlice (w := 1) s43_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_2 : SliceProp true s43_R s43_T (572662306,3,[3,2,4],true) := mkSlice (w := 1) s43_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_3 : SliceProp true s43_R s43_T (1145324612,5,[2,3,4],false) := mkSlice (w := 2) s43_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_4 : SliceProp true s43_R s43_T (65280,3,[1,0,2],false) := mkSlice (w := 8) s43_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_5 : SliceProp true s43_R s43_T (3425946675,6,[0,2,1,4],false) := mkEqSlice (src := 1) (dst := 3) s43_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_6 : SliceProp true s43_R s43_T (16711935,6,[0,1,4,2],false) := mkSlice (w := 0) s43_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_7 : SliceProp true s43_R s43_T (202116108,3,[0,4,3],false) := mkSlice (w := 2) s43_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_8 : SliceProp true s43_R s43_T (16711680,3,[0,1,2],false) := mkSlice (w := 16) s43_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_9 : SliceProp true s43_R s43_T (13369548,3,[0,4,2],false) := mkSlice (w := 2) s43_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_10 : SliceProp true s43_R s43_T (15728880,4,[0,1,4],false) := mkSlice (w := 4) s43_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_11 : SliceProp true s43_R s43_T (4027576335,6,[1,0,4,2],false) := mkEqSlice (src := 2) (dst := 3) s43_B s42_B s42_L (by decide +kernel)
def s43_Z : List SliceD := [(4042322160,6,[0,1,3,4],false),(2863311530,6,[4,3,2,1],true),(572662306,3,[3,2,4],true),(1145324612,5,[2,3,4],false),(65280,3,[1,0,2],false),(3425946675,6,[0,2,1,4],false),(16711935,6,[0,1,4,2],false),(202116108,3,[0,4,3],false),(16711680,3,[0,1,2],false),(13369548,3,[0,4,2],false),(15728880,4,[0,1,4],false),(4027576335,6,[1,0,4,2],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_11
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(3,1,3)]),(1,[(0,3,2),(2,2,0)]),(0,[(0,1,3),(1,0,4)]),(2,[]),(0,[(3,1,2)]),(0,[(1,1,2)]),(3,[]),(4,[]),(1,[]),(0,[(0,1,3)]),(5,[]),(6,[]),(7,[]),(6,[(0,1,3)]),(3,[(1,0,2)]),(8,[]),(0,[(2,1,2)]),(1,[(0,3,2)]),(6,[(3,1,3)]),(3,[(0,1,2)]),(9,[]),(1,[(3,1,0)]),(3,[(3,1,2)]),(3,[(3,2,0)]),(3,[(1,2,1)]),(6,[(0,1,2)]),(1,[(2,2,0)]),(10,[]),(0,[(1,1,3)]),(0,[(2,1,3)]),(11,[]),(3,[(2,0,1)]),(1,[(2,2,1)]),(3,[(0,0,2)]),(1,[(0,2,0)]),(1,[(1,1,0)])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[1,3,7,9,11,14,15,17,18,19,21],[0,2,4,5,6,8,10,12,13,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [2,8,128,512,2048,16384,32768,131072,262144,524288,2097152]
def s43_QM : List Nat := [1,4,16,32,64,256,1024,4096,8192,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 37 37 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[4,8,7,0,12,13,16,2,1,9,28,11,25,6,22,10],[23,24,5,39,42,31,14,15,40,41,43,45,49,47,48,27],[30,50,51,57,34,70,78,3,37,38,44,46,26,32,17,53],[54,55,61,65,66,67,68,35,36,18,19,20,21,29,52,56],[58,59,60,62,63,64,33,69,71,72,73,74,75,76,77,79],[80]]
def s43_d_5 : List (List Nat) := [[w216,w0,w6,w8,w3,w39],[w216,w0,w8,w3,w39],[w0,w6,w3,w29,w217,w39],[w103,w40,w0,w6,w29,w39],[w40,w79,w0,w6,w3,w39],[w0,w6,w3,w29,w176,w39],[w103,w0,w6,w181,w29,w39],[w218,w0,w8,w3,w29,w39],[w79,w0,w8,w174,w3,w39],[w219,w0,w8,w29,w39],[w40,w0,w220,w3,w29,w39],[w175,w8,w221,w3,w29,w39],[w0,w181,w220,w3,w29,w39],[w79,w0,w222,w8,w3,w39],[w79,w0,w8,w110,w3,w39]]
set_option maxHeartbeats 0 in
theorem s43_l_5 : LevelN true s43_T 5 s43_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 5 [837507]) s43_cfg (LevelN_nil true s43_T 4) rfl rfl (by decide +kernel)
def s43_x_5 := toC16 s43_d_5
theorem s43_n_5 : 15 = s43_d_5.length := rfl
def s43_d_6 : List (List Nat) := [[w0,w6,w8,w3,w29,w173,w39],[w0,w8,w3,w29,w173,w39],[w0,w223,w8,w3,w29,w39],[w0,w6,w8,w3,w29,w39,w224],[w0,w8,w3,w29,w39,w224],[w225,w0,w8,w3,w29,w39],[w226,w0,w6,w8,w3,w29,w39],[w226,w0,w8,w3,w29,w39],[w40,w0,w6,w3,w29,w39],[w0,w6,w181,w3,w29,w39],[w103,w0,w6,w8,w29,w39],[w0,w6,w8,w3,w29,w39,w114],[w79,w0,w6,w8,w3,w29,w39],[w0,w8,w174,w3,w29,w39],[w0,w8,w3,w29,w39,w227],[w0,w8,w3,w29,w217,w39],[w228,w40,w0,w3,w29,w39],[w103,w40,w0,w8,w3,w29,w39],[w40,w79,w0,w8,w3,w39],[w181,w8,w221,w3,w29,w39],[w228,w0,w181,w3,w29,w39],[w175,w0,w181,w8,w3,w29,w39],[w175,w0,w8,w3,w29,w39],[w0,w8,w3,w29,w176,w39],[w103,w0,w181,w8,w3,w29,w39],[w228,w0,w8,w220,w3,w29,w39],[w0,w8,w220,w3,w29,w39],[w0,w8,w3,w29,w229,w39],[w228,w33,w0,w8,w3,w29,w39],[w228,w0,w8,w93,w3,w29,w39],[w103,w33,w0,w8,w29,w39],[w33,w79,w0,w8,w3,w39],[w230,w0,w8,w3,w29,w39],[w103,w0,w8,w93,w29,w39],[w0,w8,w3,w29,w107,w39],[w0,w231,w8,w3,w29,w39],[w0,w8,w3,w29,w177,w39],[w0,w222,w8,w3,w29,w39,w114],[w0,w222,w8,w3,w29,w39],[w0,w8,w110,w3,w29,w39,w114],[w0,w8,w110,w3,w29,w39],[w79,w0,w8,w3,w39,w114],[w0,w232,w8,w3,w29,w39],[w0,w8,w101,w3,w29,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_6 : LevelN true s43_T 6 s43_d_6 := levelStep_fast (nl := 15) (nx := s43_x_5) (decHints s43_P 769 [32213492521007872,3112747165906842291,16172989832199278593,1261079364105143472,2823136507693565952,13272730686099319991,17032967035721819484,14628818611096482016,8237330161600253957,2166936429047325479,3459014134921593312,4674774761010802691,8137168810778770694,3521920599967412704,16308149653889653507,5827995979849278736,1134924979062551829,2823388927157605890,6202348541646668551,148063702385414881,2306425828727280408,594757862756497191,2387242953083130113,76001271131267089,1220494319581790722,12831339020965453829,1306362879439618323,14753829625513372430,4468135987934987212,2319916834823871491,16155258998984043324,8223027571265376576,16247583039366601586,9372308652189503952,2306719299335310368,2030085505903626023,389089824181665797,5865850738638792480,1227795094188327699,5851043559814537460,1878347602055127347,3594003356893523476,94822089529233491,1887871709163641872,3545763509349479026,3678885672305898465,1176759480147251275,1391983928401143590,8102094481747291667,577595104979792608,2864592193048674587,1238794814469330727,3594291027358467123,506374451551978417,76596906335482638,1373972957796397584,773009713]) s43_cfg s43_l_5 s43_n_5 rfl (by decide +kernel)
def s43_x_6 := toC16 s43_d_6
theorem s43_n_6 : 44 = s43_d_6.length := rfl
def s43_d_7 : List (List Nat) := [[w0,w6,w8,w3,w29,w39],[w40,w0,w8,w3,w29,w39],[w0,w181,w8,w3,w29,w39],[w228,w0,w8,w3,w29,w39],[w33,w0,w8,w3,w29,w39],[w0,w8,w93,w3,w29,w39],[w103,w0,w8,w3,w29,w39],[w0,w8,w3,w29,w39,w114],[w79,w0,w8,w3,w29,w39]]
set_option maxHeartbeats 0 in
theorem s43_l_7 : LevelN true s43_T 7 s43_d_7 := levelStep_fast (nl := 44) (nx := s43_x_6) (decHints s43_P 619 [2531025190144450592,3611376865733779939,13308220121134455872,2315945309091073725,14259278237388639234,2314885516240927538,806197868726628384,17368984913579139692,2315415495423156272,3323850185109143584,6718548283465990688,10668781365904675857,2314885538334641696,5443447374928282144,508647299175478019,2315415413294514443,1490992545960828448,144680345690799435,1117159903351997068,63690357963973641,153159779349561886,16324425279082602528,2190374951659068514,5913877982544501281,11649433563066938426,1086512384785077549,1789358491302040283,14686486055131472707,4112521607096419673,6390917713696463390,5859493307177766738,12330027933714100637,5486824788960273217,1104035403903973721,5092268323384831038,13026132192535163107,6205453150944914278,14067787160381543773,15932507196989255226,15139151529931522324,7355523065395756189,4763413203098993137,1374476541922513937,13565330347041831595,2741305040791802945,2261672786831472161,4277077534288690197,1459512712325970779,7859137985150828902,1612653502935426580,1142669633]) s43_cfg s43_l_6 s43_n_6 rfl (by decide +kernel)
def s43_x_7 := toC16 s43_d_7
theorem s43_n_7 : 9 = s43_d_7.length := rfl
def s43_d_8 : List (List Nat) := [[w0,w8,w3,w29,w39]]
set_option maxHeartbeats 0 in
theorem s43_l_8 : LevelN true s43_T 8 s43_d_8 := levelStep_fast (nl := 9) (nx := s43_x_7) (decHints s43_P 37 [15893927193165902562,3759857574778913331,55446464343159787]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 9 := lowSearch s43_B s43_l_8 (by decide +kernel)

def s44_T := 200976200024851146
def s44_R : List Nat := [0,1,2,3]
def s44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (43605,5,[1,2,0],false) := mkEqSlice (src := 0) (dst := 3) s44_B s1_B s1_L (by decide +kernel)
def s44_Z : List SliceD := [(43605,5,[1,2,0],false)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [2,8,64,128,512]
def s44_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[0]]
def s44_d_4 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s44_l_4 : LevelN true s44_T 4 s44_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 2 [480]) s44_cfg (LevelN_nil true s44_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 5 := lowSearch s44_B s44_l_4 (by decide +kernel)

def s45_T := 17603773870279306
def s45_R : List Nat := [0,1,2,3,4]
def s45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,17,25),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s45_s_0 : SliceProp true s45_R s45_T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) s45_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_1 : SliceProp true s45_R s45_T (202116108,3,[0,4,3],false) := mkSlice (w := 2) s45_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_2 : SliceProp true s45_R s45_T (3342387,3,[4,0,2],false) := mkSlice (w := 0) s45_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_3 : SliceProp true s45_R s45_T (15728880,4,[0,4,1],false) := mkSlice (w := 4) s45_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_4 : SliceProp true s45_R s45_T (16711680,4,[0,1,2],false) := mkSlice (w := 16) s45_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_5 : SliceProp true s45_R s45_T (2863311530,6,[4,3,2,1],true) := mkSlice (w := 1) s45_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_6 : SliceProp true s45_R s45_T (2857740885,8,[1,2,0,4],false) := mkEqSlice (src := 0) (dst := 3) s45_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_7 : SliceProp true s45_R s45_T (16711935,7,[0,4,1,2],false) := mkSlice (w := 0) s45_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_8 : SliceProp true s45_R s45_T (858993459,5,[0,4,2,3],false) := mkSlice (w := 0) s45_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_9 : SliceProp true s45_R s45_T (2694881440,4,[1,3,4],false) := mkSlice (w := 5) s45_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_10 : SliceProp true s45_R s45_T (2779096485,7,[0,1,3,4],false) := mkEqSlice (src := 0) (dst := 2) s45_B s33_B s33_L (by decide +kernel)
def s45_Z : List SliceD := [(1431633920,4,[1,2,3],false),(202116108,3,[0,4,3],false),(3342387,3,[4,0,2],false),(15728880,4,[0,4,1],false),(16711680,4,[0,1,2],false),(2863311530,6,[4,3,2,1],true),(2857740885,8,[1,2,0,4],false),(16711935,7,[0,4,1,2],false),(858993459,5,[0,4,2,3],false),(2694881440,4,[1,3,4],false),(2779096485,7,[0,1,3,4],false)]
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := by
  intro s hs
  unfold s45_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_10
  exact absurd hs (by simp)
def s45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,2,0),(1,2,1)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(3,1,0)]),(6,[(0,0,1),(1,4,2)]),(5,[(0,3,2),(3,1,0)]),(5,[(3,3,2),(3,1,0)]),(7,[(0,2,3),(3,4,1)]),(8,[(3,3,1)]),(7,[(1,2,3),(0,4,1),(2,0,5)]),(7,[(3,2,3),(1,4,0)]),(5,[(3,3,2)]),(7,[(3,2,3),(3,4,1)]),(5,[(3,3,2),(0,2,0)]),(7,[(3,2,3),(0,2,1),(0,3,1)]),(5,[(3,3,2),(3,2,0)]),(9,[]),(7,[(3,2,3),(0,4,1)]),(7,[(3,2,3),(3,2,1)]),(0,[(3,2,0)]),(7,[(3,2,3),(0,2,1)]),(0,[(1,2,0)]),(0,[(3,2,1)]),(7,[(3,2,3),(0,3,1)]),(0,[(1,2,1)]),(7,[(2,2,1),(3,4,3),(1,0,5)]),(3,[(1,1,0)]),(6,[(1,1,2)]),(8,[]),(7,[(2,0,2),(3,4,3)]),(7,[(0,0,1),(1,4,2)]),(9,[(3,1,2)]),(6,[(3,0,1)]),(5,[(0,3,2),(1,4,1)]),(7,[(0,2,3),(3,2,1)]),(7,[(3,2,3)]),(7,[(3,2,3),(3,4,0)]),(7,[(0,2,1),(2,0,4)]),(7,[(0,2,1),(3,4,3)]),(5,[(0,3,0)]),(7,[(0,2,1),(0,3,1)]),(5,[(3,3,0),(3,4,2)]),(7,[(3,2,1),(3,4,3)]),(6,[(0,1,3),(1,2,4)]),(7,[(0,3,1),(1,0,4)]),(7,[(0,3,1),(2,0,4)]),(7,[(0,3,1),(1,2,4)]),(7,[(3,2,1)]),(7,[(0,2,1)]),(6,[(3,2,3),(0,4,1)]),(7,[(0,3,1)]),(5,[]),(7,[(0,0,2)]),(7,[(2,0,2)]),(7,[(0,0,3)]),(7,[(0,0,1)]),(7,[(0,2,3)]),(5,[(3,3,0)]),(10,[]),(7,[])]
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[[]],[1,3,7,9,11,15,17,18,19,20,21],[0,2,4,5,6,8,10,12,13,14,16,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM : List Nat := [2,8,128,512,2048,32768,131072,262144,524288,1048576,2097152]
def s45_QM : List Nat := [1,4,16,32,64,256,1024,4096,8192,16384,65536,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 63 63 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := [[0,2,4,3,5,31,6,19,11,38,15,14,10,54,9,39],[34,23,30,50,65,68,69,71,73,53,63,66,67,70,62,64],[7,13,74,77,72,75,81,103,110,115,51,59,8,21,26,35],[78,79,83,84,87,88,92,94,95,96,99,100,101,111,112,113],[114,117,118,123,42,48,58,18,20,24,25,76,80,86,89,90],[93,97,98,104,106,107,108,109,120,121,122,41,124,125,126,127],[128,45,49,1,16,22,27,29,33,36,82,37,85,91,105,116],[119,40,131,132,133,134,135,139,55,56,57,60,12,17,28,32],[43,129,44,130,46,47,136,137,138,140,52,141,142,102,61]]
def s45_d_4 : List (List Nat) := [[w233,w167,w0,w8,w3],[w79,w0,w234,w8,w3],[w159,w233,w0,w8,w3],[w79,w235,w0,w8,w3],[w79,w236,w8,w3,w237],[w238,w236,w8,w3,w39],[w79,w236,w8,w239,w3],[w79,w62,w8,w239,w3],[w79,w74,w7,w0,w181],[w240,w7,w0,w8,w39],[w241,w242,w7,w0,w39],[w243,w242,w79,w8,w3]]
set_option maxHeartbeats 0 in
theorem s45_l_4 : LevelN true s45_T 4 s45_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 3 [137331440]) s45_cfg (LevelN_nil true s45_T 3) rfl rfl (by decide +kernel)
def s45_x_4 := toC16 s45_d_4
theorem s45_n_4 : 12 = s45_d_4.length := rfl
def s45_d_5_0 : List (List Nat) := [[w0,w8,w244,w3,w29,w39],[w167,w0,w8,w3,w173,w39],[w226,w167,w0,w8,w3,w29],[w79,w167,w0,w6,w8,w3],[w0,w234,w8,w3,w29,w39],[w79,w7,w167,w0,w8,w3],[w245,w79,w167,w0,w8,w3],[w242,w79,w167,w0,w8,w3],[w246,w79,w167,w0,w8,w3],[w0,w247,w8,w3,w29,w39],[w159,w0,w8,w3,w173,w39],[w159,w226,w0,w8,w3,w29],[w159,w79,w0,w6,w8,w3],[w235,w0,w8,w3,w29,w39],[w159,w79,w7,w0,w8,w3],[w0,w8,w3,w248,w39],[w0,w8,w3,w173,w39,w249],[w233,w0,w8,w3,w173,w39],[w233,w0,w8,w3,w39],[w233,w226,w0,w8,w3,w39],[w79,w226,w0,w8,w3,w39],[w79,w250,w0,w6,w3,w39],[w233,w79,w0,w8,w3,w39],[w242,w79,w0,w6,w3,w39],[w79,w0,w8,w93,w26,w39],[w251,w8,w3,w252,w29,w39],[w79,w0,w8,w3,w252,w39],[w246,w79,w0,w8,w26,w39],[w253,w79,w0,w8,w3,w39],[w79,w0,w8,w3,w254,w39],[w255,w79,w0,w8,w3,w39],[w236,w8,w3,w29,w39,w237],[w236,w8,w239,w3,w29,w39],[w7,w236,w181,w3,w29,w39],[w79,w7,w236,w8,w3,w39],[w62,w8,w239,w3,w29,w39],[w7,w62,w181,w3,w29,w39],[w74,w7,w62,w8,w29,w39],[w79,w7,w62,w8,w3,w39],[w0,w8,w239,w3,w29,w39],[w79,w256,w0,w8,w3,w39],[w79,w7,w0,w8,w3,w237],[w238,w7,w0,w8,w3,w39],[w79,w7,w0,w8,w239,w3],[w79,w0,w8,w239,w3,w39],[w79,w0,w8,w239,w3],[w7,w0,w3,w257,w29,w39],[w7,w0,w181,w93,w29,w39],[w74,w7,w0,w181,w29,w39],[w79,w7,w0,w181,w3,w39],[w74,w7,w250,w0,w29,w39],[w79,w7,w250,w0,w3,w39],[w79,w7,w0,w8,w93,w39],[w7,w258,w0,w8,w29,w39],[w79,w74,w7,w0,w8,w39],[w259,w79,w0,w8,w3,w39],[w260,w79,w0,w8,w3,w39],[w245,w79,w7,w0,w3,w39],[w242,w79,w7,w0,w3,w39],[w246,w79,w7,w0,w8,w39],[w241,w79,w7,w0,w8,w39],[w74,w175,w0,w8,w29,w39],[w79,w175,w0,w8,w3,w39],[w0,w181,w3,w261,w29,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_l_5_0 : LevelN true s45_T 5 s45_d_5_0 := levelStep_fast (nl := 12) (nx := s45_x_4) (decHints s45_P 157 [5485301056822514225,6926642193945878604,476055247544661440,13178441831584678173,3713389395344208177,7063369690444415771,845188823366316576,6967843783730905147,13477789351706796736,17955570493558038572,16198105359372578852,13623283786489381494,16212312605872812755,11867826916888212036]) s45_cfg s45_l_4 s45_n_4 rfl (by decide +kernel)
def s45_d_5_1 : List (List Nat) := [[w0,w181,w262,w3,w29,w39],[w79,w74,w0,w181,w8,w3],[w8,w220,w263,w29,w39],[w0,w8,w3,w264,w39],[w74,w0,w265,w8,w29,w39],[w79,w0,w265,w8,w3,w39],[w79,w8,w93,w3,w266,w39],[w79,w0,w8,w3,w261,w39],[w79,w0,w8,w262,w3,w39],[w79,w0,w8,w267,w3,w39],[w79,w0,w8,w268,w3,w39],[w242,w79,w0,w8,w3,w269],[w241,w242,w0,w8,w3,w39],[w246,w79,w270,w8,w3,w39],[w79,w0,w8,w271,w3,w39],[w79,w0,w8,w272,w3,w39]]
set_option maxHeartbeats 0 in
theorem s45_l_5_1 : LevelN true s45_T 5 s45_d_5_1 := levelStep_fast (nl := 12) (nx := s45_x_4) (decHints s45_P 24 [12903162591326285991,15788349275762596641,49904]) s45_cfg s45_l_4 s45_n_4 rfl (by decide +kernel)
def s45_d_5 : List (List Nat) := (s45_d_5_0 ++ s45_d_5_1)
theorem s45_l_5 : LevelN true s45_T 5 s45_d_5 := (LevelN_append s45_l_5_0 s45_l_5_1)
def s45_x_5 := toC16 s45_d_5
set_option maxHeartbeats 0 in
theorem s45_n_5 : 80 = s45_d_5.length := by decide +kernel
def s45_d_6_0 : List (List Nat) := [[w42,w0,w8,w3,w29,w39],[w0,w8,w11,w3,w29,w39],[w0,w8,w273,w3,w29,w39],[w165,w0,w8,w3,w29,w39],[w167,w0,w6,w8,w3,w29,w39],[w7,w167,w0,w8,w3,w29,w39],[w79,w167,w0,w8,w3],[w0,w8,w274,w3,w29,w39],[w0,w8,w169,w3,w29,w39],[w159,w0,w6,w8,w3,w29,w39],[w159,w7,w0,w8,w3,w29,w39],[w159,w79,w0,w8,w3],[w0,w8,w3,w173,w39],[w226,w0,w8,w3,w29,w39],[w250,w0,w6,w3,w29,w39],[w79,w0,w6,w8,w3,w39],[w0,w8,w93,w26,w29,w39],[w0,w8,w3,w252,w29,w39],[w79,w0,w8,w3,w26,w39],[w0,w8,w3,w254,w29,w39],[w79,w22,w0,w8,w3,w39],[w7,w236,w8,w3,w29,w39],[w7,w62,w0,w8,w3,w29,w39],[w7,w62,w8,w3,w29,w39],[w62,w8,w3,w29,w39],[w256,w0,w8,w3,w29,w39],[w7,w0,w8,w3,w29,w39,w237],[w7,w0,w8,w239,w3,w29,w39],[w0,w8,w239,w3,w29,w39],[w7,w0,w181,w3,w29,w39],[w7,w250,w0,w3,w29,w39],[w7,w0,w8,w93,w29,w39],[w74,w7,w0,w8,w29,w39],[w79,w7,w0,w8,w3,w39],[w275,w8,w3,w29,w39],[w175,w0,w8,w3,w29,w39],[w0,w181,w8,w93,w3,w29,w39],[w74,w0,w181,w8,w3,w29,w39],[w79,w0,w181,w8,w3,w39],[w0,w8,w276,w3,w29,w39],[w277,w0,w8,w3,w39],[w0,w8,w278,w29,w39],[w0,w8,w220,w3,w29,w39],[w0,w8,w220,w29,w39],[w0,w8,w3,w229,w39],[w0,w265,w8,w3,w29,w39],[w74,w250,w0,w8,w3,w29,w39],[w79,w250,w0,w8,w3,w39],[w8,w93,w3,w266,w29,w39],[w279,w8,w93,w3,w29,w39],[w279,w8,w3,w29,w39],[w0,w8,w3,w261,w29,w39],[w79,w0,w8,w93,w3,w39],[w0,w280,w3,w29,w39],[w281,w0,w8,w3,w29,w39],[w281,w0,w3,w29,w39],[w108,w0,w8,w3,w39],[w0,w8,w282,w3,w29,w39],[w0,w8,w3,w177,w39],[w0,w8,w262,w3,w29,w39],[w79,w74,w0,w8,w3,w39],[w245,w79,w0,w8,w3,w39],[w242,w79,w0,w8,w3,w39],[w246,w79,w0,w8,w3,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_l_6_0 : LevelN true s45_T 6 s45_d_6_0 := levelStep_fast (nl := 80) (nx := s45_x_5) (decHints s45_P 1292 [222841320640798736,11385504499982401870,16154828655061955809,1377556184832020495,1707145862999711023,1229397898824859139,79939759631548707,1009982811163808006,2296912452765533371,4888474695348416,85006946226221537,704496893878615568,14393589857554645777,442708620518366986,424469547756588043,14246498333817495648,14077227901348155704,3823926748708070132,3607967219795964209,217967992845331805,13776259622741475632,1239428316122921921,220962198411640091,17619358070171770384,6944606846397958163,14990398634385480989,2585347736476328583,779236400185737745,2522579707665459062,4752176246070387250,13093655174845703154,224944483522896517,72356730961420320,5905393193157992929,13618900838669222706,14042505874000468827,3320192913531563030,7358719549115592044,16240174917431136432,1202867851112420530,5404584624032402222,5410144632321212687,16173747099374846222,3589635951196988954,7717482066208427937,8213953563603181793,434913001424204048,16229463496329330950,1143580818222812833,13045612761041977840,14318826776383599155,1157671476701896957,15195491561389297665,1093601688668254482,4800471541747973,1428164712714546961,2464087213544848673,13902614386155941905,17730429905376783375,17437409793832907888,76295550458275855,10516151978806510112,2921898529149549087,15998492233925070632,4567761757290058579,17357155607117357110,17370435515513385218,2380450401367371538,1888503425921913363,3395979303747535601,9081087399076957765,9286476273484493352,4692192595154064112,18302985213590495281,16366963983732826368,6775131140130020865,4692191246500775649,1377565888067788849,647958781155611700,16155611559444566867,3399672365583372392,17370858756674520310,1952380132752560482,2370023768320004371,16179251080017608932,3315741201060133074,1153204567697102065,17469066790042191,18302943352954396913,2162186255762317568,8282930467538235761,150640871460573999,163293164696186640,14738662574751563534,2584505564063132829,2152775748291781411,81383520097997358,15997368815518224926,1144017856478974497,1377556133004189216,4747078772191256596,511123515623997761,3530841087087089153,2469146045842497825,16149917245586464804,324505602606108450,10038280045837422184,5456726139081083060,1100011219584340472,2182271428441993767,2252589331232607295,17358813533764379122,16304305049582436596,5530156394963280448,1156707359]) s45_cfg s45_l_5 s45_n_5 rfl (by decide +kernel)
def s45_d_6_1 : List (List Nat) := [[w241,w79,w0,w8,w3,w39]]
set_option maxHeartbeats 0 in
theorem s45_l_6_1 : LevelN true s45_T 6 s45_d_6_1 := levelStep_fast (nl := 80) (nx := s45_x_5) (decHints s45_P 29 [4675442393930162242,3111721415901181163,17851950171]) s45_cfg s45_l_5 s45_n_5 rfl (by decide +kernel)
def s45_d_6 : List (List Nat) := (s45_d_6_0 ++ s45_d_6_1)
theorem s45_l_6 : LevelN true s45_T 6 s45_d_6 := (LevelN_append s45_l_6_0 s45_l_6_1)
def s45_x_6 := toC16 s45_d_6
set_option maxHeartbeats 0 in
theorem s45_n_6 : 65 = s45_d_6.length := by decide +kernel
def s45_d_7 : List (List Nat) := [[w9,w0,w8,w3,w29,w39],[w23,w0,w8,w3,w29,w39],[w24,w0,w8,w3,w29,w39],[w167,w0,w8,w3,w29,w39],[w159,w0,w8,w3,w29,w39],[w0,w6,w8,w3,w29,w39],[w0,w8,w3,w26,w29,w39],[w22,w0,w8,w3,w29,w39],[w7,w0,w8,w3,w29,w39],[w0,w181,w8,w3,w29,w39],[w0,w8,w3,w29,w39,w283],[w228,w0,w8,w3,w29,w39],[w250,w0,w8,w3,w29,w39],[w0,w8,w93,w3,w29,w39],[w0,w8,w3,w29,w39,w73],[w103,w0,w8,w3,w29,w39],[w74,w0,w8,w3,w29,w39],[w79,w0,w8,w3,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_l_7 : LevelN true s45_T 7 s45_d_7 := levelStep_fast (nl := 65) (nx := s45_x_6) (decHints s45_P 966 [1013222917852390112,194745876934090875,16155886579914863502,148063319647057715,13691521243354778638,16426285841504124421,8133639329960508929,197597692922037760,2386346999787151774,1011533173553577751,554189096545816069,17630316128498483726,338041834360737712,1009584636462567294,8881627102869327365,194464209990918624,136475195501052974,7422350019619054622,8291726642134606085,5571271698838307676,5877852073915929377,3824139172725457157,1304004509715214545,8489517350602805779,2747215633180661521,2652938081737500446,2387490685756707346,2454710363352100114,1169743903933337887,3608001370169283126,1242763768750027282,2387222757326791187,1374179739277800017,10163218621063639570,2422094507097330358,18073264788349211922,1202833007127302193,12332211142874172171,10458010488243215115,1810818622079979925,15648199858717511977,7161274263571681294,17334619471044674816,2256921704806756496,6019998937132053047,3841817116856276277,1135752562085199100,4702286906099044160,293878065912938766,649167067563581230,2243320770330362926,2252328206117838344,3834023571245637130,16155611452810675011,1304585037677987065,2633225588669357842,72144476932407525,5904467103194300555,4722886573775197460,1214916405619716097,3526321472016941168,146086612961727503,15067585650501964062,72335902301278486,2390899793882456334,14123546877347504161,4541086402074836494,2323337403249405444,17303639628026225632,16933623525438906451,2296996467742556640,4702340615035297296,16285054058719489538,16969036593780421104,16149943585595224176,2233786454069030433,1089873446837435948,3671598027898905608,6944656593409819380,17113041266825759664,36292743391084815]) s45_cfg s45_l_6 s45_n_6 rfl (by decide +kernel)
def s45_x_7 := toC16 s45_d_7
theorem s45_n_7 : 18 = s45_d_7.length := rfl
def s45_d_8 : List (List Nat) := [[w0,w8,w3,w29,w39]]
set_option maxHeartbeats 0 in
theorem s45_l_8 : LevelN true s45_T 8 s45_d_8 := levelStep_fast (nl := 18) (nx := s45_x_7) (decHints s45_P 42 [12925097401022950395,3106405175590071186,11282576762957773739,13843946248671624411,1293598778537203160]) s45_cfg s45_l_7 s45_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 9 := lowSearch s45_B s45_l_8 (by decide +kernel)

def s46_T := 553951206791186352
def s46_R : List Nat := [0,1,2,3]
def s46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s46_s_0 : SliceProp true s46_R s46_T (52428,5,[0,2,3],false) := mkSlice (w := 2) s46_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_1 : SliceProp true s46_R s46_T (21845,4,[3,1,2],false) := mkSlice (w := 0) s46_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_2 : SliceProp true s46_R s46_T (43690,4,[2,1,3],false) := mkSlice (w := 1) s46_B s0_B s0_L (by decide +kernel)
def s46_Z : List SliceD := [(52428,5,[0,2,3],false),(21845,4,[3,1,2],false),(43690,4,[2,1,3],false)]
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := by
  intro s hs
  unfold s46_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_2
  exact absurd hs (by simp)
def s46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2),(1,0,3)]),(0,[(0,1,2),(2,0,3)]),(0,[(2,1,2),(3,1,2)]),(0,[(1,1,2),(3,0,3)]),(0,[(1,1,2),(0,0,3)]),(0,[(0,1,2)]),(1,[]),(2,[]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(0,[])]
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[4,5,7,8,9,10],[0,1,2,3,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := [16,32,128,256,512,1024]
def s46_QM : List Nat := [1,2,4,8,64,2048,4096,8192,16384,32768]
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 12 12 1023 6 10 1024 1127000493261825 1152921504606846975 s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := [[0,5,6,7,10,2,17,8,9,11,24,12,13,18,19,16],[25,14,15,20,1,3,4,21,22,23,26,27,28]]
def s46_d_3 : List (List Nat) := [[w46,w3,w71,w29],[w31,w46,w3,w29],[w284,w46,w3,w29],[w76,w46,w3,w29],[w33,w34,w0,w8],[w81,w0,w8,w3],[w81,w0,w8,w29],[w212,w123,w3,w29],[w32,w123,w3,w29],[w285,w123,w3,w29],[w286,w123,w3,w29],[w33,w81,w0,w8],[w34,w81,w0,w8]]
set_option maxHeartbeats 0 in
theorem s46_l_3 : LevelN true s46_T 3 s46_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 0 []) s46_cfg (LevelN_nil true s46_T 2) rfl rfl (by decide +kernel)
def s46_x_3 := toC16 s46_d_3
theorem s46_n_3 : 13 = s46_d_3.length := rfl
def s46_d_4 : List (List Nat) := [[w8,w37,w3,w71,w29],[w31,w8,w37,w3,w29],[w46,w0,w37,w3,w29],[w46,w0,w3,w29],[w33,w0,w8,w37,w29],[w34,w0,w8,w37,w3],[w0,w8,w37,w3,w38],[w0,w8,w37,w29,w38],[w212,w8,w3,w29,w38],[w32,w8,w3,w29,w38],[w0,w123,w3,w29,w38],[w0,w123,w3,w29],[w33,w0,w8,w3,w38],[w34,w0,w8,w29,w38],[w33,w34,w0,w8,w3],[w33,w34,w0,w8,w29],[w33,w34,w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_l_4 : LevelN true s46_T 4 s46_d_4 := levelStep_fast (nl := 13) (nx := s46_x_3) (decHints s46_P 38 [12803927373226029232,13491565311585224630,989860130162707387,5888050685189]) s46_cfg s46_l_3 s46_n_3 rfl (by decide +kernel)
def s46_x_4 := toC16 s46_d_4
theorem s46_n_4 : 17 = s46_d_4.length := rfl
def s46_d_5 : List (List Nat) := [[w0,w8,w37,w3,w29],[w0,w8,w3,w29,w38],[w33,w0,w8,w3,w29],[w34,w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s46_l_5 : LevelN true s46_T 5 s46_d_5 := levelStep_fast (nl := 17) (nx := s46_x_4) (decHints s46_P 89 [16213295225643938321,12948614632423536304,12987452389017666660,9636079408918040253,11622506439317301083,2536120382250071924,18112185231344369672,7180]) s46_cfg s46_l_4 s46_n_4 rfl (by decide +kernel)
def s46_x_5 := toC16 s46_d_5
theorem s46_n_5 : 4 = s46_d_5.length := rfl
def s46_d_6 : List (List Nat) := [[w0,w8,w3,w29]]
set_option maxHeartbeats 0 in
theorem s46_l_6 : LevelN true s46_T 6 s46_d_6 := levelStep_fast (nl := 4) (nx := s46_x_5) (decHints s46_P 26 [1815568790961983890,34739186029893913]) s46_cfg s46_l_5 s46_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 7 := lowSearch s46_B s46_l_6 (by decide +kernel)

def s47_T := 17885248847055498
def s47_R : List Nat := [0,1,2,3,4]
def s47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s47_s_0 : SliceProp true s47_R s47_T (2857740885,7,[1,2,0,4],false) := mkEqSlice (src := 0) (dst := 3) s47_B s46_B s46_L (by decide +kernel)
def s47_Z : List SliceD := [(2857740885,7,[1,2,0,4],false)]
theorem s47_Z_ok : ∀ s ∈ s47_Z, SliceProp true s47_R s47_T s := by
  intro s hs
  unfold s47_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_0
  exact absurd hs (by simp)
def s47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s47_t : Tabs := (s47_C.map (mkCut true s47_Z),[],[[]],[1,3,7,9,11,15,16,17,18,19,20,21],[0,2,4,5,6,8,10,12,13,14,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s47_tp : TabsP true s47_R s47_T s47_t := mkTabsP (cutsGood s47_Z_ok (by decide +kernel)) (by decide +kernel)
def s47_PM : List Nat := [2,8,128,512,2048,32768,65536,131072,262144,524288,1048576,2097152]
def s47_QM : List Nat := [1,4,16,32,64,256,1024,4096,8192,16384,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s47_C16 := toC16 s47_t.cuts
def s47_K16 := toC16 (s47_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s47_cfg : DagCfg true s47_R s47_T s47_E s47_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s47_PM s47_QM s47_C16 s47_K16 := mkDagCfg s47_B s47_tp (by decide +kernel)
def s47_P : List (List Nat) := [[0]]
def s47_d_6 : List (List Nat) := [[w0,w8,w3,w29,w39]]
set_option maxHeartbeats 0 in
theorem s47_l_6 : LevelN true s47_T 6 s47_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s47_P 2 [118752]) s47_cfg (LevelN_nil true s47_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_L : LowN true s47_R s47_T 7 := lowSearch s47_B s47_l_6 (by decide +kernel)

def stop_T := 1517759392411959040
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,0,8),(4,1,17),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (47851476196393130,6,[4,2,5,1],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (17294086451893370880,4,[0,4,1],false) := mkSlice (w := 44) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (217020518463700992,4,[3,0,4],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (12297829379609722880,4,[3,2,1,4],false) := mkSlice (w := 33) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (6148914691236517205,6,[3,4,5,2,1],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (71776119077928960,5,[0,2,5,1],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (187647121162240,3,[3,2,1],false) := mkSlice (w := 33) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (868068828377776128,3,[3,0,5],false) := mkSlice (w := 18) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (52982716575792,3,[0,3,5],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (12297829381041378645,7,[3,0,4,2,1],false) := mkEqSlice (src := 0) (dst := 5) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689348814741910323,9,[3,2,4,0,5],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (217020518514230019,6,[3,0,4,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (16711680,3,[0,2,1],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (45036683478958240,4,[4,5,1],false) := mkSlice (w := 5) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (216176080698999552,4,[5,0,4],true) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1431633920,3,[3,2,1],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (14355442855575552,4,[2,0,4],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3472328296227680304,6,[3,4,0,5],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (281470681808895,6,[3,0,5,2,1],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (14714328930390887475,10,[4,0,5,1,2],false) := mkEqSlice (src := 1) (dst := 3) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (14355442858917939,7,[2,4,0,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18374966855153418495,9,[4,0,3,2,1],false) := mkEqSlice (src := 3) (dst := 5) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18446462598732840960,4,[3,2,1,0],false) := mkSlice (w := 48) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (18446744069414584320,7,[3,0,4,2,1],false) := mkSlice (w := 32) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (868082074056920076,6,[3,0,4,5],false) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14757226376558555955,9,[3,0,5,2,1],false) := mkEqSlice (src := 1) (dst := 4) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (11936128518282651045,9,[3,4,5,1,0],false) := mkEqSlice (src := 0) (dst := 2) stop_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (17361393124654452495,7,[3,0,5,1,2],false) := mkEqSlice (src := 2) (dst := 4) stop_B s47_B s47_L (by decide +kernel)
def stop_Z : List SliceD := [(47851476196393130,6,[4,2,5,1],false),(17294086451893370880,4,[0,4,1],false),(217020518463700992,4,[3,0,4],false),(12297829379609722880,4,[3,2,1,4],false),(6148914691236517205,6,[3,4,5,2,1],false),(71776119077928960,5,[0,2,5,1],false),(187647121162240,3,[3,2,1],false),(868068828377776128,3,[3,0,5],false),(52982716575792,3,[0,3,5],false),(12297829381041378645,7,[3,0,4,2,1],false),(3689348814741910323,9,[3,2,4,0,5],false),(217020518514230019,6,[3,0,4,5],false),(16711680,3,[0,2,1],false),(45036683478958240,4,[4,5,1],false),(216176080698999552,4,[5,0,4],true),(1431633920,3,[3,2,1],false),(14355442855575552,4,[2,0,4],false),(3472328296227680304,6,[3,4,0,5],false),(281470681808895,6,[3,0,5,2,1],false),(14714328930390887475,10,[4,0,5,1,2],false),(14355442858917939,7,[2,4,0,5],false),(18374966855153418495,9,[4,0,3,2,1],false),(18446462598732840960,4,[3,2,1,0],false),(18446744069414584320,7,[3,0,4,2,1],false),(868082074056920076,6,[3,0,4,5],false),(14757226376558555955,9,[3,0,5,2,1],false),(11936128518282651045,9,[3,4,5,1,0],false),(17361393124654452495,7,[3,0,5,1,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(3,0,2)]),(3,[]),(4,[(3,4,3)]),(0,[(3,3,1),(0,1,0)]),(4,[(3,1,2)]),(5,[(0,0,2)]),(6,[]),(7,[]),(0,[(3,3,1)]),(8,[]),(9,[(3,4,3)]),(10,[(0,3,2),(0,3,4),(1,2,4),(3,5,7)]),(11,[(0,1,2),(3,4,0)]),(10,[(0,3,2),(1,1,0),(3,5,6),(1,0,4)]),(10,[(0,3,2),(1,1,0),(1,0,4),(3,5,7)]),(10,[(2,3,2),(3,5,4),(1,1,0),(1,0,4)]),(10,[(1,1,0),(3,2,4),(3,6,3),(3,7,5)]),(0,[(1,1,0),(0,4,2)]),(10,[(1,3,0),(0,3,4),(0,5,2)]),(10,[(0,3,2),(3,5,3),(3,6,4)]),(5,[]),(4,[]),(10,[(0,3,2),(1,5,1),(3,5,4)]),(12,[]),(0,[(1,0,1),(3,3,4)]),(13,[]),(10,[(0,3,2),(3,5,1),(3,5,0)]),(10,[(0,3,2),(3,5,1),(3,5,4)]),(14,[(3,1,0)]),(10,[(0,3,2),(3,5,1),(3,3,4)]),(11,[(0,1,2)]),(10,[(0,3,2),(1,5,0),(2,1,0)]),(10,[(0,3,2),(1,5,0),(3,5,4)]),(15,[]),(10,[(0,3,2),(1,5,0),(3,3,4)]),(10,[(0,3,2),(1,5,0),(2,1,6)]),(10,[(0,3,2),(3,5,0),(3,5,4)]),(16,[]),(10,[(0,3,2),(3,5,4)]),(17,[]),(10,[(0,3,2),(0,5,4),(2,1,0)]),(10,[(0,3,2),(3,5,4),(1,1,0)]),(10,[(0,3,2),(3,5,4),(2,1,0)]),(10,[(0,3,2),(1,3,2),(3,5,6)]),(18,[]),(10,[(0,3,2),(1,3,2),(0,6,4)]),(10,[(0,3,2),(0,3,4),(1,6,2)]),(17,[(0,2,3)]),(10,[(0,3,2),(0,3,4),(1,1,0)]),(10,[(0,3,2),(0,3,4),(2,1,0)]),(10,[(0,3,2),(0,3,4),(1,2,4)]),(9,[]),(10,[(0,3,2),(0,3,4),(3,2,4)]),(10,[(0,3,2),(3,3,4),(1,6,5)]),(17,[(3,2,3)]),(5,[(3,3,1)]),(10,[(0,3,2),(1,1,0),(3,5,6)]),(19,[(0,1,0),(3,3,4)]),(10,[(0,3,2),(1,1,0),(1,0,4)]),(10,[(0,3,2),(1,0,4),(3,5,6)]),(10,[(0,3,2),(1,2,4),(3,5,6)]),(10,[(0,3,2),(3,2,4),(1,6,5)]),(20,[(0,0,1)]),(10,[(1,3,2),(0,2,4),(3,6,5)]),(10,[(1,3,2),(2,2,4),(3,6,5)]),(10,[(2,3,2),(3,5,4)]),(10,[(2,3,2),(3,5,4),(3,3,2)]),(21,[(2,1,0),(3,5,2),(3,4,3)]),(10,[(2,3,2),(3,5,4),(1,1,0)]),(22,[]),(10,[(2,3,2),(3,5,4),(2,1,0)]),(21,[(2,1,0),(3,5,2)]),(10,[(2,3,2),(3,5,4),(1,0,4)]),(19,[(2,1,0),(3,3,4)]),(10,[(2,3,2),(1,1,0),(1,0,4)]),(10,[(2,3,2),(1,0,4),(3,5,6)]),(10,[(3,3,2),(3,5,4)]),(11,[(3,1,2),(3,4,3)]),(21,[(3,1,0),(3,5,2)]),(10,[(3,3,2),(3,5,4),(1,2,4)]),(10,[(3,3,2),(3,5,4),(3,2,4)]),(10,[(3,3,2),(0,3,4),(1,5,6)]),(10,[(3,3,2),(0,3,4),(1,2,4)]),(10,[(3,3,2),(0,3,4),(3,2,4)]),(10,[(3,3,2),(1,2,4),(0,3,6)]),(10,[(0,3,4),(1,5,2),(3,2,4)]),(10,[(0,3,4),(1,5,2),(0,2,4)]),(10,[(0,3,4),(3,5,2),(3,2,4)]),(10,[(0,3,4),(3,5,2),(2,1,0)]),(10,[(0,3,4),(3,2,4)]),(17,[(0,2,3),(3,1,3)]),(10,[(0,3,4),(1,1,0),(3,2,4)]),(10,[(0,3,4),(2,1,0),(3,2,4)]),(10,[(0,3,4),(1,2,4),(3,5,6)]),(10,[(0,3,4),(3,2,4),(1,6,3)]),(10,[(0,3,4),(3,2,4),(3,6,3)]),(10,[(2,3,4),(3,2,4),(1,5,6)]),(10,[(3,3,4),(1,5,2),(0,2,4)]),(10,[(3,3,4),(3,5,2),(3,2,4)]),(10,[(3,3,4),(0,2,4),(2,3,6)]),(10,[(3,3,4),(3,2,4),(3,6,3)]),(14,[]),(10,[(1,1,0),(1,0,4),(3,2,6)]),(10,[(1,1,0),(0,2,4),(2,3,6)]),(19,[(3,3,4),(0,0,2)]),(10,[(1,1,0),(3,2,4),(3,6,3)]),(19,[(3,3,4),(3,0,2)]),(10,[(2,1,0),(0,2,4),(2,3,6)]),(10,[(2,1,0),(3,2,4),(3,6,3)]),(11,[(3,1,2)]),(10,[(0,2,4),(2,3,5),(3,5,4)]),(10,[(0,2,4),(2,3,5),(1,2,4)]),(10,[(0,2,4),(1,2,4),(3,5,6)]),(10,[(2,2,4),(3,5,3),(3,2,4)]),(11,[]),(10,[(0,2,4)]),(10,[(1,3,1),(3,2,4)]),(23,[]),(21,[(3,4,3)]),(19,[(0,1,0),(1,5,3)]),(10,[(1,3,0),(0,5,2)]),(21,[(3,0,2)]),(10,[(1,3,0),(2,5,2)]),(21,[(0,0,2)]),(10,[(1,3,0),(2,5,4)]),(10,[(1,3,0),(0,2,4)]),(10,[(2,3,0),(0,3,4)]),(0,[(0,0,2)]),(10,[(2,3,0),(0,2,4)]),(10,[(2,3,0),(3,2,4)]),(10,[(0,3,2),(3,5,3)]),(10,[(0,3,2),(1,5,1)]),(10,[(0,3,2),(3,5,1)]),(10,[(0,3,2),(1,5,0)]),(10,[(0,3,2),(3,5,0)]),(10,[(0,3,2),(0,5,4)]),(24,[]),(10,[(0,3,2),(1,5,4)]),(10,[(0,3,2),(1,3,2)]),(10,[(0,3,2),(0,3,4)]),(10,[(0,3,2),(3,3,4)]),(20,[]),(21,[(0,1,0),(3,4,3)]),(10,[(0,3,2),(1,1,0)]),(10,[(0,3,2),(2,1,0)]),(20,[(0,0,3)]),(21,[(0,1,0)]),(10,[(0,3,2),(1,0,2)]),(10,[(0,3,2),(1,0,4)]),(10,[(0,3,2),(1,2,4)]),(10,[(0,3,2),(3,2,4)]),(17,[(1,2,1)]),(21,[(1,1,0)]),(10,[(1,3,2),(0,2,4)]),(10,[(1,3,2),(2,2,4)]),(10,[(1,3,2),(0,5,4)]),(10,[(2,3,2),(0,5,4)]),(10,[(2,3,2),(1,5,4)]),(10,[(2,3,2),(3,3,2)]),(17,[(2,2,1)]),(21,[(2,1,0),(3,4,3)]),(10,[(2,3,2),(1,1,0)]),(10,[(2,3,2),(2,1,0)]),(25,[(2,1,4)]),(21,[(2,1,0)]),(10,[(2,3,2),(1,0,4)]),(10,[(2,3,2),(0,2,4)]),(10,[(2,3,2),(2,2,4)]),(10,[(3,3,2),(1,5,4)]),(10,[(3,3,2),(0,3,4)]),(21,[(3,1,0)]),(10,[(3,3,2),(1,2,4)]),(10,[(3,3,2),(3,2,4)]),(10,[(0,3,4),(1,5,2)]),(10,[(0,3,4),(3,5,2)]),(10,[(0,3,4),(1,1,0)]),(21,[(0,1,2)]),(10,[(0,3,4),(2,1,0)]),(25,[(0,1,2)]),(10,[(0,3,4),(1,0,2)]),(10,[(0,3,4),(0,2,4)]),(10,[(0,3,4),(1,2,4)]),(26,[(0,4,2),(3,1,2)]),(10,[(1,3,4),(0,2,5)]),(10,[(1,3,4),(3,2,5)]),(10,[(2,3,4),(1,5,2)]),(10,[(2,3,4),(3,5,2)]),(10,[(0,3,4)]),(10,[(2,3,4),(3,2,4)]),(10,[(3,3,4),(1,5,2)]),(10,[(3,3,4),(3,5,2)]),(21,[(3,1,2)]),(10,[(3,3,4),(0,2,4)]),(10,[(3,3,4),(3,2,4)]),(20,[(0,1,3)]),(17,[(3,1,3)]),(10,[(1,1,0),(3,2,4)]),(10,[(2,1,0),(3,2,4)]),(27,[]),(25,[(2,2,4)]),(10,[(1,0,2),(0,3,5)]),(10,[(3,0,2),(3,5,3)]),(10,[(3,0,2),(3,2,4)]),(10,[(1,0,4),(0,3,5)]),(10,[(1,0,4),(3,2,5)]),(10,[(0,2,4),(1,3,5)]),(10,[(0,2,4),(2,3,5)]),(10,[(0,2,4),(3,5,4)]),(10,[(0,2,4),(1,2,4)]),(10,[(1,2,4),(0,3,5)]),(10,[(1,2,4),(3,3,5)]),(10,[(2,2,4),(3,5,3)]),(10,[(2,2,4),(3,2,4)]),(10,[(3,2,4),(1,5,3)]),(10,[(3,2,4),(3,5,3)]),(21,[]),(19,[(3,0,1)]),(10,[(0,3,2)]),(10,[(1,3,2)]),(10,[(2,3,2)]),(10,[(3,3,2)]),(26,[(0,4,2)]),(10,[(1,3,4)]),(10,[(2,3,4)]),(26,[(3,4,2)]),(10,[(3,3,4)]),(26,[]),(19,[(3,3,4)]),(25,[]),(26,[(0,1,2)]),(19,[(3,0,2)]),(10,[(1,2,4)]),(10,[(2,2,4)]),(10,[(3,2,4)]),(26,[(3,1,2)]),(10,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[8,9,10,11,12,13,17,19,20,21,24,25,26,27,28,29,37,41,43,45,52,56,58,60],[0,1,2,3,4,5,6,7,14,15,16,18,22,23,30,31,32,33,34,35,36,38,39,40,42,44,46,47,48,49,50,51,53,54,55,57,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [256,512,1024,2048,4096,8192,131072,524288,1048576,2097152,16777216,33554432,67108864,134217728,268435456,536870912,137438953472,2199023255552,8796093022208,35184372088832,4503599627370496,72057594037927936,288230376151711744,1152921504606846976]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,16384,32768,65536,262144,4194304,8388608,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,274877906944,549755813888,1099511627776,4398046511104,17592186044416,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,9007199254740992,18014398509481984,36028797018963968,144115188075855872,576460752303423488,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 239 239 1099511627775 24 40 1099511627776 (ofL [1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0,2,9,12,10,5,4,8,23,3,24,28,42,26,11],[6,117,47,120,36,7,41,104,40,144,118,92,139,33,65,68],[79,22,31,72,50,197,54,25,218,122,263,121,190,239,254,266],[220,253,58,261,80,273,284,285,15,241,34,243,244,250,55,260],[262,264,292,102,293,295,296,143,229,238,242,247,251,49,252,256],[259,267,272,274,277,278,279,280,281,98,289,290,291,294,107,112],[126,136,363,236,245,246,255,257,60,269,275,276,286,287,288,297],[298,299,124,141,304,425,438,439,441,442,222,13,21,240,249,57],[258,268,270,271,109,130,308,148,332,342,343,344,345,348,369,370],[371,372,373,376,179,421,422,209,212,217,221,223,228,32,76,283],[265,282,142,301,302,303,305,309,310,311,313,314,316,317,319,320],[321,322,324,325,326,328,329,338,339,340,341,349,350,352,353,359],[360,362,366,367,375,380,381,385,386,387,388,389,390,393,394,403],[405,406,415,427,194,428,430,431,440,443,445,450,234,235,48,84],[248,123,125,127,138,149,312,315,151,318,323,327,330,333,334,335],[336,337,162,346,351,355,356,358,361,364,365,368,374,377,176,378],[379,177,382,383,384,391,392,395,396,397,399]]
def stop_d_5 : List (List Nat) := [[w7,w287,w288,w3,w29,w39]]
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 1 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w289,w288,w8,w3,w290,w29],[w288,w8,w3,w29,w291,w39],[w7,w167,w3,w29,w39,w292,w293],[w294,w295,w0,w3,w29,w39,w293],[w7,w295,w0,w3,w166,w39,w293],[w7,w296,w167,w3,w166,w39,w293],[w7,w167,w0,w297,w166,w39,w293],[w289,w288,w8,w3,w166,w39],[w7,w298,w295,w0,w3,w39,w293],[w7,w295,w0,w3,w29,w39,w293],[w299,w295,w0,w3,w29,w39,w293],[w7,w300,w3,w29,w39,w293],[w7,w167,w3,w29,w39,w301,w293],[w7,w167,w3,w29,w302,w293],[w7,w167,w288,w3,w29,w39,w303],[w289,w7,w167,w288,w3,w29,w39],[w299,w167,w288,w3,w29,w39,w293],[w287,w288,w8,w3,w29,w39],[w7,w167,w3,w29,w39,w304,w293],[w7,w305,w0,w3,w29,w39,w293],[w7,w287,w0,w3,w29,w39,w293],[w7,w0,w306,w3,w29,w39,w293],[w307,w0,w8,w3,w39,w293,w308],[w305,w0,w8,w3,w38,w39,w293],[w309,w7,w0,w3,w29,w39,w293],[w7,w0,w3,w29,w39,w310,w293],[w7,w0,w3,w29,w39,w292,w293],[w7,w180,w3,w29,w39,w292,w293],[w7,w0,w3,w29,w39,w292,w308],[w299,w0,w3,w29,w39,w292,w293],[w0,w8,w3,w38,w39,w292,w308],[w0,w8,w3,w29,w311,w39,w292],[w7,w0,w3,w29,w39,w312,w293],[w7,w0,w313,w3,w29,w39,w303],[w289,w7,w0,w313,w3,w29,w39],[w7,w288,w3,w29,w39,w314,w293],[w7,w180,w288,w3,w29,w39,w303],[w289,w7,w180,w288,w3,w29,w39],[w7,w180,w315,w3,w29,w39,w293],[w289,w7,w288,w0,w3,w29,w302],[w7,w0,w3,w29,w316,w302,w293],[w289,w7,w317,w288,w0,w3,w29],[w289,w7,w317,w0,w3,w29,w293],[w289,w7,w288,w0,w3,w29,w39],[w7,w318,w288,w0,w3,w29,w39],[w289,w7,w288,w319,w3,w29,w39],[w289,w7,w320,w288,w3,w29,w39],[w289,w299,w288,w0,w3,w29,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 1) (nx := stop_x_5) (decHints stop_P 82 [8579818948157046801,12321881659082318304,4993100356687233195,1008893371307943254,458010227438481685,75995862962995920,17663414562412617693,6558631033505340164,1456]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w289,w321,w0,w8,w3,w29],[w289,w322,w7,w0,w3,w29,w39],[w7,w0,w3,w29,w316,w323,w293],[w289,w7,w324,w0,w3,w29,w293],[w325,w7,w296,w3,w29,w39,w293],[w7,w296,w320,w3,w29,w39,w293],[w325,w289,w7,w0,w3,w29,w39],[w325,w7,w0,w3,w29,w39,w303],[w326,w7,w0,w3,w29,w39],[w289,w7,w327,w0,w3,w29,w39],[w325,w299,w0,w3,w29,w39,w293],[w328,w0,w8,w3,w29,w39,w293],[w299,w320,w0,w3,w29,w39,w293]]
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 1) (nx := stop_x_5) (decHints stop_P 7 [53935933218936]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 61 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w8,w3,w29,w39,w329,w293],[w330,w0,w8,w3,w29,w39,w293],[w288,w8,w3,w290,w29,w39,w293],[w289,w288,w8,w3,w25,w29,w39],[w16,w0,w3,w29,w316,w39,w293],[w289,w16,w0,w3,w29,w39,w293],[w0,w8,w3,w331,w39,w293],[w332,w0,w8,w3,w29,w39,w293],[w289,w0,w8,w3,w290,w29,w293],[w0,w8,w3,w29,w39,w333,w293],[w334,w0,w8,w3,w29,w316,w293],[w289,w0,w8,w3,w335,w29,w39],[w336,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w337,w29,w39,w293],[w288,w8,w3,w29,w338,w39,w293],[w289,w288,w8,w3,w29,w36,w39],[w7,w0,w3,w29,w338,w39,w293],[w161,w7,w0,w3,w29,w39,w293],[w339,w7,w0,w3,w29,w39],[w0,w8,w3,w166,w39,w293],[w340,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w291,w39,w293],[w289,w151,w288,w8,w3,w29,w39],[w167,w8,w3,w29,w39,w292,w293],[w159,w7,w167,w3,w29,w39,w293],[w295,w0,w8,w3,w341,w29,w39,w293],[w294,w167,w0,w3,w29,w39,w293],[w165,w298,w0,w8,w3,w39,w293],[w165,w295,w0,w8,w3,w29,w39,w293],[w165,w296,w167,w8,w3,w29,w39,w293],[w295,w0,w8,w3,w29,w166,w39,w293],[w7,w167,w0,w3,w29,w166,w39,w293],[w33,w167,w0,w8,w3,w166,w39,w293],[w295,w0,w8,w3,w166,w39,w293],[w296,w167,w8,w3,w166,w39,w293],[w7,w167,w0,w3,w166,w39,w293],[w167,w0,w8,w297,w3,w166,w39,w293],[w342,w167,w0,w8,w3,w166,w39,w293],[w288,w8,w3,w166,w39,w293],[w296,w8,w3,w166,w39,w293],[w7,w0,w3,w166,w39,w293],[w289,w0,w8,w3,w166,w39,w293],[w298,w295,w0,w8,w3,w39,w293],[w7,w298,w167,w0,w3,w39,w293],[w295,w0,w8,w3,w29,w39,w293],[w7,w343,w0,w3,w29,w39,w293],[w33,w343,w0,w8,w3,w29,w39,w293],[w7,w167,w0,w3,w29,w39,w293,w344]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 61) (nx := stop_x_6) (decHints stop_P 953 [145489857017417744,1164323578165330177,2306423556185186817,78655635320908579,8465200183312718,8575416714287721731,7017545226154489568,5989228050569567745,4504828156945235,1072153592574119427,4475980119751393761,80504399550588896,1225838959738749200,4205802197074645472,361173214512111840,5622884941248397630,16216900478604271633,1598218276595306800,1225260650396463713,16148248045012652288,1153220576568091937,222066169033982224,3521883147280056606,216213397472141696,16439300001217568887,16162203006626323296,7328964240026240176,647961674377092064,5430780271601517026,2166493215670881115,6773943658195728352,72077248432333078,11575198825929781265,226624602828218785,220677524437401886,63332838815043841,12370157427211895066,6047608841214767584,15444534061750653749,806146738565834078,1037312477241527500,16096111798255674948,7309077214604147472,2181450181529115406,7412155551265096038,14106958815616836,1328416814952031043,12710067492068855809,4598568851960153524,8949533027543880470,3721768794981405440,12686413710825141098,5912649484066688569,17510050195734280131,1037031073702171149,1080974644678976512,100366655746368608,1008192484903058433,1014263630292989538,1225258388476868576,12938278847692077280,5432994945447244723,7629131041356973643,3774322216360261195,13447801268182573113,16155502824229842698,15220817232023656976,2368799284528231485,453531384946033143,141541668204986598,2680381862539322550,12278519030821756930,5054765797960039372,1010603081974818404,121672761572898230,7904013118982980182,79063984]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w7,w295,w167,w0,w3,w29,w39,w293],[w7,w295,w0,w3,w29,w39,w293],[w295,w0,w8,w3,w29,w38,w39,w293],[w33,w295,w0,w8,w3,w29,w39,w293],[w300,w8,w3,w29,w39,w293],[w7,w167,w3,w29,w39,w164,w293],[w167,w8,w3,w29,w39,w301,w293],[w167,w8,w3,w29,w302,w293],[w7,w167,w288,w3,w29,w39,w293],[w167,w288,w8,w3,w29,w38,w39,w293],[w33,w167,w288,w8,w3,w29,w39,w293],[w167,w288,w8,w3,w29,w39,w303],[w289,w167,w288,w8,w3,w29,w39],[w167,w8,w3,w29,w39,w304,w293],[w7,w296,w167,w3,w29,w39,w293],[w7,w167,w0,w3,w29,w39,w114,w293],[w7,w167,w0,w3,w29,w39,w293,w308],[w7,w167,w0,w3,w29,w39,w293,w303],[w289,w7,w167,w0,w3,w29,w39,w293],[w307,w0,w8,w3,w29,w39,w293],[w299,w167,w0,w3,w29,w39,w293],[w167,w0,w8,w3,w38,w39,w293,w308],[w345,w167,w0,w8,w3,w29,w293],[w346,w0,w8,w3,w29,w39,w293],[w281,w167,w0,w3,w29,w39,w293],[w347,w0,w8,w3,w29,w39,w293],[w348,w167,w0,w3,w29,w39,w293],[w349,w167,w0,w8,w3,w29,w293],[w350,w0,w8,w3,w29,w39,w293],[w167,w0,w8,w3,w29,w311,w39,w293],[w167,w0,w351,w3,w29,w39,w293],[w305,w0,w8,w3,w29,w39,w293],[w287,w0,w8,w3,w29,w39,w293],[w0,w306,w8,w3,w29,w39,w293],[w7,w0,w3,w29,w316,w39,w164,w293],[w352,w7,w0,w3,w29,w39,w164,w293],[w7,w0,w3,w29,w39,w301,w293],[w0,w8,w3,w107,w39,w164,w293],[w353,w0,w8,w3,w29,w39,w293],[w354,w8,w3,w29,w39,w164,w293],[w0,w8,w3,w29,w39,w355,w293],[w309,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w39,w310,w293],[w159,w356,w0,w3,w29,w39,w293],[w0,w8,w3,w29,w39,w292,w293],[w357,w7,w0,w3,w29,w39,w293],[w159,w7,w0,w3,w29,w39,w293,w358],[w159,w7,w0,w3,w29,w39,w292,w293]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 61) (nx := stop_x_6) (decHints stop_P 1051 [2603333480617036640,410390679260024004,1172095220821898672,238634439103676475,4851312814337243907,1035301107865443859,16236378498923368975,4144294707336546353,17673732100406007931,3824106210507941152,10608530135560630497,6201887113069691361,4145013247357706422,2237816359347513611,10977369839967442307,9833473135357687173,7070407283059882359,453568397897130208,7858300924972717664,2446352759400816701,4266627605852265263,9286477270905386240,5984712396900369271,9358968945570943341,12299509736894499512,1045741373945985722,1279858132913438227,17632070207100178275,5408261366461388226,300709509676948315,349878577206920779,15012257827662943519,1234642869841809479,16624620379574594,5888691691020218596,6566250821947450452,313944978244701700,341481216070636272,9530405371258138765,4251469380128899457,2383008187504804923,13295752253576122369,2919566572755633075,4021481193636352,3630207218290821435,725080708256629285,2306462335530910816,3459739897054683187,38307090190791479,1014264580819586563,76562430651748963,1946332126980867600,4755840936114499590,4251413723588333060,3031386833905014043,76614045955793491,1104787294472182288,2473366875571501733,1016301687582757376,17513930108719237731,8612977061595919647,1153238173173839804,292154563234304001,1962149285118555151,16550828706296185410,411428845958209568,2177405988120122885,3472341292029194837,1234640653634437134,5828502549191262226,2316300624576592005,8102943331916906928,1234308622936641552,2743080301042794512,11534001220486177363,8325181142977274641,5940917456336785424,110074376816230914,3460506144101250576,1589261484354962998,167532940193719830,9804354612348663042,12683860595211391654,17099048853086954853,1632]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w180,w8,w3,w29,w39,w292,w293],[w7,w0,w3,w29,w39,w292,w293],[w0,w8,w3,w29,w38,w39,w292,w293],[w33,w0,w8,w3,w29,w39,w292,w293],[w0,w8,w359,w3,w29,w39,w292],[w360,w0,w8,w3,w29,w39,w292],[w0,w8,w3,w29,w39,w292,w308],[w159,w7,w180,w3,w29,w39,w293],[w159,w7,w0,w3,w29,w39,w293,w308],[w159,w7,w0,w3,w29,w316,w39,w293],[w352,w159,w7,w0,w3,w29,w39,w293],[w0,w8,w3,w29,w361,w39,w293],[w159,w299,w0,w3,w29,w39,w293],[w159,w0,w8,w3,w38,w39,w293,w308],[w159,w0,w8,w3,w29,w82,w293],[w159,w0,w8,w3,w107,w39,w293],[w0,w8,w3,w29,w39,w362,w293],[w159,w348,w0,w3,w29,w39,w293],[w159,w0,w8,w3,w29,w363,w293],[w364,w0,w8,w3,w29,w39,w293],[w159,w0,w8,w3,w29,w311,w39,w293],[w159,w0,w351,w3,w29,w39,w293],[w0,w8,w3,w29,w39,w312,w293],[w7,w0,w3,w29,w39,w365],[w7,w0,w313,w3,w29,w39,w293],[w0,w313,w8,w359,w3,w29,w39],[w360,w0,w313,w8,w3,w29,w39],[w0,w313,w8,w3,w29,w39,w303],[w289,w0,w313,w8,w3,w29,w39],[w366,w0,w313,w8,w3,w29,w39],[w367,w0,w313,w8,w3,w29,w39],[w7,w0,w313,w3,w29,w39],[w103,w0,w313,w8,w3,w29,w39],[w288,w8,w3,w29,w39,w314,w293],[w7,w180,w288,w3,w29,w39,w293],[w180,w288,w8,w3,w29,w39,w303],[w289,w180,w288,w8,w3,w29,w39],[w7,w180,w0,w3,w29,w39,w293,w303],[w289,w7,w180,w0,w3,w29,w39,w293],[w368,w0,w8,w3,w29,w39,w293],[w180,w354,w8,w3,w29,w39,w293],[w180,w315,w8,w3,w29,w39,w293],[w369,w288,w0,w3,w29,w39,w293],[w7,w288,w0,w3,w29,w39,w302,w293],[w289,w288,w0,w8,w3,w29,w302],[w7,w0,w3,w29,w39,w302,w293],[w0,w8,w3,w29,w316,w302,w293],[w7,w317,w288,w0,w3,w29,w39,w293]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 61) (nx := stop_x_6) (decHints stop_P 1019 [4122292625515344867,14324411611659448723,6944661533629883430,7057240696164458534,16097647767497097439,13852561251298101056,4674513418961763080,11821372556491773545,3892582325737785429,16395415257280220003,2284466262860891473,1045839050778539318,6146663305295383386,7358605078012054374,3558236215720824576,1157743014041465267,5417358662044812080,17295245727997042690,18315864099467974198,1225035302640669709,5908760451556252443,16380529926538912512,2680527029860917601,13793373640151072,8286713474866946650,2161977922274132023,3522155873626554487,1225260650933146406,5693394789075189920,4251488208814232663,3703456107817074917,3626106877531592214,11606638325586264578,5448794670110999010,14133457607789857627,13092064192142889397,12683739639261214132,12978038999891574885,12370621951078937781,8072438728464472753,12948261361971579348,4072117434165038579,5160296672826286455,1945616092371817399,9734274527569313819,16102417191777726951,1907979715675279952,11617097052922293153,3822984851561805594,13389453115559488173,4257324363091638083,12805779328456134971,8777770470382376817,3347151376700488564,15327356694530470324,5425530349168139593,13021512590125294683,13093289804373013685,2253405876804236353,12818470818348223191,8613891965558568117,4055633885890118788,17631344151256138819,11253953890634236033,7052779904415608651,3395251590973490358,8919230017523090431,18052574786648083959,8843413819338383681,17806963135020862967,13065494169432290624,5908847054712450309,8169537489369895463,8390682982241867520,7429532499906295079,12804042135497138295,8647036629455021937,1270269891555755894,2819946572609442015,1010885357583428064,729384154980093447,8841383695739434843,6125073581104658347,6558654355620647506,7351475871674422704,1004838569913309983,12704662826020183957,832970312452]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w289,w317,w288,w0,w8,w3,w29],[w7,w317,w0,w3,w29,w39,w293],[w33,w317,w0,w8,w3,w29,w39,w293],[w289,w317,w0,w8,w3,w29,w293],[w7,w288,w0,w3,w29,w316,w39,w293],[w7,w288,w0,w3,w29,w39,w303],[w289,w7,w288,w0,w3,w29,w39,w293],[w289,w7,w288,w0,w3,w29,w39],[w370,w0,w8,w3,w29,w39,w293],[w299,w288,w0,w3,w29,w39,w293],[w289,w288,w0,w8,w3,w29,w38,w39],[w289,w33,w288,w0,w8,w3,w29,w39],[w0,w8,w3,w371,w29,w39,w293],[w288,w0,w8,w3,w107,w39,w293],[w372,w288,w0,w8,w3,w29,w39],[w373,w0,w8,w3,w29,w39,w293],[w281,w288,w0,w3,w29,w39,w293],[w0,w374,w8,w3,w29,w39,w293],[w0,w375,w8,w3,w29,w39,w293],[w288,w0,w8,w3,w376,w29,w39],[w288,w0,w351,w3,w29,w39,w293],[w321,w0,w8,w3,w29,w39,w293],[w289,w288,w0,w8,w3,w29,w114],[w289,w79,w288,w0,w8,w3,w29],[w289,w288,w0,w8,w3,w29,w39],[w318,w288,w0,w8,w3,w29,w39],[w289,w288,w319,w8,w3,w29,w39],[w289,w320,w288,w8,w3,w29,w39],[w7,w0,w3,w29,w377,w39,w293],[w378,w7,w0,w3,w29,w39,w293],[w7,w0,w3,w29,w39,w379,w293],[w7,w0,w3,w29,w380,w39,w293],[w381,w289,w7,w0,w3,w29,w39],[w289,w322,w0,w8,w3,w29,w39],[w7,w0,w3,w29,w39,w323,w293],[w0,w8,w3,w29,w316,w323,w293],[w7,w324,w0,w3,w29,w39,w293],[w289,w324,w0,w8,w3,w29,w293],[w7,w296,w0,w3,w29,w316,w39,w293],[w289,w7,w296,w0,w3,w29,w39,w293],[w0,w8,w3,w382,w29,w39,w293],[w279,w296,w8,w3,w29,w39,w293],[w296,w0,w8,w3,w107,w39,w293],[w383,w0,w8,w3,w29,w39,w293],[w296,w384,w8,w3,w29,w39,w293],[w325,w296,w8,w3,w29,w39,w293],[w296,w320,w8,w3,w29,w39,w293],[w7,w178,w0,w3,w29,w39,w293]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 61) (nx := stop_x_6) (decHints stop_P 894 [13218067000858425203,13977573315082631034,2306412237068059202,5422338741959852123,1658363503538628171,31533104010842335,5433466642498449639,63626971404432822,1094213278884643854,6578457285365532080,5425620395132019894,411442567037310043,1094653233245523440,4403962716786475011,177083907082944575,72079002050760721,11262171456678687518,3316254979016153856,1436894962813025071,4553418846563743761,76368640276005633,72077591947650865,3882136001597935783,2534966998974259246,16285192248001437921,5909021925159338801,6230318215454759,11386318495605526017,1009848322308655236,2306654517791350843,9287002979951841281,168646601920745696,16145405945937133854,72113738120028208,16285192247449944080,12948658423814446593,2310632150618803715,99386024284521077,111053027787792400,17325358821758599450,1776846549857591331,12326821331766796401,12299858929809219601,8071542833397416719,1006327882147963451,11778902775223840518,12380783364375961719,12300140546624236318,4476622615093423019,2170822844124718518,13092562439539897782,6561289330454561973,6584792628426835382,296679032056341942,2441051445509489471,12817282589597020896,5765521449359182522,388634871839663397,12707752982432384262,1585351040266099461,9759317019505586993,10696465259438090,6609877294266713522,17428986708027962459,2262413148980991501,6582973708438035279,1022635014936811279,144414323976050146,2752576936685407776,3315462268596125710,1301890079046631651,16299057016612065536,3611888069400225923,1366859418524794371,6980331009575921722,7629321340641767671,111492525155680]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w7,w385,w0,w3,w29,w39,w293],[w7,w386,w0,w3,w29,w39,w293],[w7,w0,w3,w29,w387,w39,w293],[w388,w7,w0,w3,w29,w39,w293],[w7,w0,w3,w29,w316,w39,w389,w293],[w325,w7,w0,w3,w29,w316,w39,w293],[w325,w7,w0,w3,w29,w39,w293],[w289,w7,w0,w3,w29,w316,w39,w293],[w289,w7,w0,w3,w29,w316,w39],[w7,w0,w3,w29,w316,w39,w303],[w7,w315,w0,w3,w29,w39,w293],[w7,w315,w3,w29,w39,w293],[w7,w390,w3,w29,w39,w293],[w7,w327,w0,w3,w29,w39,w293],[w352,w289,w7,w0,w3,w29,w39],[w289,w7,w0,w319,w3,w29,w39,w293],[w289,w7,w320,w0,w3,w29,w39,w293],[w7,w320,w0,w3,w29,w39,w293],[w388,w0,w8,w3,w38,w39,w293],[w325,w0,w8,w3,w29,w38,w39,w293],[w299,w0,w3,w29,w316,w39,w293],[w391,w0,w8,w3,w29,w39,w293],[w320,w0,w8,w3,w29,w38,w39,w293],[w0,w8,w3,w29,w392,w39,w293],[w289,w299,w0,w3,w29,w39,w293],[w325,w33,w0,w8,w3,w29,w39,w293],[w33,w320,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w393,w29,w39,w293],[w394,w0,w8,w3,w107,w39,w293],[w395,w0,w8,w3,w107,w39,w293],[w289,w0,w8,w3,w107,w39,w293],[w281,w0,w3,w29,w316,w39,w293],[w396,w0,w8,w3,w29,w39,w293],[w354,w8,w3,w29,w39,w397,w293],[w398,w354,w8,w3,w29,w39,w293],[w0,w351,w3,w29,w316,w39,w293],[w289,w0,w351,w3,w29,w39,w293],[w325,w289,w0,w8,w3,w29,w39],[w325,w0,w8,w3,w29,w39,w303],[w399,w0,w3,w29,w316,w39,w293],[w326,w0,w8,w3,w29,w39],[w289,w327,w0,w8,w3,w29,w39],[w289,w400,w0,w3,w29,w39,w293]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 61) (nx := stop_x_6) (decHints stop_P 671 [339559327919202882,316774661392479806,6584792628913813086,6582962903639262646,13140170967672339974,2306518273678701669,17636102765149532166,1090699245627379584,4621221605837991433,7935441563966898735,2262330800150505696,135721524930944521,2170928399448954526,6581370802701262880,351851408958611531,17356950333500536462,2307262543318438064,312537326344887120,173074117264818893,12683925457799743008,148968441646114395,16084095923105915103,288293822474025568,6476276538587497797,76602229411697120,18042896753172156417,222389850322486797,1009088960010539534,17705254206929333763,16182823591200940180,1949602199695908944,16312936293864628064,10697217614615061,5621430425372075346,2175293458754969091,135704134893449696,4984925471102927742,620938865360630818,1153239348864428062,808154301324464129,121632533881639399,155182934130128391,8578802545482270496,12989212759990265788,2163308926945216945,12706871293802519381,3507084764446535171,10444253114913733299,17469708412756964251,10095735713409772322,2680237941724651012,2680266303038038018,1004927804296929282,3639612197647286327,13306870813390021088,1006742662200106506,4026251267559591751,962892673248]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4)))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 235 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w8,w3,w29,w155,w39,w293],[w0,w8,w3,w29,w39,w156,w293],[w401,w0,w8,w3,w29,w39,w293],[w402,w0,w8,w3,w29,w39,w293],[w24,w0,w8,w3,w29,w316,w39,w293],[w289,w24,w0,w8,w3,w29,w39,w293],[w288,w8,w3,w25,w29,w39,w293],[w16,w0,w3,w29,w39,w293],[w0,w8,w3,w290,w29,w39,w293],[w334,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w335,w29,w39,w293],[w0,w8,w3,w25,w29,w316,w39,w293],[w289,w0,w8,w3,w25,w29,w39,w293],[w288,w8,w3,w29,w36,w39,w293],[w7,w0,w3,w29,w36,w39,w293],[w0,w8,w3,w36,w39,w114,w293],[w0,w8,w3,w29,w338,w39,w293],[w161,w0,w8,w3,w29,w39,w293],[w339,w0,w8,w3,w29,w39],[w0,w8,w3,w29,w36,w316,w39,w293],[w289,w0,w8,w3,w29,w36,w39,w293],[w403,w0,w8,w3,w29,w39,w293],[w404,w0,w8,w3,w29,w39,w293],[w151,w288,w8,w3,w29,w39,w293],[w151,w7,w0,w3,w29,w39,w293],[w151,w0,w8,w3,w29,w316,w39,w293],[w289,w151,w0,w8,w3,w29,w39,w293],[w159,w167,w8,w3,w29,w39,w293],[w167,w0,w8,w3,w341,w29,w39,w293],[w165,w167,w0,w8,w3,w29,w39,w293],[w167,w0,w8,w3,w29,w166,w39,w293],[w167,w0,w8,w3,w166,w39,w293],[w0,w8,w3,w29,w166,w39,w293],[w0,w8,w3,w166,w39,w293],[w298,w167,w0,w8,w3,w39,w293],[w343,w0,w8,w3,w29,w39,w293],[w167,w0,w8,w3,w29,w39,w293,w344],[w295,w167,w0,w8,w3,w29,w39,w293],[w295,w0,w8,w3,w29,w39,w293],[w167,w8,w3,w29,w39,w164,w293],[w167,w288,w8,w3,w29,w39,w293],[w296,w167,w8,w3,w29,w39,w293],[w7,w167,w0,w3,w29,w39,w293],[w167,w0,w8,w3,w29,w38,w39,w293],[w33,w167,w0,w8,w3,w29,w39,w293],[w167,w0,w8,w3,w29,w39,w73,w293],[w103,w167,w0,w8,w3,w29,w39,w293],[w167,w0,w8,w359,w3,w29,w39,w293]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 235) (nx := stop_x_7) (decHints stop_P 3000 [2309801325128372193,16221416869887521504,16213257800288493825,3161686232224817410,835586514688352853,2355822965975738760,2892755379246801842,2789173581033722520,2342194111352154414,583225029041201233,156948836254913064,5917926804869584898,3539882431800783723,2315328556714963025,3508940874377744176,2531642063729668875,2789176385635148315,2531676255714944947,3612761159380587294,2387435674959745248,9090812860708298241,809252906074841568,63613474122543643,144711132507029024,157067092443660320,13380725076079542304,3602918361462414881,1157460624173785600,1955422215287755488,12696459206120581416,2306493924393411073,45599097224822862,11273075037760793266,3977488953812098059,227927102914039319,2221648310091972894,12817790940413300830,3326785854054073010,16153007444235201280,11520507944769642002,2534189595682021072,4847053942119613108,3594154132239493888,1814695223314220032,4026678706910507886,3112697493913272443,10992743745881383832,195067648192492000,1513283727027940176,3815531933148906270,3315298041092741120,2169011201900667179,1155470205583759328,148059424600285358,17311854216769180435,3738105565561373184,12898591984368812411,3314932097857040391,8578780227220741635,17307632508313542146,1011720035230548273,3380027845446146,10952756438262419205,220122987555254496,13033731812192505614,3882452527273440029,1648438486672428859,111191280586723374,270298833387994414,14662818220972311102,13093283853882406624,14844626197738816948,16159461785847717963,1072206408342962386,11038851818097542113,16247599519739502083,15032982012667489284,16263329487019843094,7706846104895898161,158155311344286516,1360310565270979136,12938304849428904734,9647044668192660999,2530462798962994994,5755973002890676449,9448011192989101904,12906776672832517001,16248991295570221068,10016534565247649970,14047290784502126768,152586577958085089,85902854374678786,580387142919782942,16146267643712647503,1521988044749733937,10019951920602612496,3553235764896608480,76720077391650873,11592441568938623761,12024698975102947488,626247136771604528,2369116665003707907,16239418276672706016,235367924007821582,80508308842209566,1159078910932749825,2167322157742678046,6779571233829705861,1165887487159964128,16221403689710063726,16144860088230863104,108331836557172243,10173077272802746654,13692262289984762080,7328964483537231947,16198177698171716544,10439309144421172410,1009258314059523312,1591463083195826481,16184666266080362976,11592425834574516241,1007013124970191377,79408933580032328,723476460811714704,1216134492038236734,2168062340463212062,6216733672170808214,17669369622213036945,9813701065699579917,3698449464446759747,812961550525011988,4909174284107407844,6985084001758953696,4733477701851418854,8006920414924639732,12773353251883857509,7358395881609904953,6143810122315541569,8954294355504801106,7057739730961253579,16088094753854655334,859073831429752704,16213346655074782076,1202909571915448501,17648552846267053615,7008379663807365474,4157351987195877809,13180981360020122035,16270168860952821056,1591584806913903460,1204285250798491158,1028561563287620449,3761705681056188447,12917506822804535731,4157730313796272953,16230412172981690654,10938314270656495872,16145687242388408249,63332836142285085,1202755348816003297,1202754739112050955,7133660161727078155,18436804556695259904,2163468352297368930,2162027417354154107,18311285001848553595,822330103323564291,4662944428947738100,17513212191717777741,17590515546440982993,3761705698168444941,7053555356492118451,13122533772856003339,7111196191520590656,936942998471707456,808308941267864326,3906369333256140475,5463117702173701686,12948750752691210671,12917225001265188163,3709615047425340339,2306445301301523323,807964969318539315,807959866358247430,14415443176666641974,1374780052930249023,10822206418576290715,1388001736492716337,4301187671686977971,18315922401908552652,7136858141793858417,18136946448048300211,3224774257893499683,4252281721580665779,223519734651527728,11581582177329157011,808971427778849291,13417344503157341386,4265977833403428043,4265950856118006266,12915096279636917043,1248415478149788471,17662608866924618107,4078064306916222339,9778192292354580859,3574979882995553176,13142033200287560600,6968770020619366576,10515917272062648331,3485798438376878342,3897356636443260427,2237744428353779979,11598861556991882994,4265950853734561521,12948715617404402483,3536191784339323699,1253112531358268177,17513142264058880479,1607506897830081472,3472331723241364177,9726665904317592175,1419535152437735905,16229622011523216158,13126693577531203125,5416780024918598836,7165223039339250148,9365041135329763394,13741808952130580976,17455677283145441508,1030027673896007219,5449626352376112911,2181063507473527990,5423663738916095020,17623698155276384879,90388661094454454,17600073941919228385,811195421066076957,2958289093230937313,1284354808450650340,5166545442921782804,1947248508578590478,12978829550451605518,3687385498769244865,9579473075981915419,1517997779431186689,12804737453452432447,9367524974077744145,21795749079813636,16445803430322669883,1216890328470932403,1592882575099316500,3716667696720503905,14628960426693830788,5231093351329339456,6166716741964806971,3170639732428645714,13380441450234249442,1601874346318218483,4811035426986203926,14605080076185964076,302601283459683010]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w167,w0,w8,w3,w29,w39,w293,w405],[w360,w167,w0,w8,w3,w29,w39,w293],[w406,w167,w0,w8,w3,w29,w39,w293],[w167,w0,w8,w3,w29,w39,w114,w293],[w167,w0,w8,w3,w29,w39,w293,w308],[w167,w0,w8,w3,w29,w39,w293,w303],[w289,w167,w0,w8,w3,w29,w39,w293],[w7,w0,w3,w29,w39,w164,w293],[w0,w8,w93,w3,w29,w39,w164,w293],[w0,w8,w359,w3,w29,w39,w164,w293],[w360,w0,w8,w3,w29,w39,w164,w293],[w0,w8,w3,w29,w316,w39,w164,w293],[w352,w0,w8,w3,w29,w39,w164,w293],[w0,w8,w3,w29,w39,w301,w293],[w159,w0,w8,w3,w407,w29,w39,w293],[w159,w0,w8,w169,w3,w29,w39,w293],[w0,w8,w3,w29,w170,w39,w293],[w357,w0,w8,w3,w29,w39,w293],[w159,w0,w8,w3,w29,w39,w293,w358],[w159,w0,w8,w3,w29,w39,w292,w293],[w0,w8,w3,w29,w39,w292,w293],[w159,w180,w8,w3,w29,w39,w293],[w159,w7,w0,w3,w29,w39,w293],[w159,w0,w8,w3,w29,w38,w39,w293],[w159,w33,w0,w8,w3,w29,w39,w293],[w159,w0,w8,w93,w3,w29,w39,w293],[w159,w74,w0,w8,w3,w29,w39,w293],[w159,w0,w8,w359,w3,w29,w39,w293],[w159,w0,w8,w3,w29,w39,w293,w405],[w360,w159,w0,w8,w3,w29,w39,w293],[w159,w406,w0,w8,w3,w29,w39,w293],[w159,w0,w8,w3,w29,w39,w293,w308],[w159,w0,w8,w3,w29,w316,w39,w293],[w352,w159,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w39,w365],[w0,w313,w8,w3,w29,w39,w293],[w0,w313,w8,w3,w29,w39],[w180,w288,w8,w3,w29,w39,w293],[w7,w180,w0,w3,w29,w39,w293],[w103,w180,w0,w8,w3,w29,w39,w293],[w180,w0,w8,w359,w3,w29,w39,w293],[w360,w180,w0,w8,w3,w29,w39,w293],[w180,w0,w8,w3,w29,w39,w293,w303],[w289,w180,w0,w8,w3,w29,w39,w293],[w288,w0,w8,w3,w408,w29,w39,w293],[w409,w288,w0,w8,w3,w29,w39,w293],[w288,w0,w8,w3,w29,w410,w39,w293],[w288,w0,w8,w3,w29,w39,w302,w293]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 235) (nx := stop_x_7) (decHints stop_P 3040 [3684561184614466099,3904624687020978400,3709751351654220555,4847020084447896375,4675668177176476468,572488745930658579,13128046562006556723,3761283092481708896,2464918028263354668,12804593572433300995,14034121557928851325,7062772598215754546,13478783848234226018,12982825785965523251,12974312258017575971,12746342785583301043,14220047117957612467,267648624888184919,1004649261040538544,13926978186371493737,13374302421377960258,2306445382438327097,3509257387173282097,1374462012078163456,3695889430379301681,3522170268857728431,2306444796544233009,3493442524703416376,17525627688787698432,1004638484750021459,3659333985551073161,1830792378526544195,1815289545184534808,261771875261645283,12716822546195090463,13132279611266398986,4148723139772211002,12806055173486392622,6578451886139724981,12181662673539509074,8139329107016332725,13092215585838052533,6567063387085583796,13068068781488940464,6578451760769512629,17632559375702078896,12708026702478439767,16391751425766152964,17956283075916019026,3995686767374185335,63898156936607877,16508804603082118448,13334582030822090020,1301824319445471573,13076008142061765889,1015408884851213571,1664948081469783927,17830050066823395207,2677149537196369675,504886219418640423,1005396812903745395,2532115965088726985,10448916512566448351,9979751885521369393,8579765209902056250,8318563119772679029,1004838708167817207,2318668671274614745,1657456058390573200,1005339560631668654,16283607300883291113,14101458483361847601,4267603879299347377,16229696777508515954,8751500161726492687,474394545286603155,16586759502080118320,5995631470207768080,3536193434901945331,10764485330915897934,3918520229191103797,1238834140855620910,2167322192102589155,2166759429072150560,7629324337165704672,226907958853918905,4150095669829968646,12205575682900255945,1035705728287533478,5995332926640074063,12151753260738520474,2491373743234458536,3460615436201136640,16075054500904389646,6004762218513297568,1374592468461501235,4123389841231524710,16398560152811092281,7805648501649531233,10606418255144498483,806341611457352467,1023741202202702003,806479353952810175,17638001340070431539,2537436688537119835,3802001584950103116,4148831752824638523,4431325443110505507,10392921703091791859,11821372551202050097,4121799923445348275,4051049678306906521,1854942908037825761,16277399819999114558,4072131564476270641,2776385161651110709,2797579545042707125,5406017012875200005,6929910969073448267,14178850376349858800,17688999028053229396,18186861630168807035,13063645880806073525,6146036154184846161,6861812327085198205,9730411958722384,1959072435942071826,1449621139663952063,1966399519113404174,1969978817689425179,1323800256886936431,12912862024568468251,1513272516784881763,9151406669186606418,6019115126243008028,6170177045899066163,2428339956736922901,1591512302983598592,1799523987726095075,2176702655519461683,23081095513979007,1005766583864263139,9093107502060745578,7085607820481212645,5908738254603027234,15560980209261165312,13047830704033175062,13058331230032498163,2306450777741538131,257658456271683611,7017583734277996640,3833491505942737329,3580697276817035919,3676629690085816563,1014270215061660127,1417491847920683875,369297528223316099,8351911425227323184,2747811525869917495,2306445205542535218,6995843942859866171,3802942120670870380,4270911666037406483,2392347148029113371,3521871250286715539,17523512748128270323,17652035620426700317,16229622105781908332,2968491254704451888,1025553039069093890,17987622232488239872,10607414405671703301,3711864291112595857,3725440292561709695,2491373744492198165,8589209152478286336,1407429170497976243,2309116114164091886,2860553282393087167,13105806976785191424,6661451734412996615,2811284597074517051,1015482083101586913,2167514946426592348,6662450422708679603,17560444497473657915,11390082560138786648,16245314517474441139,13770630985805053999,6664046476919512607,8871554220459498332,9867870233165519964,13321933437858472219,8121972676877094416,1698867724940261131,16076473849460600590,12914981441832877216,4265950853935118195,6861029485418986359,13021509933530293685,5429963858828965300,12989212843653225291,5405920764529783989,16480272316416439730,6614644421908222704,13093291842705077424,17358198651523098036,13021512590103104484,4734438925105673397,5430016631203646299,1269293009815758324,9545260944613126884,2181994577809003816,12950268165911953440,1302196861062624323,12826267276617515035,1009285371843031043,5886498354343394075,1989258630204208411,2006931915800672027,1173030353474097435,16246473355377309553,1276567372330235760,2482928046512215835,8133632005591036416,8582483713620171767,9225377555313462900,9184925377005385527,6854043636281642612,8387389847938471704,10480236372213501431,11133883042089274995,12255213312115610017,11673368326924613489,8283140658703870464,18018333272353439978,2357388145315194719,3977206374556764935,75999349429006455,13835269299072010032,3530839713164480265,16225909866143682608,3616971048255272736,795737476713943041,49662889232381696,2427688904183260976,1013838165846986802,16213206544502624272,4519074663162113,3319154153749721090,6272237955663802416,8120965444228134743,8121972609751508888,2193658742801592499,144745150026675151,1571606798488043777,292588295]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w8,w3,w29,w39,w302,w293],[w317,w288,w0,w8,w3,w29,w39,w293],[w317,w0,w8,w3,w29,w39,w293],[w7,w288,w0,w3,w29,w39,w293],[w288,w0,w8,w3,w29,w38,w39,w293],[w33,w288,w0,w8,w3,w29,w39,w293],[w288,w0,w8,w93,w3,w29,w39,w293],[w288,w0,w8,w3,w29,w39,w73,w293],[w103,w288,w0,w8,w3,w29,w39,w293],[w74,w288,w0,w8,w3,w29,w39,w293],[w288,w0,w8,w359,w3,w29,w39,w293],[w406,w288,w0,w8,w3,w29,w39,w293],[w288,w0,w8,w3,w29,w39,w114,w293],[w79,w288,w0,w8,w3,w29,w39,w293],[w288,w0,w8,w3,w29,w316,w39,w293],[w288,w0,w8,w3,w29,w39,w303],[w289,w288,w0,w8,w3,w29,w39,w293],[w289,w288,w0,w8,w3,w29,w39],[w7,w0,w3,w29,w39,w293,w411],[w0,w8,w3,w29,w377,w39,w293],[w378,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w412,w39,w293],[w0,w8,w3,w29,w39,w379,w293],[w0,w8,w3,w29,w380,w39,w293],[w381,w7,w0,w3,w29,w39,w293],[w381,w289,w0,w8,w3,w29,w39],[w0,w8,w3,w29,w39,w323,w293],[w324,w0,w8,w3,w29,w39,w293],[w7,w296,w0,w3,w29,w39,w293],[w296,w0,w8,w93,w3,w29,w39,w293],[w103,w296,w0,w8,w3,w29,w39,w293],[w296,w0,w8,w359,w3,w29,w39,w293],[w296,w0,w8,w3,w29,w316,w39,w293],[w289,w296,w0,w8,w3,w29,w39,w293],[w7,w0,w3,w29,w39,w114,w293],[w79,w7,w0,w3,w29,w39,w293],[w7,w0,w3,w29,w39,w293,w308],[w7,w0,w3,w29,w316,w39,w293],[w7,w0,w3,w29,w39,w293,w303],[w352,w7,w0,w3,w29,w39,w293],[w289,w7,w0,w3,w29,w39,w293],[w0,w8,w3,w38,w39,w114,w293],[w0,w8,w3,w38,w39,w293,w308],[w0,w8,w3,w29,w82,w39,w293],[w345,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w38,w316,w39,w293],[w289,w0,w8,w3,w29,w38,w39,w293],[w413,w0,w8,w3,w29,w39,w293]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 235) (nx := stop_x_7) (decHints stop_P 3322 [12932500230478714635,10056739829643882384,16518347044517512983,10891173411461572848,9477148492241683751,9491183404696675640,11063505353423483182,1659302785632942323,2826896146968902007,626125035668578306,13206537011026424087,16648461404691958640,7850872610791059632,8104455622523860943,2628819894783406449,12713726718641636391,8102111456791671571,825408563189125499,17595124710175371447,3725722589603095660,3803558420552303428,4265950854629274436,10338918372987845495,14173438677777760813,2643615232033408553,16150486615459480220,13647231446904693281,11310737502742574287,7255827186685447755,16162015395570825743,5417269609890100400,1049062392240014512,14538200250702565263,794355438615388201,63412772665324512,15785132203313202401,3379971224178160,1225012153010679964,16183105681879141904,16148626096457255088,1297600402893638497,1009282268436037889,6688374440618758171,1014505158326995189,2166249033098527248,2795876052512029168,2467462461595443723,9906462607434017,4821207897693731,12692004457652203554,12696456750405005857,8349685830759226886,7184282506733559280,12683175451994099888,1139139950998989251,16176932120684469763,820185135943458337,1153271289799041314,193710730223026688,16150951186097275106,3459013256853828529,2162169684988822056,17996390781074407606,72075189478775565,11573394441702914,230493020026316082,3521868648203420430,1157671463860494848,12949348327008248544,12948376766750134787,5031502685081091,267929131450108255,63332015806615838,1153134811103232034,3315179419231977728,16157582527221858818,16150154807993414578,80510387433309108,49649240035680513,76576675174745918,4589433207733009,1013837752255246338,17295404800696782864,7052803240432296085,1360122525289349385,4686381401135702030,16228865422401745843,16213240202466103552,2466620198274236417,3896476465251783168,4013678931112825625,1022610917266169347,12744956664261505792,3724723251430040357,13195793405009736448,8680604100533944867,2493712762306164603,8679913362786099680,17444888251491644511,9403519290184862477,9430572949580022322,7533128545871134848,1014260676712599865,5066696602815331,11673367974559035393,769428580043536896,11460720628488352542,11530256505638171568,3403226225957878691,10511307761393967383,9476570400045079065,12361126991242568579,4229912743641844619,4230515606844779322,1128919903076071631,10206230886593985215,3527831069990845114,17350709036253645836,4195651295329663536,2172599286816613256,2513046938046357536,16162017961449928160,3317905937871537331,1779097641763508703,13339083756025016862,17593227428430488033,2441267668040461069,1360124479988178946,2162734003255444478,16149390951098506771,16247634921371079201,10511155289890168943,196766346745355804,9084569835028996384,16149362948900920835,12887945004938436115,76580838877240845,40779627880317921,729585500290943201,10960084989456200608,17438161017944146714,10962379979584887069,144711131970257698,11532030499675570210,8878879665440268289,12826289170239983632,12903669663244955648,17490907866724348720,12682955815452203789,2532192540813967917,144152572043592192,13512564114927106,3531129629584056475,1010973514207869307,16069404229172858370,16288972921920949649,7257161580480954881,4007934279499833419,144335892228726667,11649325365632658946,7353543056108209,729585522168619034,70665555051981728,2162618093233404402,16256553197748486658,16072872909443162518,2925126683602063777,3713272736600273347,2297182376510521474,597916087528578864,5166504268221487107,3509304743689208370,13897897686922375216,3765886783080828481,3691601782432314164,2639636108772859412,5429974138521564338,12682730016141014194,1009369422431014693,6565690485176918050,13092423572155751243,152360748870137012,13289923880111419934,16162027084749059253,17501088231995744290,3540143905068482725,3099354096205438450,1302141603032534560,2309838497443340067,4820963084557856,16085486855313694722,801888270104275617,2306406027907442847,5225442240041771520,1017848761279185467,75999348023886592,6030847804654493729,16145651023749559221,1288064686624924593,13033452647985291008,2306444700006092291,3680308149068337155,4012957038017569547,16364567237716286979,1005048133188518656,86606469934559804,11745451806077160961,16260828824952611601,9635238801963568,2496436766509170706,16085355390253965824,723570039403553953,13043272247382687967,136738830916045652,6167396818308771330,7777158772836397131,340550547805484256,338016403857277182,13242236895000043278,11385632219251885236,16207053173070222516,2513059323691671079,13785320164866138848,16162062268268228100,3106906362297053567,4612526024442519776,162765290099356706,18146317917470327328,6565672876568689437,65570501027644596,144152572043594335,4613017252209634818,10735525653918034944,2174182762186070512,2513046938046357536,1121121838765962720,17314983831078256430,10733169563614044393,1010126693108557024,1009702422769873375,17626528062520820194,2376194985306447719,2160970610395917138,13970160675204713451,9015648680050295328,17452288856546140235,2360099974088387597,2306441153510276352,11490359797366980733,2441151073163942384,12966954386463055904,1158854536443333695,1157448280163029008,2186744919073230864,71495610956296928,11385347720667848827,1967809223359205906,12691161411105067615,16144861977857134094,1013804557845049567,12911830233462811444,644920413902287152,18775261281714227,4847054843944845881,3531456535494404864,1831692913709286400,3954296364254560379,10966793095511924859,2708962809209952276,108614260339249192,6076839341477369870,13013305532864300288,36790759303917571,9224812418566555736,13267046216748794848,16189319230193414153,4770139113060762176,4746816069960327234,342800520688906720,10019951920602678030,6637726516595671264,9302499495457755586,288349251991494800,13897842025358295195,10732165876177767943,16159725254139205856,1306244462801981456,13149116278338795230,1228108418779913728,12826281571074690578,16221968517072821777,11169097904224739361]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w8,w3,w29,w39,w104,w293],[w0,w8,w3,w29,w88,w39,w293],[w33,w0,w8,w3,w29,w316,w39,w293],[w289,w33,w0,w8,w3,w29,w39,w293],[w279,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w107,w39,w293],[w0,w8,w3,w107,w39,w293],[w372,w0,w8,w3,w29,w39,w293],[w0,w8,w93,w29,w39,w73,w293],[w289,w0,w8,w93,w3,w29,w39,w293],[w281,w0,w3,w29,w39,w293],[w108,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w316,w39,w73,w293],[w0,w8,w3,w29,w39,w414,w293],[w384,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w177,w39,w293],[w0,w8,w3,w29,w39,w415,w293],[w103,w0,w8,w3,w29,w316,w39,w293],[w0,w8,w3,w29,w97,w39,w293],[w0,w8,w3,w376,w29,w39,w293],[w289,w74,w0,w8,w3,w29,w39,w293],[w416,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w39,w417,w293],[w418,w0,w8,w3,w29,w39,w293],[w0,w8,w359,w3,w29,w316,w39,w293],[w289,w0,w8,w359,w3,w29,w39,w293],[w348,w0,w3,w29,w39,w293],[w419,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w363,w39,w293],[w349,w0,w8,w3,w29,w39,w293],[w354,w0,w8,w3,w29,w39,w293],[w354,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w311,w39,w293],[w0,w8,w3,w29,w39,w420,w293],[w0,w8,w3,w29,w421,w39,w293],[w0,w351,w3,w29,w39,w293],[w0,w8,w3,w29,w39,w422,w293],[w0,w8,w423,w3,w29,w39,w293],[w406,w0,w8,w3,w29,w316,w39,w293],[w289,w406,w0,w8,w3,w29,w39,w293],[w178,w0,w8,w3,w29,w39,w114,w293],[w178,w0,w8,w3,w29,w39,w293],[w79,w0,w8,w3,w39,w114,w293],[w0,w8,w3,w29,w316,w39,w114,w293],[w0,w8,w3,w29,w316,w114,w293],[w289,w0,w8,w3,w29,w114,w293],[w385,w0,w8,w3,w29,w39,w293],[w79,w0,w8,w3,w29,w316,w293]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 235) (nx := stop_x_7) (decHints stop_P 2875 [10991457137959511378,2571559448548049081,5951550888600535067,144157747487187563,5068886622863792,9223794283688222738,9358571257224326657,806989385296925481,1955406861602698003,2480166338667065856,144158838477889971,153159771027935774,16163422361519919918,216233526673021750,124066556155042563,17423615531751158558,16149380544342363165,3521904932508667925,13969903608189190576,22519097948380713,16154555762501262090,6188099879498168817,3594447988315791584,3486120776264982881,16082389594207367521,2751947910918908609,821822694992601954,7714145759995491106,1958541549941501106,1989238507987214770,4331094096550699443,1156021864871243266,16152406472708002016,554666491287569346,13898244368618095054,7722512345652235779,16069050307258098283,15922390237342842049,10891763982679808,2440986193062965963,554752252551815200,11394424956547505648,2440970918110831072,17450938398536662569,16285031783205044460,144150517942190595,2308009244750786592,9815595947057632014,2882354489379192979,12691706877319914280,11244918152647186439,13759761091141634,9253619276914184,1022943983875326034,2308554463974983906,12875826728943485440,43825090388996529,122353665527354041,14923691007521362352,10583617639182086159,1011340605436125328,72635976044314881,6773710746378174766,9925381111005847067,11176604830557790360,163345998636124596,229136856875532539,2441093797652857566,12689905267622714139,2873326446662516992,1008246333865208617,16150718034435182081,16288225401369583762,1803129462664028481,12691179716322169878,16288225386418675184,5289924808503600704,1019698671164465334,2607060972022313579,12837873113305981988,679483665136820809,146874981727407617,76000090617555246,11385391288726456782,12846962758400344802,2306091499396145440,2440988390219448334,2306421361456848928,12843704424276725824,3594595989918188071,4755839553045324354,9042719326640923,5888456661011562627,1009088547882140085,1958505971767923121,1999036444266332645,2680413639760000736,16365519255568954080,3111427201511317249,3314941787300504032,2441087054160724481,11530198019448365856,54606884450402352,9286480765936075342,2369011111907164928,16146213977159897312,2306125643960606864,13117692551965862667,2355347881003769344,72251763224085077,146003227827896590,16145651027203353390,1008999899566432292,5312938434945131,16149404550610181634,148335146773689643,10045394236685088,13898199653160984578,1009384668805472778,13065470683480489474,144746316388539217,4260407469030900270,2958309973702082592,1955319665842462944,3107485648542509858,7635017870222002,39154884431277851,1946033189682274331,72354499490525920,3314933059902562315,1360104795851537921,13691472513448653234,2500378432762490290,12903669671019618306,3459665628887724336,4765283404094636722,144153826183815723,16149910463344288286,121600488770634035,9447992998668776302,2991150061325484345,16147689455763972126,9661579182082432,14522901469855874,2893562909600787235,9502630407217217571,2453907771959937024,7070933997547382455,8897258471659347457,2357189592906588183,15812666106170171422,13229595533787492534,2788291579591728640,2162290922114652928,14320155457618434,12682332264316234531,12813267653403472061,10891763982778368,2440986192794530523,626810529590206496,1156138687895644336,16148689943420408032,15793476122697665980,6777280684804283104,16146213977168339163,9815595946201994017,12839765920324258611,12909993293142237190,16149910923176935974,4468168973806076449,3954186861513048072,2680371982984511968,12903669671032201218,12826369536822227248,2860668032645398566,2458404646280177333,1382044472681964032,8878530349659854080,1955172681447453152,17416122462937751554,52672860520389563,153881235574338226,1946033189682274336,2581089253309936352,802916476406333486,16285031783208116754,2306438953118343168,10955432567221789184,16285054108432335136,9324623491636737,40004640429835186,2161976311808000226,16150486611730108642,1960156690915394081,2315413305222607792,1130966650199343136,2306441152697475710,2314322462669225986,1009965221885911776,12948327975922704898,19105252068302377,873702527636341250,2162765769241404896,559950215621393922,1175754001203921182,72339198267232270,63364859616562352,17008730268189593857,16222161434058993846,12817257093181214896,16001484161309317616,846922793421418777,1007008279504223408,652091628588145596,16149363524621426990,3531105031344377368,9456997371348058497,4267406997939281976,216343874713098673,11181611097543600,4277859994853695660,12817403426989182384,12950882347516667129,15820084466493405625,15811576441534931003,16165768283718289664,79127458125832210,11470115669183994633,10816575797249310213,16183366480730007075,16126086355655171889,9813873320661093568,3316904553272574899,16147570624854767073,2176892537892364304,12758136916155841504,605703]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w289,w79,w0,w8,w3,w29,w293],[w386,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w387,w39,w293],[w388,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w316,w39,w389,w293],[w325,w0,w8,w3,w29,w316,w39,w293],[w325,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w316,w39,w424,w293],[w425,w0,w8,w3,w29,w316,w39,w293],[w0,w8,w3,w29,w316,w39,w426,w293],[w289,w0,w8,w3,w29,w316,w39,w293],[w289,w0,w8,w3,w29,w316,w39],[w0,w8,w3,w29,w316,w39,w303],[w315,w0,w8,w3,w29,w39,w293],[w315,w8,w3,w29,w39,w293],[w390,w8,w3,w29,w39,w293],[w427,w0,w8,w3,w29,w39,w293],[w327,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w428,w39,w293],[w352,w289,w0,w8,w3,w29,w39],[w289,w0,w319,w8,w3,w29,w39,w293],[w289,w320,w0,w8,w3,w29,w39,w293],[w320,w0,w8,w3,w29,w39,w293],[w289,w0,w8,w3,w429,w29,w39,w293],[w289,w0,w8,w430,w3,w29,w39,w293]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 235) (nx := stop_x_7) (decHints stop_P 1621 [85009306351206544,1007358281159082254,75714598156503772,2440984123877913121,16247713574438723090,1004883663050367245,4260934160332488940,1360122417348870706,10520446852509205374,3328495145280287488,151747937677615872,3621592505604383376,2306441152697475074,13512516889141280,16156999018662293001,2031722335506700337,11664351768724234904,6496357869084478977,16477530372571170,2500024596963581738,2157226421123557888,720755023875211292,3544675624597455678,14466471427824475966,2315848681958552120,3994746279999671312,14486284793426099,3461332982272565475,16360229651171442958,14072374430414026672,4091734910119917768,820186527512585115,226907363020580363,1370804053123408646,3912556469922804502,3904821220884231734,6881775792338024059,17704177651533465084,11212619810409832320,2157417344609237427,12914550887367200652,17526236485296823097,1964419161903029533,162765105112134796,554794677556216059,144168248150983454,4613060692270777358,10127542444567503584,13853674057158913572,10104723309127347720,14466599954979437452,16175585022344962999,665973132365389873,9731922961762574,17429954903564026002,2680560030133988621,9475820596541739040,9476567231858478601,9330212812292850563,12936933201480594585,16092355647443432247,4987813055968465616,9814280613883250739,2989046036527548803,3709620292901937747,10592628194504200671,9224174620217511410,2440986191844225618,9259542133468045344,691440110494496224,2162257834627506702,8748648414480176674,13174708010731045233,10889151266108218912,16144129640693854390,203772493565181041,2315378111525589648,6855323276303938272,11028066481412907197,2309606825420437599,12771004338155071,3317192693741919746,6705281523481378955,15050793705196352000,16225908715580162085,16181451125815249077,1216130340198867088,10799682199194099728,10389769785230363016,16149381280330558944,7021312029474513441,2478986892865403761,13215544169055265248,17438057663848112247,158253961374255901,265768316208013344,15792102849896973102,1009088551103365787,15793564027184585137,13321888546610328210,4467902887393034509,17510975049662699443,9906571042059488541,576603689394054019,9475582549555491342,214468541188796984,9259436163741155968,4123339731244849792,9289293768045967673,9669288488197946,11561571107034759330,12315970560468166832,4150782385600492403,2918864349478598969,13405028065260610101,4231276483117611834,18094898562805174751,820148479666302521,12799805211349770763,13121807693098124800,12008468691465363872,16115745022978663982,18311607490604826017,4242952010632126437,17708681129746871193,12228180856773712925,9390891307496612777,3472332350407434384,17316341392424843776,16176969308656672029,16288958972926418996,4188963392856852480,144258811914498850,2211909085216]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4)))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 217 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w24,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w25,w29,w39,w293],[w0,w8,w3,w29,w36,w39,w293],[w151,w0,w8,w3,w29,w39,w293],[w167,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w39,w164,w293],[w159,w0,w8,w3,w29,w39,w293],[w180,w0,w8,w3,w29,w39,w293],[w288,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w39,w293,w411],[w381,w0,w8,w3,w29,w39,w293],[w296,w0,w8,w3,w29,w39,w293],[w7,w0,w3,w29,w39,w293],[w0,w8,w3,w29,w38,w39,w293],[w33,w0,w8,w3,w29,w39,w293],[w0,w8,w93,w3,w29,w39,w293],[w0,w8,w3,w29,w39,w73,w293],[w103,w0,w8,w3,w29,w39,w293],[w74,w0,w8,w3,w29,w39,w293],[w0,w8,w359,w3,w29,w39,w293],[w0,w8,w3,w29,w39,w293,w405],[w360,w0,w8,w3,w29,w39,w293],[w406,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w39,w114,w293],[w79,w0,w8,w3,w29,w39,w293],[w0,w8,w3,w29,w39,w293,w308],[w0,w8,w3,w29,w316,w39,w293],[w0,w8,w3,w29,w39,w293,w303],[w352,w0,w8,w3,w29,w39,w293],[w289,w0,w8,w3,w29,w39,w293]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 217) (nx := stop_x_8) (decHints stop_P 2654 [2788408954712697611,12831154610646475195,7723340993589998006,16216075709346162866,1202754936714080944,14634078525693436171,1304656181211869714,2067656981608079794,12817544646579178258,12817687633575218706,2283812175035237042,207924115471936302,16153007455799546544,1014909765976813074,9279747327398735,4331920915542446367,3322445831395279083,16933601579950095388,914454110673482465,1016458222008197422,17920352730985927711,12817616105796211138,3102442142251617819,940716657578406881,2167655309766078689,12952882479148100412,14636169580327646158,7998499547371146416,6754004972783063221,2263916138609773340,3391610075699262134,1445386589534385406,17507777683744797101,12757450830501317515,15040368325705141008,13555571758789079316,13101483644880803291,13501153398025468699,14825140876072120669,17433983085039402875,17850772561375768834,10239531604104936304,2521838886388627519,16265628974636593633,2260670670805660098,12889701332383567646,16135853980765630706,2157670896318225360,10796483665755955650,13383374403250634683,1255262890385704694,8040043736167196409,3683366366276720827,805599735926796555,5481075410348400973,17421892855868423999,7642038560011107597,8058894613312651084,14623328688798412574,17432010915198792063,14114725982812207629,7714123762642914833,2167779031130691553,17416809609955047039,8006022479288066423,8888987425433552880,13236608199827681116,1992827101557528561,12732168159641449953,13961354291021134008,804934999201594288,854606343762169643,13024194584237510925,1202708954308645872,1012730169377468683,12821943100325884129,1779124923554271409,15116316553199603905,14245130864492810433,17431179604962363568,10022180840705773559,1323806853919457163,1799382181876930737,1778939312540860299,16228987339547734606,9535923182165793,144711199662127890,629907098474819886,1927309822024161456,126869356124615051,12694242931407303307,13308156187775009046,16270371550922153464,12757341016014500128,16203718096015002384,16203706268530974722,2377920395046084386,12686922793780174880,1280114491349043976,16243091954481609486,16221140575273999352,14403006345097645557,3393165114758643963,1656215354358046231,17001617557078719503,1984710267052736283,13164249909052372449,3157867487542032050,3128642105428880235,7920542202817358699,9798829085317655548,3128720760839404671,3128642105428880235,16953236418667948907,2087241843746067807,3319172378001586575,1616529667649244955,16937522596801355119,3110597744516803328,1021115360763128763,3103736619651752159,12961407018163317505,14916219596446896822,17488234147568741138,12721264531066761308,12817643711861139698,13485660108548504817,10156099502451917025,12721268928055195312,17501270869980404742,4332746412214645062,2377925558018304875,12766298745535378027,72340173593117202,12837148667126221967,3110616451487831734,12655387304517219266,12878938957856372667,2787977119180962598,7723154058242146876,12829066004995445355,2788306701086274502,16335166221830238859,8871566466931141872,2484802967328996555,12682613406695603151,15056010440018034833,12803749473376448528,10572482230292054706,3102895187477838123,3098524002765945776,3099243646041633248,12686650085065536176,17489369741500809474,626047686512541900,3373032371358446123,7740328429868200635,3139456110396569874,3445014788242321963,14684991724076559211,18154625066782530777,2965950974412072626,16337206947683164779,14637312943014546928,1157903050646524383,16203685565286911771,194412329151900423,3110597744525434625,10511123012575735915,12803735603333149362,6853342776003768321,12876547810240081920,2162484306120912897,16184826489109228331,5327766824024736177,10511121183576340146,18180751066591666468,6175677774237459,2788496756705011599,2788514320805396587,7710451418743702123,7723305484218850524,3110587247711377904,482038176930603488,10511170685706719019,153880717646753799,14623665449154386720,75733377826720539,9765863001496363,3107531031199265307,3110773666622913458,12682701828661567275,1957705753568151730,2157241998400946608,833692784148908969,13164242841266991147,7740298874149825282,7722460501333873119,11457446308726122160,729009979202235143,2500254369362392752,18280125945654438763,12684593405514497843,12887894924845935400,9044445748161318,986529709162672235,2378220219869989678,3034848573234285839,194412329153798832,2157834454803995649,7722271079336685626,1945584863312785842,12684598473844178719,12833851712137603873,2440998415195319074,1984727351332372512,4374666540397494704,12759771834087055025,11664175828938326782,1160611347492045080,13907136951468747580,13524340517580487059,1190621691102085580,7710919485629189099,11812961523894977200,2157471615949209264,12744072725984223146,17950807219416107784,13515795185819245085,11813059481882527408,13874192629270372843,8876049631023928269,12686274841878589841,4358245818239632892,1360245945689828096,17847783047275626241,81604734199857337,1159872526672917217,12831189650046574475,12892434642520449038,14031818619149746222,4468136988916903953,1157445653153099883,628446557749975217,10018451001599113392,1089584197731999627,12433890983792287984,2159510637357626703,1708467206253048123,13308294658262384507,18428648720149743864,13524573270513495858,13974590202937065399,12967754189983688954,14769470005099380523,10055263762651320799,8870628699080735327,8911649472209976077,10050718221612010399,17922603444304953227,17502111026256776169,1121406340294618906,16766903128736397719,10016304224168254960,7585441028551051,151700248765560306,16148830401090794016,481932467916251169,17298479006182082859,13369789533593008925,12721414442032619416,13474983250947479736,193772481961198018,10016500209787777067,12621541025979792144,13668439927227034354,2931852942518477815,17499580922287096495,144711131970646570,12721397010166504238,13970047269115459768,13356583531935897875,7753985529797706491,13241109757684007391,10055290644351193494,9437344751967010111,1008209140284198668,17985423721372973534,17694514890766139163,17883526401960643596,17983094368118897048,10347071874802691085,2158525604066613499,11072655604585302921,16428356783057902751,597184526521]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 30 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w8,w3,w29,w39,w293]]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 30) (nx := stop_x_9) (decHints stop_P 62 [17460224840173490171,1147275507545214928,6552772242649846000,18149785842894304079,18152879713995062799,13695441510676282895,17572683813936161023,1103933106604482482,1147288617702308052,7275036665096031926]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 16928984681297592575
def wit : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [9, 16]⟩, ⟨.or, [17, 10]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 8) (p2 := 40) (p3 := 56) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127593__k13

theorem PEqualNP.Outside.V_meta_127593__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16928984681297592575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16928984681297592575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127593__k13.upper, PEqualNP.Outside.V_meta_127593__k13.lower⟩
