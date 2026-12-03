import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133835__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
    | c :: rest => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h n0 then h else c) :: hs') else none
      | [] => none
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
    | cons c rest =>
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xfff0fff0fff0fff0
def Jb : Nat := 0xffffffff00000000
def Jc : Nat := 0xffff0000ffff0000
def Jd : Nat := 0xaaaaaaaaaaaaaaaa
def Je : Nat := 0xcccccccccccccccc
def Jf : Nat := 2863311530
def Jg : Nat := 0xfffcfffcfffcfffc
def Jh : Nat := 0xfffffffffff0fff0
def Ji : Nat := 0x000c000c000c000c
def Jj : Nat := 0xff00ff00ff00ff00
def Jk : Nat := 0xf0f0f0f0f0f0f0f0
def Jl : Nat := 0x000f000f00000000
def Jm : Nat := 0xaaa8aaa8aaa8aaa8
def Jn : Nat := 0xaaa0aaa0aaa0aaa0
def Jo : Nat := 0x3333333300000000
def Jp : Nat := 0x5555000055550000
def Jq : Nat := 0xfffc0000fffc0000
def Jr : Nat := 0xfffcfffc00000000
def Js : Nat := 0xaaa0aaa0aaaaaaaa
def Jt : Nat := 0xaaaaaaaa00000000
def Ju : Nat := 0x5550555055505550
def Jv : Nat := 4294901760
def Jw : Nat := 0xcccc0000cccc0000
def Jx : Nat := 0xaaaa0000aaaa0000
def Jy : Nat := 0xfff00000fff00000
def Jz : Nat := 0xfff3fff3fff0fff0
def JA : Nat := 0xfff00000ffff0000
def JB : Nat := 4293984240
def JC : Nat := 0xfff0fff0fffafffa
def JD : Nat := 0xffffffffcccccccc
def JE : Nat := 0x555f0000555f0000
def JF : Nat := 0xfffcfffc55545554
def JG : Nat := 0xaaaaaaaaaaa0aaa0
def JH : Nat := 0x000a000a000a000a
def JI : Nat := 0x55550000ffff0000
def JJ : Nat := 0xfff3fff300000000
def JK : Nat := 0xffffffff000c000c
def JL : Nat := 0xffffffff55505550
def JM : Nat := 0xffffffffaaa0aaa0
def JN : Nat := 0x000f000f000c000c
def JO : Nat := 0x8888888888888888
def JP : Nat := 0xfffcfff0fffcfff0
def JQ : Nat := 4294770684
def JR : Nat := 0xfff8fff8fff8fff8
def JS : Nat := 0xfff0fff055505550
def JT : Nat := 0xffffffffaaa8aaa8
def JU : Nat := 0xffffffffaaaaaaaa
def JV : Nat := 0xcccccccc00000000
def JW : Nat := 0x000f0000000f0000
def JX : Nat := 2863180456
def JY : Nat := 0x55550000555f0000
def JZ : Nat := 0xfff00000fffa0000
def J0 : Nat := 0xaaa2aaa2aaa2aaa2
def J1 : Nat := 0xffffffff55550000
def J2 : Nat := 0xffffffffcccc0000
def J3 : Nat := 0xfffafffafff0fff0
def J4 : Nat := 0xfffafffafffafffa
def J5 : Nat := 0x555d0000555d0000
def J6 : Nat := 0xfff0fff0fffffff0
def J7 : Nat := 0x444c444c444c444c
def J8 : Nat := 0xaaa0aaa0aaaaaaa0
def J9 : Nat := 0xaaa0fff0aaa0fff0
def Ka : Nat := 0xaaa80000aaa80000
def Kb : Nat := 0x5557000055570000
def Kc : Nat := 0xaaa8aaa0aaa8aaa0
def Kd : Nat := 0xfffa0000fffa0000
def Ke : Nat := 2863267840
def Kf : Nat := 3435973836
def Kg : Nat := 0xaaacaaacaaacaaac
def Kh : Nat := 0xdddd0000dddd0000
def Ki : Nat := 0xeeeceeeceeeceeec
def Kj : Nat := 0xfffffffffff00000
def Kk : Nat := 655370
def Kl : Nat := 0x3333000033330000
def Km : Nat := 0xffffffff88888888
def Kn : Nat := 0xfff0fff000000000
def Ko : Nat := 0xffff000000000000
def Kp : Nat := 0xffff000055550000
def Kq : Nat := 0xfffffffffffc0000
def Kr : Nat := 0x5550fff05550fff0
def Ks : Nat := 0x55550000ffffaaaa
def Kt : Nat := 0xaaaaaaaa88888888
def Ku : Nat := 0xfff30000fff30000
def Kv : Nat := 0xfff80000fff80000
def Kw : Nat := 0x000f000ffff0fff0
def Kx : Nat := 0xfffcfffcfff0fff0
def Ky : Nat := 4294639610
def Kz : Nat := 0xaaafaaafaaa0aaa0
def KA : Nat := 0xffffffff44444444
def KB : Nat := 0x000cfffc000cfffc
def KC : Nat := 0x5554555455545554
def KD : Nat := 0xaaa8fffcaaa8fffc
def KE : Nat := 0xfffcfffc0000fffc
def KF : Nat := 2290649224
def KG : Nat := 0x00020002aaaaaaaa
def KH : Nat := 0x7777000077770000
def KI : Nat := 0x88888888aaaaaaaa
def KJ : Nat := 0x2222222222222222
def KK : Nat := 0x555f000055550000
def KL : Nat := 0x555f555f00000000
def KM : Nat := 0xaaafaaaf00000000
def KN : Nat := 0xaaafaaafaaaaaaaa
def KO : Nat := 0xcccccccc000c000c
def KP : Nat := 0xcccccccc44444444
def KQ : Nat := 0x000ccccc000ccccc
def KR : Nat := 0x555c555c555c555c
def KS : Nat := 0xaaaaaaaa0000aaaa
def KT : Nat := 0xffff0000fff00000
def KU : Nat := 0xffffaaa0ffffaaa0
def KV : Nat := 0x3333333333303330
def KW : Nat := 0x4444444444444444
def KX : Nat := 0x55505550555a555a
def KY : Nat := 0x55505550fffafffa
def KZ : Nat := 0x555f000f55550000
def K0 : Nat := 0xaaa00000aaaa0000
def K1 : Nat := 0xbbb3bbb3aaa0aaa0
def K2 : Nat := 0xeeeeeeeeeeeeeeee
def K3 : Nat := 0xfffcfffc000c000c
def K4 : Nat := 0x000c000caaaeaaae
def K5 : Nat := 0x55500000555f0000
def K6 : Nat := 0x5555555500000000
def K7 : Nat := 0xaaa00000aaaaaaaa
def K8 : Nat := 0xcccccccceeeeeeee
def K9 : Nat := 0xfff0fff0fffafff0
def Qa : Nat := 0xfff5fff0fffffff0
def Qb : Nat := 0xfff8fff0fff8fff0
def Qc : Nat := 2862787234
def Qd : Nat := 4294508536
def Qe : Nat := 4294770672
def Qf : Nat := 0x0000ff000000ff00
def Qg : Nat := 0x000fffff00000000
def Qh : Nat := 0x00f000f000f000f0
def Qi : Nat := 0x2222aaaa2222aaaa
def Qj : Nat := 0x5554000055540000
def Qk : Nat := 0x55555555aaaaaaaa
def Ql : Nat := 0xaaaaaaaa00080008
def Qm : Nat := 0xbbbbbbbb00000000
def Qn : Nat := 0xfffcfffc55505550
def Qo : Nat := 0xfffcfffcaaa8aaa8
def Qp : Nat := 0x00080008aaaaaaaa
def Qq : Nat := 0x55505550fff0fff0
def Qr : Nat := 0xaaa8fff0aaa8fff0
def Qs : Nat := 0xccc0ccc0ccc0ccc0
def Qt : Nat := 0xcccccccc88888888
def Qu : Nat := 0xccccccccfffcfffc
def Qv : Nat := 0xfffafff0fffafff0
def Qw : Nat := 0xffff000fffff0000
def Qx : Nat := 572662306
def Qy : Nat := 0x000f000f000c0000
def Qz : Nat := 0x3030303030303030
def QA : Nat := 0x3333ffff00000000
def QB : Nat := 0x55500000fffa0000
def QC : Nat := 0x555f555f55505550
def QD : Nat := 0xfff00000fffaaaaa
def QE : Nat := 0xfff0fff00000fff0
def QF : Nat := 0xfff0fff0aaa0aaa0
def QG : Nat := 0xffffffffaaa80000
def QH : Nat := 2862656160
def QI : Nat := 0x22222222aaaaaaaa
def QJ : Nat := 0x3330333033303330
def QK : Nat := 0x33330000ffff0000
def QL : Nat := 0x5554555055545550
def QN : Nat := 0x5555555555505550
def QO : Nat := 0x5557555755505550
def QP : Nat := 0xaaaaffff00000000
def QQ : Nat := 0xaaaeaaae000c000c
def QR : Nat := 0xbbb3bbb300000000
def QS : Nat := 0xccccccccccc0ccc0
def QT : Nat := 0xfffcccccfffccccc
def QU : Nat := 0xfffcfff000000000
def QV : Nat := 0xfffcfffc55540000
def QW : Nat := 0xfffcfffccccccccc
def QX : Nat := 0xfffcfffcfff8fff8
def QY : Nat := 0xffffaaaaffff0000
def QZ : Nat := 0xffffccccffffcccc
def Q0 : Nat := 0xfffffff0fff0fff0
def Q1 : Nat := 4008636142
def Q2 : Nat := 0x0000aaaaaaaaaaaa
def Q3 : Nat := 0x0000fff00000fffa
def Q4 : Nat := 0x0002aaaa0002aaaa
def Q5 : Nat := 0x0008000800080008
def Q6 : Nat := 0x000c000ccccccccc
def Q7 : Nat := 0x000f000f00080008
def Q8 : Nat := 0x555c0000555c0000
def Q9 : Nat := 0x7777777700000000
def Va : Nat := 0x8888aaaa8888aaaa
def Vb : Nat := 0x888c888c888c888c
def Vc : Nat := 0xaaa0aaa0aaa2aaa2
def Vd : Nat := 0xaaa0fff00000fff0
def Ve : Nat := 0xaaa2aaa2aaa0aaa0
def Vf : Nat := 0xaaa8aaa8aaa0aaa0
def Vg : Nat := 0xaaaa0000ffff0000
def Vh : Nat := 0xaaaaffffaaa0fff0
def Vi : Nat := 0xcccc0000ffff0000
def Vj : Nat := 0xcccf000fcccc0000
def Vk : Nat := 0xe0e0e0e0e0e0e0e0
def Vl : Nat := 0xeeeeeeee00000000
def Vm : Nat := 0xfff0fff0555a555a
def Vn : Nat := 0xfffcfffcfff4fff4
def Vo : Nat := 0xffffffff55540000
def Vp : Nat := 0xffffffff55545554
def Vq : Nat := 0xffffffffccc0ccc0
def Vr : Nat := 0xffffffffdddd0000
def Vs : Nat := 983040
def Vt : Nat := 0x0000fff0fff0fff0
def Vu : Nat := 0x0000fffc0000fffc
def Vv : Nat := 0x000a000a00000000
def Vw : Nat := 0x000aaaaa0000aaaa
def Vx : Nat := 0x000c0000000c0000
def Vy : Nat := 0x000f000f00040004
def Vz : Nat := 0x3333333322222222
def VA : Nat := 0x33333333fff0fff0
def VB : Nat := 0x3333ffff3330fff0
def VC : Nat := 0x5550000055550000
def VD : Nat := 0x55500000555a0000
def VE : Nat := 0x7777333355550000
def VF : Nat := 0x888c888c88888888
def VG : Nat := 0xaaa0fff0aaaafff0
def VH : Nat := 0xaaaaaaaa000a000a
def VI : Nat := 0xaaaaaaaa88880000
def VJ : Nat := 0xaaaaaaaaaaa8aaa8
def VK : Nat := 0xaaaaffff8888cccc
def VL : Nat := 0xaaabaaab00000000
def VM : Nat := 0xaaafaaaf888c888c
def VN : Nat := 0xcc00cc00cc00cc00
def VO : Nat := 0xcc00ff00cc00ff00
def VP : Nat := 0xcccfcccf00000000
def VQ : Nat := 0xee00ee00ee00ee00
def VR : Nat := 0xfcfcfcfcfcfcfcfc
def VS : Nat := 0xff000000ff000000
def VT : Nat := 0xfff0fff0fff8fff8
def VU : Nat := 0xfff3fff3aaa0aaa0
def VV : Nat := 0xfff8fff800000000
def VW : Nat := 0xfffafffa00000000
def VX : Nat := 0xfffcfffc00040004
def VY : Nat := 0xfffcfffcfff00000
def VZ : Nat := 0xffff0000dddd0000
def V0 : Nat := 0xffff000ffff00000
def V1 : Nat := 0xffffffff000a000a
def V2 : Nat := 0xffffffff33303330
def V3 : Nat := 0xffffffffaaacaaac
def V4 : Nat := 0xfffffffffffcfffc
def V5 : Nat := 786444
def V6 : Nat := 572697258
def V7 : Nat := 2863442604
def V8 : Nat := 2863573678
def V9 : Nat := 4294705152
def Xa : Nat := 0x0000fff80000fff8
def Xb : Nat := 0x0002fffa0002fffa
def Xc : Nat := 0x000aaaaa000aaaaa
def Xd : Nat := 0x000c000cfffcfffc
def Xe : Nat := 0x000e000a000e000a
def Xf : Nat := 0x000f000f00050000
def Xg : Nat := 0x000f000f000a000a
def Xh : Nat := 0x000fffff0000fff0
def Xi : Nat := 0x0a0a0a0a0a0a0a0a
def Xj : Nat := 0x0c0c0c0c0c0c0c0c
def Xk : Nat := 0x22aa22aa22aa22aa
def Xl : Nat := 0x2a2a2a2a2a2a2a2a
def Xm : Nat := 0x3300330033003300
def Xn : Nat := 0x33303330bbbabbba
def Xo : Nat := 0x3333333311101110
def Xp : Nat := 0x3333333311110000
def Xq : Nat := 0x3333333388888888
def Xr : Nat := 0x33333333cccccccc
def Xs : Nat := 0x333f333f00000000
def Xt : Nat := 0x4c4c4c4c4c4c4c4c
def Xu : Nat := 0x5500550055005500
def Xv : Nat := 0x55500000ffff0000
def Xw : Nat := 0x55505550fff8fff8
def Xx : Nat := 0x5551555155505550
def Xy : Nat := 0x55545550fffcfff0
def Xz : Nat := 0x55550000dddd0000
def XA : Nat := 0x5555ffff00000000
def XB : Nat := 0x555a555a55505550
def XC : Nat := 0x555d0000555f0000
def XD : Nat := 0x555f0000555d0000
def XE : Nat := 0x555f000f555d0000
def XF : Nat := 0x555f555f444c444c
def XG : Nat := 0x7770777077707770
def XH : Nat := 0x88880000aaaaaaaa
def XI : Nat := 0x888f888f88888888
def XJ : Nat := 0xa0a0a0a0a0a0a0a0
def XK : Nat := 0xa0f0a0f0a0f0a0f0
def XL : Nat := 0xaaa00000aaa00000
def XM : Nat := 0xaaa0aaa0aaa8aaa8
def XN : Nat := 0xaaa0aaa0fff0fff0
def XO : Nat := 0xaaa0aaa0ffffaaa0
def XP : Nat := 0xaaa0aaaaaaa0aaaa
def XQ : Nat := 0xaaa2aaa200000000
def XR : Nat := 0xaaa8aaa80000aaa8
def XS : Nat := 0xaaa8aaa8ffffaaa8
def XT : Nat := 0xaaaa000000000000
def XU : Nat := 0xaaaaaaa0aaa0aaa0
def XV : Nat := 0xaaaaaaaa22222222
def XW : Nat := 0xaaaaaaaaaaa80000
def XX : Nat := 0xaaaeaaaeaaaeaaae
def XY : Nat := 0xaaaf0000aaaf0000
def XZ : Nat := 0xaaafaaafaaaeaaae
def X0 : Nat := 0xbbbb0000bbbb0000
def X1 : Nat := 0xc0c0c0c0c0c0c0c0
def X2 : Nat := 0xcccc0000eeeeaaaa
def X3 : Nat := 0xcccccccc66666666
def X4 : Nat := 0xccccccccaaaaaaaa
def X5 : Nat := 0xccccccccccc8ccc8
def X6 : Nat := 0xccccccccfff0fff0
def X7 : Nat := 0xccccffccccccffcc
def X8 : Nat := 0xccccffff00000000
def X9 : Nat := 0xdddcdddcdddcdddc
def Ya : Nat := 0xdddddddd00000000
def Yb : Nat := 0xeeecaaa0eeecaaa0
def Yc : Nat := 0xeeeceeecaaa0aaa0
def Yd : Nat := 0xeeee0000eeee0000
def Ye : Nat := 0xeeeeaaaacccc0000
def Yf : Nat := 0xf000f000f000f000
def Yg : Nat := 0xfff0aaa0fffaaaa0
def Yh : Nat := 0xfff0fff0000a000a
def Yi : Nat := 0xfff0fff0aaaaaaaa
def Yj : Nat := 0xfff0fff0ccc0ccc0
def Yk : Nat := 0xfff0fff0fffcfffc
def Yl : Nat := 0xfff3fffffff0fff0
def Ym : Nat := 0xfff50000ffff0000
def Yn : Nat := 0xfff8aaa0fff8aaa0
def Yo : Nat := 0xfff8aaa8fff8aaa8
def Yp : Nat := 0xfff8fff8fffafffa
def Yq : Nat := 0xfffa0000fff00000
def Yr : Nat := 0xfffaaaaafff00000
def Ys : Nat := 0xfffaaaaaffffaaaa
def Yt : Nat := 0xfffafffafff8fff8
def Yu : Nat := 0xfffbfffbfff0fff0
def Yv : Nat := 0xfffc0000fff80000
def Yw : Nat := 0xfffcfffc5554fffc
def Yx : Nat := 0xfffcfffcaaa0aaa0
def Yy : Nat := 0xfffdfff0fffdfff0
def Yz : Nat := 0xfffdfffc55550000
def YA : Nat := 0xfffeaaaafffeaaaa
def YB : Nat := 0xffff000033330000
def YC : Nat := 0xffff0000555f0000
def YD : Nat := 0xffff0000aaaa0000
def YE : Nat := 0xffff0000cccc0000
def YF : Nat := 0xffff0000fffa0000
def YG : Nat := 0xffffffff00080008
def YH : Nat := 0xffffffff000c0000
def YI : Nat := 0xffffffff000f0000
def YJ : Nat := 0xffffffff22222222
def YK : Nat := 0xffffffff33330000
def YL : Nat := 0xffffffff55570000
def YM : Nat := 0xffffffffaaaa0000
def YN : Nat := 0xfffffffffff4fff4
def YO : Nat := 0xfffffffffffafffa

def s0_T : Nat := 0x2e2e2e2e2e2e2e2e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[Jd,Je,Jk]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0xacacacacacacacac
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[Jd,Je,Jk]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x6666666666666666
def s2_R : List Nat := [0,1]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0x1bea1bea1bea1bea
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (12336,3,[0,3],false) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (20560,3,[1,3],false) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(52428,3,[0,2,3],false),(65280,3,[2,1,0],true),(12336,3,[0,3],false),(20560,3,[1,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,s3_s_1,s3_s_2,s3_s_3,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6,7,8,9,11,12],[0,2,4,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64,128,256,512,2048,4096]
def s3_QM : List Nat := [1,4,16,1024,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 4 4 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,0,2,3,4,5,6,7,8,9,10,11,12,13,14]]
def s3_d_3 : List (List Nat) := [[Jd,Vk,VQ,Jj],[Vk,0xeaeaeaeaeaeaeaea,K2,Jj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [20]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[0x00ee00ee00ee00ee,Jd,K2,Jk,Jj],[Xu,XK,Jd,Je,Jj],[0x5544554455445544,Jd,Je,Jk,Jj],[XK,Jd,Je,Jj],[Jd,0xbbaabbaabbaabbaa,Je,Jk,Jj],[Jd,Je,Vk,Jj],[Jd,Je,VQ,Jk,Jj],[Jd,Je,0xf0c0f0c0f0c0f0c0,Jj],[Jd,Vk,K2,Jj],[Jd,VQ,K2,Jk,Jj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 18 [0x4052020201212126,66]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 10 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[Qh,Jd,Je,Jk,Jj],[Xm,Jd,Je,Jk,Jj],[KW,Jd,Jk,Jj],[Xu,Jd,Je,Jk,Jj],[Jd,Je,K2,Jk,Jj],[Jd,Je,Yf,Jk,Jj],[Jd,Je,Jk,Jj,0xffaaffaaffaaffaa],[Jd,Je,Jk,Jj,0xffccffccffccffcc],[Jd,K2,Jk,Jj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 10) (nx := s3_x_4) (decHints s3_P 70 [0x020318203013013b,0x2013751020310103,0x313130123a912020,0xb202063102123031,86481416448]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 9 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[Jd,Je,Jk,Jj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 9) (nx := s3_x_5) (decHints s3_P 14 [0x950b07a1601b812b,4]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_x_6 := toC16 s3_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_6 : 1 = s3_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 0x2ef02ef02ef02ef0
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (17476,3,[2,3],false) := mkSlice (w := 2) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (34952,3,[2,3],false) := mkSlice (w := 3) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(65280,3,[0,1,2],false),(17476,3,[2,3],false),(34952,3,[2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,s4_s_1,s4_s_2,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [16,32,64,128,512,1024,2048,8192]
def s4_QM : List Nat := [1,2,4,8,256,4096,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,3,1,4,5,6]]
def s4_d_4 : List (List Nat) := [[0x0f000f000f000f00,Jd,Je,Jk,Jj],[Jd,VN,Jk,Jj],[Jd,Je,Yf,Jk,Jj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 4 [258]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 3 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[Jd,Je,Jk,Jj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 3) (nx := s4_x_4) (decHints s4_P 7 [37044246]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 0xe8e8e8e8e8e8e8e8
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32,64,128]
def s5_QM : List Nat := [1,2,4,16]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[Jd,Je,Jk]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0x08e808e808e808e8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (255,4,[0,1,2],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(255,4,[0,1,2],false),(43690,3,[1,2,3],false),(52428,3,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,s6_s_2,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,5,6,7,11],[0,1,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,64,128,2048]
def s6_QM : List Nat := [1,2,4,16,256,512,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[3,4,5,0,1,6,2,7,8,9,10,11]]
def s6_d_2 : List (List Nat) := [[Qh,Xl,Je],[Qh,Xt,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[Qh,Xi,Jd,Je],[Qh,Xj,Jd,Je],[Qh,XJ,Jd,Je],[Qh,Jd,X1,Je],[Xl,Je,Jk,Jj],[Xt,Jd,Jk,Jj],[Jd,Je,Jk,0xff0aff0aff0aff0a],[Jd,Je,Jk,0xff0cff0cff0cff0c]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 5 [65554]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 8 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[Qh,Jd,Je,Jk],[Xi,Jd,Je,Jk,Jj],[Xj,Jd,Je,Jk,Jj],[JO,Jd,Je,Jk,Jj],[XJ,Jd,Je,Jk,Jj],[Jd,X1,Je,Jk,Jj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 8) (nx := s6_x_3) (decHints s6_P 16 [0x762841a09150230b,5]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 6 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[Jd,Je,Jk,Jj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 6) (nx := s6_x_4) (decHints s6_P 12 [0x0000032483176459]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 0x03ec03ec03ec03ec
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1285,3,[1,3],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (8738,3,[2,3],false) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(1285,3,[1,3],false),(8738,3,[2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,64,128,256,512]
def s7_QM : List Nat := [1,2,16,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2]]
def s7_d_5 : List (List Nat) := [[Jd,Je,Jk,Jj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 7 [16843010]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 0x038bec88038bec88
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (252645135,6,[0,3,4,1],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (983055,3,[0,4,1],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SliceProp true s8_R s8_T (16711680,3,[2,1,0],true) := mkSlice (w := 16) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_7 : SliceProp true s8_R s8_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_8 : SliceProp true s8_R s8_T (83887360,3,[1,4],false) := mkSlice (w := 8) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_9 : SliceProp true s8_R s8_T (570434048,3,[2,4],false) := mkSlice (w := 9) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(2863311530,7,[1,2,3,4],false),(252645135,6,[0,3,4,1],false),(4042322160,6,[0,1,3,4],false),(4278255360,6,[0,1,2,4],false),(61680,4,[0,1,3],false),(983055,3,[0,4,1],false),(16711680,3,[2,1,0],true),(3233857728,3,[0,3,4],false),(83887360,3,[1,4],false),(570434048,3,[2,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,s8_s_2,s8_s_3,s8_s_4,s8_s_5,s8_s_6,s8_s_7,s8_s_8,s8_s_9,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(4,[]),(8,[]),(6,[]),(2,[]),(0,[]),(1,[]),(7,[]),(3,[]),(0,[(1,0,3)]),(2,[(2,2,3)]),(5,[]),(0,[(2,2,3)]),(0,[(3,0,3),(3,4,2)]),(2,[(0,1,2)]),(1,[(0,1,3)]),(0,[(1,0,1)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,7,10,11,13,14,15,16,17,19,23,24,25],[0,1,2,4,5,6,8,9,12,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,128,1024,2048,8192,16384,32768,65536,131072,524288,8388608,16777216,33554432]
def s8_QM : List Nat := [1,2,4,16,32,64,256,512,4096,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 17 17 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,7,4,6,8,11,17,18,5,19,9,10,20],[22,23,26,27,12,15,21,24,25,28,33,37,13,14,16,29],[30,31,32,34,35,36,38]]
def s8_d_5 : List (List Nat) := [[Qf,Xk,Je,Jk,Jc],[Qz,Jd,VO,Je,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 4 [16905]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 2 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[0x0000330000003300,Jd,Je,Jk,Jj,Jc],[Qf,Qz,Jd,Je,Jj,Jc],[Qf,Kl,Jd,Je,Jk,Jj],[Qf,Jd,VN,Je,Jk,Jc],[Qf,Jd,Je,X7,Jk,Jj,Jc],[Qf,Jd,Je,Jk,Jj,QZ],[Qf,Jd,Je,VR,Jj,Jc],[0x00aaaaaa00aaaaaa,Je,Jk,Jj,Jc],[Xk,Je,Jk,Jj,Jc],[Qz,Kl,Jd,Je,Jj,Jc],[Qz,Jd,Je,VS,Jj,Jc],[Qz,Jd,Je,Jj,Jc,QZ],[Va,Je,Jk,Jj,Jc],[Jd,VO,Je,Jk,Jj,Jc],[Jd,VO,Je,Jk,Jc],[Jd,Je,X7,Jk,Jj,Jc],[Jd,Je,Jk,VS,Jj,QZ],[Jd,Je,Jk,0xff00cc00ff00cc00,Jj,Jc],[Jd,Je,Jk,Jj,0xffccccccffcccccc,Jc],[Jd,Je,Jk,Jj,Jc,0xffffcc00ffffcc00],[Jd,Je,VR,Jj,Jc,QZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 2) (nx := s8_x_5) (decHints s8_P 127 [0x010108101080401b,0x80190ab03130103b,0x0101031010303020,0x1210492012120101,0x048010208101a810,0x10401c1080121201,0x301030143030240a,0x1010132010103802,64]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 21 = s8_d_6.length := rfl
def s8_d_7 : List (List Nat) := [[0x0000cccc0000cccc,Jd,Je,Jk,Jj,Jc],[Qf,Jd,Je,Jk,Jj,Jc],[Qz,Jd,Je,Jj,Jc],[Xm,Jd,Je,Jk,Jj,Jc],[Kl,Jd,Je,Jk,Jj,Jc],[Jd,VN,Je,Jk,Jj,Jc],[Jd,Jw,Je,Jk,Jj,Jc],[Jd,Je,Jk,VS,Jj,Jc],[Jd,Je,Jk,Jj,Jc,QZ],[Jd,Je,VR,Jj,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := levelStep_fast (nl := 21) (nx := s8_x_6) (decHints s8_P 167 [0x9b010102b06050bc,0x09b712120937cbb0,0x21b15b304b7a26b1,0xb02020652713b23b,0x4329010102a8b7be,0x5c1712b14c210b10,0xb01b10107b10106c,0x20ab01ac0605db00,0x02010106054b02c3,0x7109c8b10cb120b1,0x1010eb0c42b17fb1,0x8c5b3fb123124103,0xb01510c063c50940,6]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_x_7 := toC16 s8_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_7 : 10 = s8_d_7.length := rfl
def s8_d_8 : List (List Nat) := [[Jd,Je,Jk,Jj,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 10) (nx := s8_x_7) (decHints s8_P 24 [0x4b75b1b67b560b8b,0xcb5656576bb9db6b,167]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
def s8_x_8 := toC16 s8_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_8 : 1 = s8_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 0x01effeee01effeee
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1431655765,7,[1,2,3,4],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(1431655765,7,[1,2,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24],[0,4,8,20,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,4194304,8388608,16777216]
def s9_QM : List Nat := [1,16,256,1048576,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1]]
def s9_d_7 : List (List Nat) := [[Jd,Je,Jk,Jj,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1]) s9_cfg (LevelN_nil true s9_T 6) rfl rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_7 : 1 = s9_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 0x03abfca803abfca8
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (858993459,6,[0,3,4,2],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(858993459,6,[0,3,4,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,5,7,10,11,12,13,14,15,16,17,19,21,23,24,25],[0,1,2,4,6,8,9,18,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,32,128,1024,2048,4096,8192,16384,32768,65536,131072,524288,2097152,8388608,16777216,33554432]
def s10_QM : List Nat := [1,2,4,16,64,256,512,262144,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_6 : List (List Nat) := [[Jd,Je,Jk,Jj,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1]) s10_cfg (LevelN_nil true s10_T 5) rfl rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 1 = s10_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 0x00a8fea800a8fea8
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(858993459,6,[0,2,3,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5,7,9,10,11,12,13,14,15,19,21,23],[0,1,2,4,6,8,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,128,512,1024,2048,4096,8192,16384,32768,524288,2097152,8388608]
def s11_QM : List Nat := [1,2,4,16,64,256,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1]]
def s11_d_6 : List (List Nat) := [[Jd,Je,Jk,Jj,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1]) s11_cfg (LevelN_nil true s11_T 5) rfl rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 1 = s11_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def stop_T : Nat := 0x55530003fff8aaa0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,1,9),(4,3,19),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,9,[4,2,1,0,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,9,[4,3,1,0,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446462603027742720,8,[2,3,1,0,5],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3689348814741910323,7,[4,2,3,0,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (14757395258967641292,7,[4,2,3,0,5],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (71776119077928960,7,[2,1,0,5],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1085086035472220160,7,[3,1,0,5],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14355442858917939,6,[4,0,5,2],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (47851476196393130,6,[4,2,1,5],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (57421771435671756,6,[2,4,0,5],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (217020518514230019,6,[4,0,5,3],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (723401728380766730,6,[4,3,1,5],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (868082074056920076,6,[3,4,0,5],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (13369548,4,[0,2,4],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (23925738092625920,3,[1,2,4],true) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (71776119061217280,3,[0,1,2],true) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (72340172838076673,3,[4,5,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (868068828377776128,3,[3,0,5],false) := mkSlice (w := 18) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3458817291183992832,3,[4,0,5],false) := mkSlice (w := 12) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (13835269164735971328,3,[4,0,5],false) := mkSlice (w := 14) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (146028888098,3,[2,5],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (2207613190658,3,[3,5],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (2814749767761920,3,[1,5],false) := mkSlice (w := 17) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (9570149210390528,3,[2,5],false) := mkSlice (w := 17) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(71777214294589695,9,[4,2,1,0,5],false),(1085102592571150095,9,[4,3,1,0,5],false),(18446462603027742720,8,[2,3,1,0,5],false),(3689348814741910323,7,[4,2,3,0,5],false),(14757395258967641292,7,[4,2,3,0,5],false),(71776119077928960,7,[2,1,0,5],false),(1085086035472220160,7,[3,1,0,5],false),(14355442858917939,6,[4,0,5,2],false),(47851476196393130,6,[4,2,1,5],false),(57421771435671756,6,[2,4,0,5],false),(217020518514230019,6,[4,0,5,3],false),(723401728380766730,6,[4,3,1,5],false),(868082074056920076,6,[3,4,0,5],false),(13369548,4,[0,2,4],false),(202116108,4,[0,3,4],false),(23925738092625920,3,[1,2,4],true),(71776119061217280,3,[0,1,2],true),(72340172838076673,3,[4,5,3],false),(868068828377776128,3,[3,0,5],false),(3458817291183992832,3,[4,0,5],false),(13835269164735971328,3,[4,0,5],false),(146028888098,3,[2,5],false),(2207613190658,3,[3,5],false),(2814749767761920,3,[1,5],false),(9570149210390528,3,[2,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(23,[]),(22,[]),(13,[]),(15,[]),(19,[]),(12,[]),(7,[]),(11,[]),(24,[]),(17,[]),(5,[]),(20,[]),(16,[]),(4,[(2,3,4),(1,1,2)]),(18,[]),(3,[(1,1,2),(0,5,3)]),(4,[(2,0,3),(1,1,2)]),(4,[(1,1,2),(0,5,3)]),(2,[(1,0,1),(1,5,2)]),(5,[(3,0,3),(3,4,2)]),(4,[(1,1,2),(2,5,3)]),(2,[(1,0,1),(1,5,2),(0,3,6)]),(2,[(1,0,1),(1,5,4)]),(4,[(1,1,2),(0,5,0)]),(2,[(1,0,1),(3,5,4)]),(14,[]),(8,[]),(4,[(2,3,4),(1,1,2),(2,6,3)]),(4,[(1,1,2),(0,5,3),(3,6,0)]),(4,[(2,3,4)]),(4,[(1,1,2),(2,5,3),(1,6,4)]),(3,[(1,1,2),(0,5,4)]),(6,[]),(5,[(1,0,1),(0,4,3)]),(2,[(2,3,4),(1,0,1)]),(9,[]),(3,[(1,1,2),(2,5,4)]),(4,[(2,3,4),(1,1,2),(0,6,3)]),(4,[(0,0,3),(1,1,2)]),(4,[(2,3,4),(2,0,3),(1,1,2)]),(2,[(2,3,4)]),(2,[(0,3,4),(1,0,1)]),(4,[(2,3,4),(1,1,2),(0,6,3),(3,7,0)]),(0,[(0,3,4),(3,5,0)]),(0,[(3,1,3),(2,5,4)]),(1,[(2,3,4)]),(4,[(1,1,2),(2,0,3),(1,6,4)]),(2,[(1,0,1),(3,5,2)]),(10,[]),(4,[(2,3,4),(0,0,3),(1,1,2)]),(1,[(0,3,4)]),(2,[(1,0,1),(1,5,2),(0,3,6),(0,6,4)]),(2,[(1,0,1),(1,5,2),(2,6,4)]),(0,[(2,3,4)]),(21,[]),(2,[(1,0,1),(1,2,4)]),(2,[(3,2,4),(1,0,1)]),(0,[]),(2,[(1,0,1),(1,5,2),(0,3,6),(1,7,5)]),(0,[(3,1,4),(3,5,3)]),(2,[(0,3,4)]),(4,[(2,0,3)]),(2,[(1,0,1),(1,2,4),(3,5,6)]),(1,[]),(2,[(1,0,1),(3,2,4),(1,6,5)]),(0,[(2,3,4),(3,1,4)]),(0,[(2,3,4),(1,5,1)]),(1,[(2,3,4),(0,0,3)]),(0,[(0,3,4)]),(0,[(0,3,4),(1,1,4)]),(0,[(3,1,2),(3,1,4),(3,6,3)]),(0,[(2,3,4),(3,2,4)]),(4,[(0,0,3),(1,1,2),(3,5,6)]),(0,[(2,3,4),(0,1,3),(3,6,0)]),(1,[(2,3,4),(1,2,4)]),(0,[(3,1,4),(3,5,0)]),(0,[(0,1,3),(1,5,4)]),(0,[(0,3,4),(1,5,1)]),(0,[(0,1,3),(3,5,0)]),(2,[(1,2,4)]),(0,[(2,3,4),(0,0,3)]),(0,[(1,1,4),(0,5,3)]),(0,[(3,1,2),(3,1,4)]),(0,[(1,1,2),(1,1,4)]),(0,[(3,1,2),(1,1,4)]),(0,[(2,3,4),(0,1,3)]),(0,[(2,3,4),(3,1,2)]),(4,[(2,3,4),(0,0,3),(1,1,2),(3,6,7)]),(2,[(3,2,4)]),(2,[(1,0,1),(1,2,4),(0,6,3)]),(0,[(2,3,4),(1,1,4)]),(0,[(3,1,2),(0,3,4)]),(0,[(2,3,4),(1,1,2)]),(1,[(2,3,4),(3,2,4)]),(1,[(0,3,4),(3,5,0)]),(2,[(1,2,4),(0,5,3)]),(0,[(2,3,4),(1,2,4)]),(0,[(2,1,4)]),(0,[(3,1,4)]),(0,[(1,1,4)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(3,1,2)]),(0,[(0,1,4)]),(0,[(1,1,2)]),(4,[(0,0,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,7,9,11,13,15,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,48,49,52,54,56,58,60,62],[0,1,2,3,4,6,8,10,12,14,16,17,18,34,35,36,37,38,39,40,41,42,43,44,45,46,47,50,51,53,55,57,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,128,512,2048,8192,32768,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,281474976710656,562949953421312,4503599627370496,18014398509481984,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,16,64,256,1024,4096,16384,65536,131072,262144,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,1125899906842624,2251799813685248,9007199254740992,36028797018963968,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 106 106 34359738367 29 35 34359738368 (ofL [34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,3,4,8,9,5,6,11,12,7,14,10,13,25],[15,17,18,54,19,20,16,21,22,24,23,36,31,48,35,28],[34,29,30,41,27,38,26,33,37,40,47,117,44,112,118,123],[56,114,120,121,39,110,111,116,43,46,52,107,109,115,122,106],[108,152,153,163,170,49,55,60,119,149,165,169,188,204,206,32],[42,113,125,132,143,151,161,222,124,126,131,141,145,154,155,160],[164,166,168,175,181,187,208,223,224,135,137,138,139,142,144,159],[162,167,182,183,190,203,213,227,242,254,263,58,61,129,130,133],[140,147,157,171,172,173,174,177,178,180,189,192,193,195,196,207],[209,218,219,225,233,259,276,299,305,307,313,51,127,128,134,148],[156,176,191,194,197,198,205,210,214,217,220,226,228,232,234,241],[243,244,245,255,257,274,277,278,280,290,300,301,302,303,309,311],[316,339,439,136,146,150,158,185,186,199,211,212,215,221,229,230],[231,236,237,240,246,252,253,256,258,260,262,264,267,269,270,275],[279,281,287,288,289,292,296,298,306,310,312,315,317,394,414,526],[64,65,66,179,184,200,201,202,216,235,239,250,261,266,283,285],[304,318,342,372,378,390,452,508,517,519,525]]
def stop_d_2 : List (List Nat) := [[Jf,Qr,Jz]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_2 : 1 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[Jf,Jo,Qr,Ja],[Jf,K5,Jg,Jh],[Jf,QB,Jg,Jh],[Jf,Jp,Jz,JP],[Jf,J5,Ja,Jz],[Jf,J9,Jw,Jz],[VD,JG,Jg,Jb],[Ju,Jq,JF,Jh],[Kr,Jq,JF,Jb],[Qj,Ja,JF,Kq],[Jp,Ja,JF,J2],[Jp,Ja,JF,Kq],[Ks,K9,Jg,Jb],[Q8,Ja,JF,Jb],[J8,Yg,Jg,Jb],[Jm,Kv,K3,Jb],[Qr,Jd,Jz,Jb],[Kg,JF,Jc,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 5 [0x00040f040f40f00f]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 18 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[KF,Jd,JS,Jz,Jc],[JX,Ju,Jg,Jc,Jh],[JX,Kr,Jg,Jc,Jb],[JX,QO,Ja,Jg,Jc],[JX,KR,Ja,Jc,Jb],[JX,JE,Ja,Jg,Jb],[Ke,Jl,Ks,Je,Ja],[Ke,Ks,Ja,Jg,Jb],[Jf,Jv,KZ,Je,Ja],[Jf,0x0003000300080008,Jd,Ja,Jc],[Jf,Ji,Jl,J5,Ja],[Jf,Ji,JY,Ja,Jh],[Jf,Ji,JI,Ja,Jh],[Jf,Ji,J5,Ja,Jh],[Jf,Jl,K5,Je,Ja],[Jf,Jl,QB,Je,Ja],[Jf,Jl,KX,Je,Jc],[Jf,Jl,JY,Je,Ja],[Jf,Jl,J5,Je,Ja],[Jf,Jl,Jn,Je,JZ],[Jf,Qy,Jp,Je,Ja],[Jf,JN,XD,Je,Ja],[Jf,JN,JE,Je,Ja],[Jf,JN,Jd,Vn,Jc],[Jf,Jo,Jp,Ja,JP],[Jf,Jo,J5,Ja],[Jf,Jo,J9,Jw,Ja],[Jf,KV,JY,Je,Ja],[Jf,K5,Kz,Je,Ja],[Jf,K5,Je,Ja,Jh],[Jf,QB,Je,Ja,Jh],[Jf,QB,Ja,Jg,Jb],[Jf,Ju,Jq,Jg,Jh],[Jf,KX,Jg,Jc,Jb],[Jf,KY,Jg,Jc,Jh],[Jf,Kr,Jq,Jg,Jb],[Jf,Qj,Ja,Jg,Kq],[Jf,Jp,Jw,Ja,Jz],[Jf,Jp,Je,Vj,Ja],[Jf,Jp,Ja,Jg,J2],[Jf,Jp,Ja,Jg,Kq],[Jf,Jp,K9,Jg,Jb],[Jf,JY,Ja,Jg,Jb],[Jf,JY,Ja,Jg,Jh],[Jf,QO,Ja,Jg,Jc],[Jf,Q8,Ja,Jg,Jb],[Jf,J5,Ja,JJ],[Jf,J5,Ja,JJ,Jb],[Jf,J5,Ja,Jg,Jb],[Jf,XC,Je,Ja,Jz],[Jf,JE,Je,Ja,Jz],[Jf,KZ,Je,JA,Ja],[Jf,QC,Je,JA,Ja],[Jf,Jn,JZ,Jg,Jb],[Jf,J9,Je,Ja,J2],[Jf,J9,Je,K9,Jb],[Jf,J9,Je,Jz,Jc],[Jf,VG,Je,Ja,Jb],[Jf,J0,Ja,Jz,Jc],[Jf,Qr,Je,Ja,Jb],[Jf,KD,Jw,Ja,Jb],[Jf,KD,Ja,Jq,Jb],[Jf,Jd,JZ,Jg,Jh],[Jf,Jd,Ja,0xfff3fff3fff8fff8,Jc],[Jf,Jd,VT,Jz,Jc],[Jf,Jd,Jz,JR,Jc],[Jf,Jd,Jz,JP,Jc],[Jf,Kg,Ja,Jq,Jb],[Jf,Kg,Jg,Jc,Jh],[Jf,Kz,Je,JA,Ja],[Jf,Kz,Je,JC,Jc],[Jf,Kz,Jg,Jc,Jh],[Kf,Jd,JS,Jz,Jc],[JB,Jm,Kv,Jg,Jb],[Jv,KB,Jm,Ja,Jb],[KG,Ju,Jg,Jc,Jh],[KG,Kr,Jg,Jc,Jb],[KG,KR,Ja,Jc,Jb],[KG,JE,Ja,Jg,Jb],[Xb,Jd,Ja,Jr,Jb],[0x00030003aaa8aaa8,Jm,Ja,Jc,JT],[Qp,J5,Ja,JJ,Jb],[Ji,Kw,Jd,Jc,JK],[Ji,XE,Jd,Ja,Jb],[Ji,Jd,JF,Jc,Jh],[KB,Ka,Jm,Ja,Jb],[KB,Jm,Jc,Jb,Jh],[KB,Jd,Ja,KE,Jb],[KB,Jd,Ja,Jb,Kq],[KB,Jd,Jq,Jb,Jh],[KB,Jd,Jr,Jc,Jh],[Xe,Jd,Jq,Jr,Jb],[Jl,J5,Jd,Ja,JJ],[Jo,Xw,Jd,Ja,Jc],[Jo,Xy,Jd,Ja,Jc],[Jo,Qr,Jd,Ja,Jb],[VD,KX,Je,Ja,Jb],[VD,JG,Je,Ja,Jb],[K5,Js,Je,Ja,Jb],[K5,Jd,Jg,Jb,Jh],[Ju,Jm,Jr,Jc,Jh],[Ju,Jd,Jq,Jr,Jh],[Ju,Je,JF,Jc,Jh],[Ju,Ja,Jq,JF,Jb],[Ju,JF,Jg,Jc,Jh],[KX,JY,Je,Ja,Jb],[KX,JG,Jg,Jc,Jb],[Kr,Jm,Jr,Jc,Jb],[Kr,Jd,Jq,Jr,Jb],[Kr,JF,Jg,Jc,Jb],[Kr,Jg,Jc,Jb,JT],[Qj,Jd,Ja,Jr,Kq],[Qj,Ja,Jq,JF,Jb],[QL,Ja,Jq,Jr,Jb],[Jp,Jm,Ja,KE,Jb],[Jp,Jm,Qb,Jg,Jb],[Jp,Jd,Jz,JP,Jb],[Jp,K1,Jw,Ja,Jb],[Jp,Jw,Ja,JF,Jb],[Jp,Ja,Jq,JF,Jb],[JY,Jm,Ja,Jg,Jb],[JY,JG,J4,Jg,Jb],[JY,Jd,J3,Jg,Jb],[JI,J8,Ja,Jg,Jb],[Ks,Je,Ja,K9,Jb],[Kb,Jm,Ja,KE,Jb],[Kb,Jm,Qb,Jg,Jb],[Kb,Jm,Qv,Jg,Jb],[Kb,Ja,JF,Jc,Jb],[0x55570000555f0000,Jm,Ja,Jg,Jb],[QO,Jm,Ja,Jr,Jc],[Q8,Jd,Ja,Jr,Jb],[KR,Ja,JF,Jc,Jb],[KR,Ja,Jc,Jb,JT],[J5,Jd,Ja,JJ,Jh],[J5,Jd,Ja,Jz,Jb],[J5,Jd,Ja,Jr,Jb],[KK,J8,Ja,Jg,Jb],[JE,Jm,Ja,Jr,Jb],[JE,Je,Ja,JF,Jb],[JE,Ja,JF,Jg,Jb],[JE,Ja,Jg,Jb,JT],[XE,Jd,Je,Ja,Jb],[Jn,Jm,Kv,Jg,Jb],[Jn,JZ,Jg,Jb],[Jn,Ja,Jq,JF,Jb],[J8,Je,Yg,Ja,Jb],[J8,Jy,Jg,Jb],[Js,Je,JA,Ja,JL],[Js,Je,JA,Ja,J1],[Js,Ja,Ku,JJ,Jc],[J9,Jd,Jw,Jz,Jb],[Ka,Ja,Jq,JF,Jb],[Ka,Ja,JF,Jc,Jb],[Kc,Je,Jy,QU,Jb],[Kc,Je,Ja,Yn,Jb],[Kc,Je,Yn,JP,Jb],[Kc,Ja,Jq,Jr,Jb],[Jm,Jy,Ja,KE,Jb],[Jm,Ja,VU,Jc,Jb],[Jm,Ja,Kv,Jr,Jb],[Jm,Ja,Kd,Jr,Jb],[Jm,Ja,Jr,Jc,YG],[Jm,Ja,Jr,Jc,JL],[Jm,Ja,Jr,Jc,JM],[Jm,Ja,Jr,Jc,QG],[Jm,Ja,Jr,Jc,Kj],[Jm,Ja,VX,Jc,Jb],[Jm,Ja,Qn,Jc,Jb],[Jm,Ja,Qn,Jc,JL],[Jm,Ja,QV,Jc,Jb],[Jm,Ja,JF,Jc,JT],[Jm,Ja,JF,Jc,Jh],[Jm,Ja,Yw,Jc,Jb],[Jm,Ja,Yx,Jc,Jb],[Jm,Ja,VY,Jc,Jb],[Jm,Qb,Jr,Jc,Jb],[Jm,JR,K3,Jc,Jb],[0xaaa8fffcaaa0fffc,Jd,Ja,Jg,Jb],[KD,Jd,Ja,KE,Jb],[KD,Jd,Qb,Jg,Jb],[KD,Ja,JF,Jc,Jb],[Jx,Ja,Jq,JF,Jb],[Jt,Jd,Jz,JR,Jc],[Jt,Jd,Jz,JP,Jc],[0xaaaaaaaa0008aaa8,Ja,Jg,Jc,Jb],[JG,Kd,Jg,Jb],[Jd,Je,0xfff00000555a0000,Vm,Jb],[Jd,Je,JZ,Yh,Jb],[Jd,Je,JZ,Vm,Jb],[Jd,Ja,Kv,Jr,Jb],[Jd,Ja,Yv,Jr,Jb],[Jd,Ja,Jq,Jr,YH],[Jd,Ja,Jq,Jr,JL],[Jd,Ja,Jq,Jr,Vo],[Jd,Ja,Jq,Jr,JM],[Jd,Ja,Jq,Jr,QG],[Jd,Ja,Jq,Jr,Kj],[Jd,Ja,Jq,VX,Jb],[Jd,Ja,Jq,Qn,Jb],[Jd,Ja,Jq,Qn,JL],[Jd,Ja,Jq,QV,Jb],[Jd,Ja,Jq,QV,Vo],[Jd,Ja,Jq,JF,Jh],[Jd,Ja,Jq,JF,Kq],[Jd,Ja,Jq,VY,Jb],[Jd,Ja,Jr,Jc,QG],[Jd,Ja,JF,Jc,J2],[Jd,Ja,JF,Jc,Kq],[Jd,Qb,Jq,Jr,Jb],[Kg,Ja,JF,Jc,Jb],[Kg,Ja,Jc,Jb,JT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 18) (nx := stop_x_3) (decHints stop_P 105 [0x3d051f21750dfd1f,0x0f110f351f0ad51f,0xf50f000fbd51fad4,0xf750df6d50f61f50,0xd0f3d0dcd10fbd20,0xdbd51f151fad151f,0x58d00f4d10f40f0a,0x1f200f2d40f130f6,0xf20f26d02d61f4d6,0xf33d02d0dcd10f30,0x0f40104fd0fad0d0,0x4f01b6dbd417d7dd,0xd6d08d2406f04f00,0x004d0dcd20f61f42]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 212 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[Kk,Jf,Jl,Ju,Je,Jc],[Kk,Jf,Ju,Jg,Jc,Jb],[Kk,Jf,KM,Je,Ja,Jc],[1431764992,Jm,Ja,Jg,Jc,Jb],[KF,Jf,Jd,Ja,Jz,Jc],[KF,Jo,Jd,JS,Ja,Jc],[KF,Jd,Ja,JF,Jc,Jb],[QH,Jd,Je,JZ,JC,Jb],[Qc,Ji,Jl,Jd,Ja,Jc],[Qc,Ji,Jd,Ja,Jc,Jh],[Qc,Jl,Jd,Je,Ja,Jc],[Qc,Jd,Ja,JJ,Jc,Jb],[Qc,Jd,Ja,Jg,Jc,Jb],[2863136768,Jm,Ja,Jg,Jc,Jb],[JX,Ju,Je,Ja,Jc,Jb],[JX,Ju,Ja,Jg,Jc,Jb],[JX,KC,Jm,Ja,Jc,Jb],[JX,Jp,Ja,Jg,Jc,Jb],[JX,Kb,Je,Ja,Jc,Jb],[JX,Kb,Ja,Jg,Jc,Jb],[JX,Jn,Ja,Jg,Jc,Jb],[JX,Ka,Ja,Jg,Jc,Jb],[JX,Jm,Ja,JF,Jc,Jb],[JX,Jm,Ja,Jg,Jc,JT],[JX,Jm,Ja,Jg,Jc,Jh],[JX,Jx,Ja,Jg,Jc,Jb],[JX,Jd,Ja,JF,Jc,Jb],[JX,Jd,Ja,Qo,Jc,Jb],[JX,Jd,Ja,Jg,Jc,JT],[JX,Jd,Ja,Jg,Jc,Jh],[2863202300,Jd,Ja,Jg,Jc,Jb],[Ke,Jf,Jl,Jp,Je,Ja],[Ke,Jf,Jp,Ja,Jg,Jb],[Ke,Jf,J9,Je,Ja,Jb],[Ke,Ks,Je,Ja,Jb],[Ke,Jm,Ja,Jg,Jc,Jb],[Jf,Kf,Jd,Ja,Jz,Jc],[Jf,Jv,Jl,Jp,Je,Ja],[Jf,Jv,Jp,Ja,Jg,Jb],[Jf,Jv,J9,Je,Ja,Jb],[Jf,0x000055500000fffa,KY,Je,Ja,Jb],[Jf,Q3,Jn,Je,JC,Jb],[Jf,Q3,Js,Je,Ja,Jb],[Jf,Ji,Jl,Js,Ja,Jc],[Jf,Ji,Jl,J0,Ja,Jc],[Jf,Ji,Jl,Jd,JA,Ja],[Jf,Ji,Jl,Jd,Jc,Jh],[Jf,Ji,JN,Jd,Ja,Jc],[Jf,Ji,KY,Ja,Jc,Jb],[Jf,Ji,JI,Ja,Jb],[Jf,Ji,Ks,Ja,Jc,Jb],[Jf,Ji,Qk,Ja,Jc,Jb],[Jf,Ji,J5,Ja,Jb],[Jf,Ji,JE,Ja,Jb],[Jf,Ji,J0,Ja,Jc,Jh],[Jf,Ji,Jt,Ja,Jc,Jh],[Jf,Ji,JG,Ja,Jc,Jh],[Jf,Ji,Jd,Ja,Jz,Jc],[Jf,Ji,Jd,JC,Jc,Jh],[Jf,Ji,Jd,Jg,Jc,Jh],[Jf,Ji,KM,Ja,Jc],[Jf,JW,Ks,Je,Ja,Jb],[Jf,Jl,VC,Je,JA,Ja],[Jf,Jl,Ju,Je,JA,Ja],[Jf,Jl,Ju,Je,Jc,Jh],[Jf,Jl,KY,Je,Ja,Jc],[Jf,Jl,Jp,Jw,Je,Ja],[Jf,Jl,Jp,Je,JA,Ja],[Jf,Jl,Ks,Je,Ja,Jc],[Jf,Jl,KK,Je,Ja,Jc],[Jf,Jl,JE,Je,Ja],[Jf,Jl,JE,Je,Ja,Jb],[Jf,Jl,KZ,Je,Ja,Jc],[Jf,Jl,QC,Je,Ja,Jc],[Jf,Jl,K0,Je,JA,Ja],[Jf,Jl,K0,Je,Ja,Jc],[Jf,Jl,Jn,Je,JA,Ja],[Jf,Jl,Jn,Je,JC,Jc],[Jf,Jl,J0,Je,Ja,Jc],[Jf,Jl,Jx,Je,JA,Ja],[Jf,Jl,Jx,Je,Ja,Kp],[Jf,Jl,KS,Je,Ja,Jc],[Jf,Jl,JG,Je,Ja,Jc],[Jf,Jl,Jd,Je,JZ,Ja],[Jf,Jl,Kz,Je,Ja,Jc],[Jf,Q7,Jd,Je,Ja,Jc],[Jf,Qy,Jd,Je,Ja,Jc],[Jf,JN,Ju,Je,Ja,Jc],[Jf,JN,Jp,Je,Ja,Jc],[Jf,JN,Jn,Je,Ja,Jc],[Jf,JN,Vc,Je,Ja,Jc],[Jf,JN,Jx,Je,Ja,Jc],[Jf,JN,Jd,KP,Ja,Jc],[Jf,JN,XZ,Je,Ja,Jc],[Jf,0x000f000f88888888,Jd,Je,Ja,Jc],[Jf,0x000f000f888c888c,Jd,Je,Ja,Jc],[Jf,Jo,KY,Je,Ja,Jc],[Jf,Jo,Jp,Jw,Ja],[Jf,Jo,Jp,Jw,Ja,Jb],[Jf,Jo,Ks,Je,Ja,Jc],[Jf,Jo,JE,Je,Ja],[Jf,Jo,JE,Je,Ja,Jb],[Jf,Jo,J9,Je,Ja,Jc],[Jf,Jo,J0,Ja,Jc],[Jf,Jo,Jd,Ja,VT,Jc],[Jf,Jo,Jd,Ja,JR,Jc],[Jf,Jo,Jd,Ja,JP,Jc],[Jf,KV,QN,Je,Ja,Jc],[Jf,KV,JG,Je,Ja,Jc],[Jf,Xq,Jd,Ja,Jc],[Jf,0x33333333bbb0bbb0,Jd,Je,Ja,Jc],[Jf,VA,Jd,Je,Ja,Jc],[Jf,VB,Jd,Je,Ja,Jc],[Jf,J7,JE,Ja,Jb],[Jf,QB,KY,Je,Ja,Jb],[Jf,QB,Je,Ja,Jb],[Jf,Ju,Je,Ja,Jz,Jc],[Jf,Ju,Je,JC,Jc,Jh],[Jf,Ju,Je,Jg,Jc,Jh],[Jf,Ju,Ja,Jq,Jg,Jb],[Jf,Ju,Jg,Jc,Jb,Jh],[Jf,Ju,Jg,Jc,Jh],[Jf,KX,Je,Ja,Jc,Jb],[Jf,KX,Je,JC,Jc,Jb],[Jf,0x5550555077727772,Je,Ja,Jc,Jb],[Jf,Qq,Je,JC,Jc,Jb],[Jf,KY,Je,Ja,Jc,JD],[Jf,KY,Je,Ja,Jc,Jh],[Jf,KY,Ja,Jg,Jc,Jb],[Jf,Kr,Jg,Jc,Jb],[Jf,0x5550fff0fffafffa,Je,Ja,Jc,Jb],[Jf,Xx,Je,Ja,Jz,Jc],[Jf,Qj,Ja,Jq,Jg,Jb],[Jf,Jp,Jw,Je,Ja,Jh],[Jf,Jp,Jw,Ja,Jg,Jb],[Jf,Jp,Je,Ja,K9,Jb],[Jf,Jp,Je,Ja,J6,Jb],[Jf,Jp,Je,Ja,Jz,Jc],[Jf,Jp,Je,Ja,JP,Jb],[Jf,Jp,Je,Ja,J2],[Jf,Jp,Ja,Jq,Jg,Jb],[Jf,JY,Je,Ja,Jb],[Jf,JY,Je,Ja,Jh],[Jf,JI,Ks,Je,Ja,Jb],[Jf,JI,Vd,Je,Ja,Jb],[Jf,JI,Je,JS,Ja,Jb],[Jf,JI,Je,Ja,JC,Jb],[Jf,JI,Je,Ja,Qa,Jb],[Jf,JI,Je,Ja,Jh],[Jf,Ks,Ja,Jg,Jc,Jb],[Jf,Kb,Ja,Jg,Jc,Jb],[Jf,KR,Ja,Jg,Jc,Jb],[Jf,KR,Ja,Jc,Jb],[Jf,J5,Je,Ja,Jb],[Jf,JE,KL,Je,Ja],[Jf,JE,Je,Ja,JC,Jb],[Jf,JE,Je,Ja,Jg,Jb],[Jf,JE,Je,Ja,JM],[Jf,JE,Je,Ja,JD],[Jf,JE,Je,Ja,Jh],[Jf,JE,Ki,Ja,Jb],[Jf,JE,Ja,Jg,Jb],[Jf,KZ,Je,Ja,Jc,Jb],[Jf,QC,Je,Ja,Jc],[Jf,JO,Jd,Ja,Jz,Jc],[Jf,XI,Jd,Je,Ja,Jc],[Jf,Jn,Je,JZ,Ja,Jb],[Jf,Jn,Je,JZ,JC,Jb],[Jf,Jn,Je,JA,Ja,Jb],[Jf,Jn,Je,Ja,Jz,Jc],[Jf,Jn,Je,Ja,Jq,Jb],[Jf,Jn,Ja,Jq,Jg,Jb],[Jf,Jn,JC,Jg,Jc,Jb],[Jf,Js,Je,JZ,Ja,Jb],[Jf,J9,Jw,Je,Ja,Jb],[Jf,J9,Je,Ja,Jc,JD],[Jf,J9,Je,JC,Jc,Jb],[Jf,0xaaa0fff0aaaafffa,Je,Ja,Jc,Jb],[Jf,Ve,Je,Ja,Jz,Jc],[Jf,J0,Ja,JJ,Jc],[Jf,J0,Ja,JJ,Jc,Jb],[Jf,J0,Ja,Jg,Jc,Jb],[Jf,Ka,Ja,Jq,Jg,Jb],[Jf,Ka,Ja,Jg,Jc,Jb],[Jf,Jm,Ja,JF,Jc,Jb],[Jf,Jm,Ja,Jg,Jc,JT],[Jf,Jm,Ja,Jg,Jc,Jh],[Jf,KD,Je,Ja,Jc,Jb],[Jf,KD,Ja,Jg,Jc,Jb],[Jf,Jx,Je,QD,Ja,Jb],[Jf,Jx,Je,Ja,Jz,Jc],[Jf,Jx,Ja,Jq,Jg,Jb],[Jf,Jx,Ja,Jg,Kp,Jb],[Jf,Jt,Je,JZ,Ja,Jb],[Jf,KS,Ja,Jg,Jc,Jb],[Jf,JG,Ja,Jg,Jc,Jb],[Jf,JG,Ja,Jg,Jc,Jh],[Jf,Jd,Jw,Ja,Jz,Jc],[Jf,Jd,Je,Vj,Ja,Jc],[Jf,Jd,Je,JZ,Ja,Jh],[Jf,Jd,Je,JZ,JC,Jh],[Jf,Jd,Je,JA,Ja,Jh],[Jf,Jd,Je,JS,Jz,Jc],[Jf,Jd,Je,Ja,Yl,Jc],[Jf,Jd,Je,Ja,Jq,Jh],[Jf,Jd,Je,JC,Jz,Jc],[Jf,Jd,JZ,Ja,Jg,Jb],[Jf,Jd,Ja,JJ,Jc,JK],[Jf,Jd,Ja,Jq,JF,Jb],[Jf,Jd,Ja,Jq,Jg,Jh],[Jf,Jd,Ja,Jq,Jg,Kq],[Jf,Jd,Ja,Vn,Jc,JD],[Jf,Jd,Ja,Jg,Jc,JK],[Jf,Jd,Ja,Jg,Jc,Km],[Jf,Jd,Ja,Jg,Jc,JT],[Jf,Jd,Ja,Jg,Jc,J2],[Jf,Jd,Ja,Jg,Jc,Kq],[Jf,Jd,K9,Jg,Jc,Jb],[Jf,Jd,JC,Jg,Jc,Jh],[Jf,Kg,Ja,Jg,Jc,Jb],[Jf,Kg,Ja,Jc,Jb],[Jf,KM,Je,Ja,JC,Jc],[Jf,VM,Je,Ja,Jc],[Jf,VM,Je,Ja,Jc,Jb],[Jf,Kz,Je,Ja,Jc],[Jf,Kz,Je,Ja,Jc,Jb],[Jf,Kz,Je,Ja,Jc,Jh],[V7,Jd,Ja,Jg,Jc,Jb],[V7,Jd,Ja,Jg,Jc,JL],[V8,JN,Jd,Je,Ja,Jc],[Kf,Jo,Jd,JS,Ja,Jc],[JB,Vx,Jd,Jq,Jg,Jb],[JB,Ji,Jl,Jd,Jc,JK],[JB,Ji,JN,Jd,Jc,Jb],[JB,Jm,JR,Jg,Jc,Jb],[JB,Jd,Je,JZ,JC,Jb],[JB,Jd,Je,JA,J6,Jb],[JB,Jd,Je,Kv,JR,Jb],[Qd,Jo,Jd,Ja,Jc],[Qd,Ju,Je,Ja,Jc,Jb],[Qd,Jm,Ja,Jg,Jc,Jb],[Qd,Jd,Je,Ja,Kv,Jb],[Qd,Jd,Ja,QX,Jc,Jb],[Qd,Jd,Ja,Jg,Jc,Jb],[Ky,Jm,Ja,Jg,Jc,Jb],[Ky,Jd,Ja,Jq,Jg,Jb],[Qe,Jo,Jd,Ja,Jc],[Qe,QL,Je,Ja,Jc,Jb],[Qe,Jd,Je,Jy,Ja,Jb],[Qe,Jd,Je,Jy,JP,Jb],[Qe,Jd,Je,Ja,Jq,Jb],[Qe,Jd,Ja,Jq,Jg,Jb],[JQ,KB,Jd,Ja,Jc,Jb],[JQ,Ju,Jd,Jg,Jc,Jh],[JQ,Kr,Jd,Jg,Jc,Jb],[JQ,KR,Jd,Ja,Jc,Jb],[JQ,JE,Jd,Ja,Jg,Jb],[JQ,Jd,Kg,Ja,Jc,Jb],[JQ,Jd,Je,Ja,Kd,Jb],[JQ,Jd,Jy,Jg,Jc,Jh],[JQ,Jd,Ja,Kd,Jg,Jb],[JQ,Jd,Ja,Jg,Jc,JL],[JQ,Jd,Ja,Jg,Jc,JM],[JQ,Jd,Ja,Jg,Jc,Kj],[JQ,Jd,Qv,Jg,Jc,Jb],[4294879914,Jd,Ja,Jq,Jg,Jb],[Jv,Ji,Js,Ja,Jc,Jb],[Jv,KB,Jd,Ja,Jg,Jb],[Jv,Jp,Jm,Ja,Jg,Jb],[Jv,Kb,Jm,Ja,Jg,Jb],[Jv,KZ,Jd,Je,Ja,Jb],[Jv,J8,Ja,Jg,Jc,Jb],[Jv,Js,Je,Jy,Ja,Jb],[Jv,Jm,Jy,Ja,Jg,Jb],[Jv,Jm,Ja,KE,Jc,Jb],[Jv,KD,Jd,Ja,Jg,Jb],[Jv,Jd,Jy,Jg,Jb,Jh],[Xa,Jd,Je,Ja,VV,Jb],[0x0000fffcaaa8fffc,Jd,Ja,Jg,Jc,Jb],[0x00020002aaaa0002,Jd,Ja,Jg,Jc,Jb],[KG,Ju,Je,Ja,Jc,Jb],[KG,Ju,Ja,Jg,Jc,Jb],[KG,Jp,Je,Ja,Jc,Jb],[KG,Jp,Ja,Jg,Jc,Jb],[KG,Jn,Ja,Jg,Jc,Jb],[KG,Jx,Ja,Jg,Jc,Jb],[KG,Jd,Ja,Jg,Jc,Jh],[0x00020002fffafffa,Jd,Ja,Jg,Jc,Jb],[Q4,Jd,Ja,Jq,Jr,Jb],[Q4,Jd,Ja,Jr,Jc,Jb],[Xb,Jd,Ja,Jg,Jb],[0x00030003000c000c,Jd,Ja,Jc,Jb],[0x00050005000a000a,Qk,Je,Ja,Jc,Jb],[Q5,Jm,Ja,Jr,Jc,Jb],[Qp,Ji,Jl,Jd,Ja,Jc],[Qp,Ji,Jd,Ja,Jc,Jh],[Qp,J0,Ja,JJ,Jc,Jb],[0x0008aaa80008aaa8,Jm,Ja,Jg,Jc,Jb],[JH,J0,Ja,JJ,Jc,Jb],[JH,Jm,Ja,Jr,Jc,Jb],[JH,Jd,Ja,Jq,Jr,Jb],[Vw,Js,Je,JA,Ja,Jb],[Vx,Jd,Ja,Jq,Jr,Jb],[Ji,K4,Jl,Jd,Ja,Jc],[Ji,K4,Jd,Ja,Jc,Jh],[Ji,Jl,J5,Jd,Ja,Jb],[Ji,Jl,Ql,Jd,Ja,Jc],[Ji,Jl,Jd,QQ,Ja,Jc],[Ji,JN,Jt,Jd,Ja,Jc],[Ji,Kw,Jd,Jc,Jb],[Ji,Kw,Jd,Jc,Jb,Jh],[Ji,JY,Jd,Ja,Jb,Jh],[Ji,JI,Jt,Jd,Ja,Jh],[Ji,JI,Jd,Ja,J3,Jb],[Ji,JI,Jd,Ja,Jb,Jh],[Ji,Qk,Ja,Jc,Jb],[Ji,J5,Jd,Ja,Jb,Jh],[Ji,KK,Js,Ja,Jc,Jb],[Ji,KL,Jd,Ja,Jc,JK],[Ji,0x555f555f000c000c,Jd,Ja,Jc,Jb],[Ji,XF,Jd,Ja,Jc,Jb],[Ji,K7,Ja,Jc,Jb],[Ji,J8,Ja,Jc,Jb],[Ji,Js,Jd,JA,Ja,Jb],[Ji,Js,JA,Ja,Jc,Jb],[Ji,Js,JA,Ja,Jb],[Ji,Js,Ja,Ku,Jc,Jb],[Ji,Js,Ja,JJ,Jc],[Ji,Js,Ja,Jc,Jb,JK],[Ji,Js,Ja,Jc,JK],[Ji,Js,Ja,Qw,Jb],[Ji,XQ,Jd,Ja,Jc,Jh],[Ji,Jm,Ja,Jc,Jb,JT],[Ji,Jt,Jd,Ja,Jz,Jc],[Ji,Ql,Jd,Ja,Jc,Jh],[Ji,VJ,Ja,Jc,Jb,JK],[Ji,Jd,QQ,Ja,Jc,Jh],[Ji,Jd,K1,Ja,Jc,Jb],[Ji,Jd,Kn,Jc,JK,Jh],[Ji,Jd,Ja,JJ,Jc,JM],[Ji,Jd,Ja,VU,Jc,Jb],[Ji,Jd,Ja,JF,Jc,Jb],[Ji,Jd,Ja,Jc,Jb,JT],[Ji,Jd,Ja,Jc,Jb,V3],[Ji,Jd,Ja,Jc,JK,JM],[Ji,Jd,K3,Jc,Jb,Jh],[Ji,Jd,Jg,Jc,Jb,JM],[K4,Jl,Jd,Je,Ja,Jc],[K4,Jd,Je,Ja,Jc,Jh],[K4,Jd,Ja,Jg,Jc,Jb],[K4,Jd,Ja,Jc,Jb,JK],[K4,Jd,Ja,Jc,Jb,JD],[KQ,Qg,K7,Ja,Jc,Jb],[KQ,K7,Ja,Jc,Jb],[KQ,Js,Ja,Jc,Jb],[KB,Jm,Ja,Jc,Jb],[KB,Jd,Ja,Jq,Jb],[KB,Jd,Ja,Jr,Jc,Jb],[KB,Jd,Jg,Jc,Jb,Jh],[Xe,Jd,Jq,Jg,Jb],[JW,Kb,Jm,Ja,Jg,Jb],[JW,KK,Js,Je,Ja,Jb],[JW,Jm,Ja,Jr,Jc,Jb],[JW,Jd,Ja,Jq,Jr,Jb],[0x000f0000fff00000,Kw,Jd,Je,Jc,Jb],[Jl,K5,Jd,Je,Ja,Jb],[Jl,JY,Jd,Je,Ja,Jb],[Jl,J5,Jd,Je,Ja,Jb],[Jl,JE,Js,Je,Ja,Jb],[Jl,0xaaa0aaa0000a000a,Js,Je,Ja,Jc],[Jl,Js,Je,Ja,Jc,JL],[Jl,Js,Je,Ja,Jc,J1],[Jl,J0,Jd,Ja,JJ,Jc],[Jl,Ql,Jd,Je,Ja,Jc],[Jl,Jd,Je,JA,Ja,JL],[Jl,Jd,Je,JA,Ja,J1],[Jl,Jd,Ja,Ku,JJ,Jc],[Q7,Jt,Jd,Je,Ja,Jc],[Qy,Jp,Jd,Je,Ja,Jb],[Qy,Jt,Jd,Je,Ja,Jc],[JN,XD,Jd,Je,Ja,Jb],[JN,JE,Jd,Je,Ja,Jb],[JN,Jd,Je,Ja,Jc,JL],[JN,Jd,Je,Ja,Jc,J1],[JN,Jd,Kx,Jc,Jb],[Kw,Js,Je,Ja,Jc],[Kw,Jd,KO,Jc,Jb],[Kw,Jd,Je,0xfff00000000f0000,Jc,Jb],[Kw,Jd,Je,JA,Ja],[Xh,Jd,Jg,Jc,Jb,Jh],[QI,Jn,Ja,Jg,Jc,Jb],[Qi,Jd,Ja,Jz,Jc,Jb],[Qi,Jd,Ja,Jr,Jc,Jb],[Jo,Ju,Ja,Jc,Jb,Km],[Jo,Jp,Jn,Jw,Ja,Jb],[Jo,Jp,Jd,Ja,JP,Jb],[Jo,J5,Jd,Ja,Jb],[Jo,KH,Jn,Ja,Jc,Jb],[Jo,Jn,Je,Ja,Jc,J1],[Jo,J9,Jd,Jw,Ja,Jb],[Jo,Kc,Ja,Jc,Jb],[Jo,Jt,Jd,Ja,JR,Jc],[Jo,Jt,Jd,Ja,JP,Jc],[Jo,Jd,Jy,Ja,Jb,J2],[Jo,Jd,Jy,JP,Jb],[Jo,Jd,Ja,Kv,Jb],[KV,JY,Jd,Je,Ja,Jb],[0x33333333333c333c,Jd,Ja,Jc,Jb],[0x33333333aaa0aaa0,Jd,Je,Ja,Jc,Jb],[VB,Jt,Jd,Je,Ja,Jc],[J7,KL,Jd,QR,Ja,Jc],[J7,Js,Ja,Jc,Jb],[J7,Jd,QR,Ja,Jc,JM],[J7,Jd,K1,Ja,Jc,Jb],[VC,Js,Je,JA,Ja,Jb],[K5,Jd,Kz,Je,Ja,Jb],[K5,Jd,Je,Ja,Jb,Jh],[Ju,JO,Ja,Jr,Jc,Jb],[Ju,Js,Je,JA,Ja,Jb],[Ju,Jm,Ja,Jr,Jc,Jb],[Ju,Jm,Jg,Jc,Jb,Jh],[Ju,Jd,Je,Jr,Jc,Jh],[Ju,Jd,Ja,Jq,Jr,Jb],[Ju,Jd,Jq,Jg,Jb,Jh],[Ju,Jd,Jr,Jg,Jc,Jh],[Ju,Je,Ja,JF,Jc,Jb],[Ju,Je,Ja,Jc,Jb,JT],[Ju,Ja,JF,Jg,Jc,Jb],[Ju,Ja,Jg,Jc,Jb,Km],[Ju,Ja,Jg,Jc,Jb,JT],[KX,JG,Je,Ja,Jc,Jb],[KX,Jd,Je,JC,Jc,Jb],[KX,Je,Ja,Jc,Jb],[Qq,JI,Jd,Je,Qa,Jb],[Xw,Jd,Je,Ja,Jc,Jb],[Kr,Ka,Jm,Jg,Jc,Jb],[Kr,Jm,Jg,Jc,Jb],[Kr,Jd,Jq,Jg,Jb],[Kr,Jd,Jr,Jg,Jc,Jb],[0x5553555300000000,Jd,Kg,Ja,Jc,Jb],[Qj,Jd,Ja,Jq,Jr,Jb],[Qj,Jd,Ja,Jg,Jb,Kq],[QL,Je,Ja,QU,Jc,Jb],[QL,Ja,Jq,Jg,Jb],[Xy,Jd,Je,Ja,Jc,Jb],[KC,Jm,Ja,Jc,Jb,JT],[Jp,JY,JG,Je,Ja,Jb],[Jp,Vc,Je,Ja,Jc,Jb],[Jp,J8,Je,Ja,J6,Jb],[Jp,J8,Je,Ja,Jb],[Jp,Js,Je,JA,Ja,Jb],[Jp,XO,Je,Ja,Jb],[Jp,Ve,Je,Ja,Jc,Jb],[Jp,Ka,Jm,Ja,Jg,Jb],[Jp,Kc,Je,Ja,JP,Jb],[Jp,Kc,Je,Ja,Jb],[Jp,Jm,Ja,Jr,Jc,Jb],[Jp,Jd,Jw,Ja,Jz,Jb],[Jp,Jd,Jw,Ja,Jr,Jb],[Jp,Jd,Je,Vj,Ja,Jb],[Jp,Jd,Ja,Jq,Jr,Jb],[Jp,Jd,Ja,KE,Jg,Jb],[Jp,Jd,Ja,Jg,Jb,J2],[Jp,Jd,Ja,Jg,Jb,Kq],[Jp,K1,Je,Ja,Jc,Jb],[Jp,Jw,Je,Ja,Jb,JM],[Jp,Je,Yb,Ja,Jb],[Jp,Je,Ja,JF,Jc,Jb],[Jp,Ja,JF,Jg,Jc,Jb],[Jp,Ja,Jg,Jc,Jb,JT],[JY,JG,Jd,Ja,Jg,Jb],[JY,JG,Je,Ja,J4,Jb],[JY,Jd,QP,Je,Ja,Jh],[JY,Jd,Vh,Je,Ja,Jb],[JY,Jd,Je,Ja,J3,Jb],[JY,Jd,Ja,Jg,Jb],[JY,Jd,Ja,Jg,Jb,Jh],[JI,J8,Je,Ja,Qa,Jb],[JI,J8,Je,Ja,Jb],[JI,Vd,Jd,Je,J3,Jb],[JI,Jd,Je,Ja,JC,Jb],[JI,Jd,Je,Qa,J3,Jb],[JI,Jd,Ja,Qa,Jg,Jb],[Ks,Je,Ja,JC,Jc,Jb],[0x55555555555a555a,Je,Ja,Jc,Jb],[Qk,Je,Ja,JC,Jc,Jb],[Kb,Ka,Jm,Ja,Jg,Jb],[Kb,Kc,Je,Ja,JP,Jb],[Kb,Kc,Je,Ja,Jb],[Kb,Jm,Jx,Ja,Jg,Jb],[Kb,Jm,Ja,Jr,Jc,Jb],[Kb,Jd,Ja,Jr,Jc,Jb],[Kb,Je,Ja,Jc,Jb,JT],[Kb,Ja,Jg,Jc,Jb,JT],[QO,Jm,Ja,Jg,Jc,Jb],[QO,Jd,Ja,Jg,Jc,Jb],[XB,Js,Je,Ja,Jc,Jb],[XB,Jd,Je,J3,Jc,Jb],[Q8,Jd,Ja,Jg,Jb],[KR,Jm,Ja,Jc,Jb],[KR,Jd,Ja,Jr,Jc,Jb],[J5,Jd,Ja,JJ,Jb],[J5,Jd,Ja,Jg,Jb],[XC,Jd,Je,Ja,Jz,Jb],[KK,J8,Je,Ja,J6,Jb],[KK,J8,Je,Ja,Jb],[KK,Js,Je,JA,Ja,Jb],[KK,Js,Ja,Jg,Jc,Jb],[JE,KI,Je,Ja,Jb],[JE,Js,Je,Ja,Jb],[JE,Jm,Je,Ja,Jb],[JE,Jm,Ki,Ja,Jb],[JE,Jm,Ja,Jg,Jb],[JE,Jd,K1,Je,Ja,Jb],[JE,Jd,Je,Ja,Jz,Jb],[JE,Jd,Je,Ja,Jr,Jb],[JE,Jd,Ja,Jr,Jg,Jb],[0x555f000f444c000c,Jd,Je,Ja,Jc,Jb],[KZ,K0,Jd,Je,Ja,Jb],[KZ,Jd,Jw,Je,Ja,Jb],[KZ,Jd,Je,JA,Ja,Jb],[0x555f000f555d000c,Jd,Je,Ja,Jc,Jb],[QC,Jd,Je,JA,Ja,Jb],[KH,Js,Je,Ja,Jc,Jb],[KH,JG,Je,Ja,Jc,Jb],[KH,Jd,Ja,Jz,Jc,Jb],[KH,Jd,Ja,Jr,Jc,Jb],[VE,Jn,Je,Ja,Jc,Jb],[0x777f000077770000,Js,Je,Ja,Jc,Jb],[JO,Jn,Ja,Jr,Jc,Jb],[JO,Jt,Jd,Ja,Jz,Jc],[JO,Jd,Ja,JF,Jc,Jb],[KI,J9,Je,Ja,Jc,Jb],[VF,Js,Ja,Jc,Jb],[Vb,Js,Ja,Jc,Jb],[K0,Js,Je,Jy,Ja,Jb],[K0,Js,Je,JA,Ja,Jb],[K0,Js,Ja,Jg,Jc,Jb],[K7,Je,QD,Ja,Jc,Jb],[K7,Je,Ja,JC,Jc,Jb],[Jn,Js,Je,JA,Ja,Jb],[Jn,Ka,Ja,Jq,Jg,Jb],[Jn,Jm,Ja,Jr,Jc,Jb],[Jn,Jm,JR,Jg,Jc,Jb],[Jn,Jd,Je,JZ,JC,Jb],[Jn,Jd,Ja,Jq,Jr,Jb],[Jn,VK,Je,Ja,Jc,Jb],[Jn,Je,JZ,Ja,Jb],[Jn,Je,Ja,Kv,Jb],[Jn,Je,Ja,JF,Jc,Jb],[Jn,Je,JC,Kp,Jc,Jb],[Jn,Ja,JF,Jg,Jc,Jb],[Jn,Ja,Jg,Jc,Jb,Km],[Jn,Ja,Jg,Jc,Jb,JT],[Jn,JC,Jg,Jc,Jb],[J8,Je,Jy,Ja,Jb],[J8,Je,JA,Ja,Jb],[J8,Ja,Jg,Jc,Jb],[Js,Jx,Je,JA,Ja,Jb],[Js,Jd,Je,JZ,Ja,Jb],[Js,Kz,Je,Ja,Jc,Jb],[Js,0xbbb30000bbbb0000,Je,Ja,Jc,Jb],[Js,KO,Ja,Jc,Jb],[Js,Qt,Ja,Jc,Jb],[Js,Je,Jy,JA,Ja,Jb],[Js,Je,JZ,Ja,Jc,Jb],[Js,Je,JZ,Ja,Jb],[Js,Je,JA,0xfff0aaa0ffffaaaa,Ja,Jb],[Js,Je,JA,Ja,Ys,Jb],[Js,Je,0xfff0aaa0fffaaaaa,Ja,Jc,Jb],[Js,Je,Ja,Ku,Jc,Jb],[Js,Je,Ja,0xfff5aaa0ffffaaaa,Jc,Jb],[Js,Je,Ja,Kd,Jb],[Js,Je,Ja,Kp,Jc,Jb],[Js,Je,Ja,KT,Jc,Jb],[Js,Je,Ja,0xffff0000fff50000,Jc,Jb],[Js,Je,Ja,Jc,V0,Jb],[Js,Je,Ja,Jc,JK],[Js,Je,Ja,Jc,KA],[Js,Je,Ja,Jc,JL],[J9,Jd,Je,Ja,Jb,J2],[J9,Jd,Je,Jz,Jc,Jb],[VG,Jd,Je,Ja,J6,Jb],[VG,Jd,Je,Ja,Jb],[J0,Jd,Ja,JJ,Jc,Jh],[J0,Jd,Ja,Jz,Jc,Jb],[J0,Jd,Ja,Jr,Jc,Jb],[0xaaa2fff3aaa0fff0,Jd,Je,Ja,Jc,Jb],[Ka,Jm,Jy,Ja,Jg,Jb],[Ka,Jm,Ja,Jr,Jc,Jb],[Ka,Jm,Qb,Jg,Jc,Jb],[Ka,KD,Jd,Ja,Jg,Jb],[Ka,Jd,Ja,Jq,Jr,Jb],[Ka,Jd,Ja,Jr,Jc,Jb],[Ka,Ja,Jg,Jc,Jb,JT],[Kc,Jd,Ja,Jq,Jg,Jb],[Kc,Je,Kh,Ja,Jb],[Kc,Je,Jy,Ja,Jb],[Kc,Je,Jy,JP,Jb],[Kc,Je,Ja,Jq,Jb],[Kc,Je,Ja,QU,Jc,Jb],[Kc,Ki,Ja,Jc,Jb],[Kc,Ja,Jq,Jg,Jb],[0xaaa8aaa0aaaaaaa0,Je,Ja,Jc,Jb],[XR,Jm,Ja,Jg,Jc,Jb],[XR,Jd,Ja,Jg,Jc,Jb],[0xaaa8aaa800080008,Jm,Ja,Jg,Jc,Jb],[Vf,Jm,Ja,Jg,Jc,Jb],[Vf,Jd,Ja,Jg,Jc,Jb],[Jm,0xaaa8aaa8fff8fff8,Ja,Jg,Jc,Jb],[Jm,XS,Ja,Jg,Jc,Jb],[Jm,Jx,Ja,Jr,Jc,Jb],[Jm,KS,Ja,Jg,Jc,Jb],[Jm,JG,Ja,Jg,Jc,Jb],[Jm,Jd,Ja,Kv,Jg,Jb],[Jm,Jd,Ja,Jr,Jc,JT],[Jm,Jd,Ja,Jr,Jc,Jh],[Jm,Jd,Ja,KE,Jc,Jb],[Jm,Jd,Ja,JF,Jc,Jb],[Jm,Jd,Ja,Kx,Jc,Jb],[Jm,Jd,Qb,Jg,Jc,Jb],[Jm,VL,Ja,Jc],[Jm,Kg,Ja,Jc,Jb],[Jm,Qm,Ja,Jc],[Jm,Je,Ja,Kv,Jb],[Jm,Je,Ja,Yo,Jc,Jb],[Jm,Je,Ja,Kd,Jb],[Jm,Je,Ja,Jc,JL],[Jm,0xeeeceeecaaa8aaa8,Ja,Jc,Jb],[Jm,Ki,Ja,KU,Jb],[Jm,Jy,Ja,Jr,Jc,Jb],[Jm,Jy,Jg,Jc,Jb,Jh],[Jm,Ja,0xfff70000fff70000,Jg,Jc,Jb],[Jm,Ja,Kv,Jg,Jc,Jb],[Jm,Ja,Kv,Jg,Jb],[Jm,Ja,Yo,Jg,Jc,Jb],[Jm,Ja,JR,Jr,Jc,Jb],[Jm,Ja,Kd,Jg,Jb],[Jm,Ja,J4,Jr,Jc,Jb],[Jm,Ja,Jr,Jc,JT],[Jm,Ja,Jr,Jc,Jh],[Jm,Ja,KE,Jc,Jb],[Jm,Ja,K3,Jc,Jb],[Jm,Ja,JF,Jc,Jb],[Jm,Ja,Qo,Jc,Jb],[Jm,Ja,Qo,Jc,Jb,JT],[Jm,Ja,Kx,Jc,Jb],[Jm,Ja,QX,Jc,Jb],[Jm,Ja,Jg,Kp,Jc,Jb],[Jm,Ja,Jg,0xffff000055570000,Jc,Jb],[Jm,Ja,Jg,0xffff0000aaa80000,Jc,Jb],[Jm,Ja,Jg,KT,Jc,Jb],[Jm,Ja,Jg,Jc,Jb,YG],[Jm,Ja,Jg,Jc,Jb,JL],[Jm,Ja,Jg,Jc,Jb,J1],[Jm,Ja,Jg,Jc,Jb,YL],[Jm,Ja,Jg,Jc,Jb,JM],[Jm,Ja,Jg,Jc,Jb,QG],[Jm,Ja,Jg,Jc,Jb,Kj],[Jm,Ja,Jg,Jc,JL],[Jm,Qb,Jg,Jc,Jb],[Jm,Qv,Jg,Jc,Jb],[XS,Jd,Ja,Jg,Jc,Jb],[Qr,Jd,Je,Ja,JP,Jb],[Qr,Jd,Je,Ja,Jb],[KD,Jd,Jw,Ja,Jb],[KD,Jd,Ja,Jq,Jb],[KD,Jd,Ja,Jr,Jc,Jb],[Jx,Jd,Ja,Jq,Jr,Jb],[Jx,K1,Je,Ja,Jc,Jb],[Jx,Je,QD,Ja,Jb],[Jx,Je,Ja,JF,Jc,Jb],[Jx,Ja,JF,Jg,Jc,Jb],[Jx,Ja,Jg,Jc,Jb,JT],[0xaaaaaaa0aaa8aaa0,Je,Ja,Jc,Jb],[Jt,Jd,Jw,Ja,Jz,Jc],[Jt,Je,QD,Ja,Jc,Jb],[KS,Je,Ja,JC,Jc,Jb],[Ql,Jd,Ja,JJ,Jc,Jb],[Ql,Jd,Ja,Jg,Jc,Jb],[VI,Jd,Ja,Jg,Jc,Jb],[Kt,Jd,Ja,Kx,Jc,Jb],[Kt,Je,JS,Ja,Jc,Jb],[Kt,Je,QF,Ja,Jc,Jb],[Kt,Je,Ja,Jc,JL],[JG,Jd,Je,JA,Ja,Jb],[JG,Jd,Je,Ja,Jq,Jb],[JG,Jd,Ja,Jq,Jg,Jb],[JG,Jd,J3,Jg,Jc,Jb],[JG,Qt,Ja,Jc,Jb],[JG,X5,Ja,Jc,Jb],[JG,Je,Ja,Kd,Jb],[JG,Je,Ja,YF,Jb],[JG,Je,Ja,Jc,KA],[JG,Je,JR,Jc,Jb],[JG,J4,Jg,Jc,Jb],[XW,Jd,Ja,Jq,Jg,Jb],[XW,Jd,Ja,Jg,Jc,Jb],[0xaaaaaaaaaaa8aaa0,Je,Ja,Jc,Jb],[VJ,QS,Ja,Jc,Jb],[Jd,Vh,Jw,Je,Ja,Jb],[Jd,Kg,Ja,JJ,Jc,Jb],[Jd,Kg,Ja,Jq,Jb],[Jd,Kg,Ja,Jr,Jc,Jb],[Jd,Kg,Ja,Jc,Jb,JK],[Jd,Kg,Ja,Jc,Jb,V3],[Jd,Kg,Jg,Jc,Jb,Jh],[Jd,QQ,Je,Ja,Jc,Jh],[Jd,Kz,Je,JA,Ja,Jb],[Jd,Kz,Jg,Jc,Jb,Jh],[Jd,QR,Je,Ja,Jc,JM],[Jd,K1,Jw,Ja,Jc,Jb],[Jd,K1,Je,Ja,KU,Jb],[Jd,0xbbb3fff3aaa0fff0,Je,Ja,Jc,Jb],[Jd,0xbbb3ffffaaa0aaa0,Je,Ja,Jc,Jb],[Jd,Jw,Jy,Ja,Jr,Jb],[Jd,Jw,Ja,JF,Jc,Jb],[Jd,JV,Je,JS,Jc,Jh],[Jd,KP,Je,JS,Jc,Jh],[Jd,X3,Ja,Jc,Jb],[Jd,Je,Jy,QU,JP,Jb],[Jd,Je,JA,Ja,V0,Jb],[Jd,Je,JA,Ja,Jb,JM],[Jd,Je,QE,Jz,Jc,Jb],[Jd,Je,Yh,JC,Jc,Jb],[Jd,Je,0xfff0fff0000f0000,J6,Jc,Jb],[Jd,Je,JS,Ja,VZ,Jb],[Jd,Je,JS,Jz,Jc,Jb],[Jd,Je,JS,Kx,Jc,Jb],[Jd,Je,JS,Vn,Jc,Jb],[Jd,Je,Vm,JC,Jc,Jb],[Jd,Je,Vm,Jc,Jb],[Jd,Je,QF,Jz,Jc,Jb],[Jd,Je,0xfff0fff0aaa2aaa2,Ja,Jc,Jb],[Jd,Je,Ja,JJ,Jc,JM],[Jd,Je,Ja,VU,Jc,Jb],[Jd,Je,Ja,Jz,Jc,JL],[Jd,Je,Ja,Jz,Jc,J1],[Jd,Je,Ja,0xfff5aaa0ffffaaa0,Jb],[Jd,Je,Ja,Kv,VV,Jb],[Jd,Je,Ja,0xfff8fff855505550,Jc,Jb],[Jd,Je,Ja,Kd,Jr,Jb],[Jd,Je,Ja,Jq,Jb,JM],[Jd,Je,Ja,0xfffcfff055545550,Jc,Jb],[Jd,Je,Ja,Jr,Jc,JL],[Jd,Je,Ja,Jr,Jc,JM],[Jd,Je,Ja,Jr,Jc,Kj],[Jd,Je,Ja,Qn,Jc,Jb],[Jd,Je,Ja,Qn,Jc,JL],[Jd,Je,Ja,QV,Jc,Jb],[Jd,Je,Ja,JF,Jc,Jh],[Jd,Je,Ja,0xfffdaaa0fffdaaa0,Jb],[Jd,Je,Ja,Yz,Jc,Jb],[Jd,Kh,Ja,Kx,Jb],[Jd,Yc,Ja,Jg,Jc,Jb],[Jd,Jy,Ja,Jq,Jr,Jb],[Jd,Jy,Ja,KE,Jg,Jb],[Jd,Jy,Ja,Jg,Jb,J2],[Jd,Jy,Ja,Jg,Jb,Kq],[Jd,Jy,J6,Jg,Jb],[Jd,Jy,Jq,Jg,Jb,Jh],[Jd,Jy,Jr,Jg,Jc,Jh],[Jd,JZ,Ja,Jg,Jb],[Jd,Ja,Ku,JJ,Jc,Jh],[Jd,Ja,Ku,Jz,Jc,Jb],[Jd,Ja,Ku,Jr,Jc,Jb],[Jd,Ja,JJ,Jc,JK,Jh],[Jd,Ja,Jz,Jc,Jb,JK],[Jd,Ja,Jz,Jc,Jb,Km],[Jd,Ja,Jz,Jc,Jb,J2],[Jd,Ja,Kv,Jg,Jb],[Jd,Ja,JR,Jr,Jc,Jb],[Jd,Ja,Kd,Jr,Jg,Jb],[Jd,Ja,J4,Jq,Jr,Jb],[Jd,Ja,Yv,QX,Jb],[Jd,Ja,Jq,JP,Jr,Jb],[Jd,Ja,Jq,Jr,YA,Jb],[Jd,Ja,Jq,Jr,Jc,Jh],[Jd,Ja,Jq,Jr,Jh],[Jd,Ja,Jq,Jr,Kq],[Jd,Ja,Jq,KE,Jb],[Jd,Ja,Jq,K3,Jb],[Jd,Ja,Jq,JF,Jc,Jb],[Jd,Ja,Jq,JF,Jb],[Jd,Ja,Jq,Qo,Jb],[Jd,Ja,Jq,Kx,Jb],[Jd,Ja,Jq,Jg,Jb,YH],[Jd,Ja,Jq,Jg,Jb,JL],[Jd,Ja,Jq,Jg,Jb,Vo],[Jd,Ja,Jq,Jg,Jb,J1],[Jd,Ja,Jq,Jg,Jb,JM],[Jd,Ja,Jq,Jg,Jb,QG],[Jd,Ja,Jq,Jg,Jb,Kj],[Jd,Ja,Jq,Jg,JL],[Jd,Ja,Jq,Jg,Vo],[Jd,Ja,Jr,QX,Jc,Jb],[Jd,Ja,Jr,Jg,Jc,JL],[Jd,Ja,Jr,Jg,Jc,JM],[Jd,Ja,Jr,Jg,Jc,Kj],[Jd,Ja,VX,Jg,Jc,Jb],[Jd,Ja,K3,Jc,Jb,JK],[Jd,Ja,Qn,Jg,Jc,Jb],[Jd,Ja,Qn,Jg,Jc,JL],[Jd,Ja,QV,Jg,Jc,Jb],[Jd,Ja,JF,Jg,Jc,Jh],[Jd,Ja,Yw,Jg,Jc,Jb],[Jd,Ja,0xfffcfffc88888888,Jc,Jb,Km],[Jd,Ja,Yx,Jg,Jc,Jb],[Jd,Ja,Qo,Jc,Jb,JT],[Jd,Ja,VY,Jg,Jc,Jb],[Jd,Ja,Jg,Yz,Jc,Jb],[Jd,Ja,Jg,Jc,Jb,0xffffffff000cfffc],[Jd,Ja,Jg,Jc,Jb,YL],[Jd,Ja,Jg,Jc,Jb,0xffffffff555c555c],[Jd,Ja,Jg,Jc,Jb,QG],[Jd,Ja,Jg,Jc,Jb,0xffffffffaaa8fffc],[Jd,Ja,Jg,Jc,Jb,V3],[Jd,K9,Jg,Jc,Jb],[Jd,Ku,Jg,Jc,Jb,Jh],[Jd,Jz,JR,Jc,Jb],[Jd,Jz,JP,Jc,Jb],[Jd,Qb,Jq,Jg,Jb],[Jd,Yq,J3,Jg,Jc,Jb],[Jd,Kd,Jg,Jb,Jh],[Jd,Qv,Jq,Jg,Jb],[Jd,Qv,Jr,Jg,Jc,Jb],[0xaaacaaacaaa8aaa8,Ja,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 212) (nx := stop_x_4) (decHints stop_P 1691 [0x90f20213f30f06cf,0x21df0340f140f01f,0xf269c25af0410217,0xcbdad437f9d29c00,0x7fb7fa0f50fa5f0d,0x0f03b10f00f0c7fb,0x2d20ed200f02a0f5,0x9f1b1f80f61f064f,0xf5af2042d3161f04,0x120cd5dc016d21d4,0x60f70f22f1623d12,0x3dd0f52f010cdd0f,0xf0101293f0252f0d,0xd74f9d33f8db8f74,0x4f0310351f7d0202,0xf30f66f7d82fb8f7,0x71f4d020d1fdc171,0xf9c9d9c3e1f7d82f,0x0fa0f016fdc0dc26,0x9d91fa1619c024f2,0x56f51f16a34f81f1,0xf81f53f151f151f6,0x101f90f3f1f1dc52,0xf134f3194f3184f2,0x101010120f01f344,0xf66f9cdc8d88ff2f,0xf29c03f2a4f55fb2,0xfc4fb4fc6f00f054,0x109c30f30f13f103,0x50f54ff2f54f88f0,0xc01750df02f0119f,0xd309d23f263f65f9,0x1f349f12f62fd2f9,0xf9d53f80f64f80fb,0xf131334ff0f13091,0xf63f85fe1f312f42,0x0de0f4d346f19d98,0x230132123124d44f,0x9d37f2061f3d2303,0xdc012a1fee0dfad4,0xd1ff1f322f160141,0x51f10177f3030106,0x1f026f3151f30603,0x1a1f99fbd0606305,0x43f10484f06d51f0,0xdc56f9c1271f071f,0xdc1a1fbf0df4dc14,0x32f181f42f43f13f,0x0f1dc52f60f141dc,0x02fd9f1bdc22f047,0xfb7fa0f0a5f2a0f0,0x3f7af62f9da8f0c7,0x0f002f8af1ba0f06,0xf91fe0f046f4215a,0x402040f272f33f94,0x203f038f2672f43f,0x220f24f1223f0eaf,0x198fa31df12f0f5f,0x4fb4f58f672f064f,0x19c19c0106069c0a,0xc4fe2f136f66f09c,0xf03cf11f20d4f17c,0x11df92401621df8b,0x934345cf111df911,0x014fdcc919fd19fd,0xad0840df050f00f2,0x1bcc4092064c0bd2,0xd59ff6f2e4f15f14,0x1904cf2e4f0af416,0x73f9bf83f592f262,0x02c01df0c8f4292f,0xf4c1012caf04a2f1,0x0d011f2cd61f4fa6,0x0d0f47f689f3d23d,0x62c9f4246c9f4601,0x11f2901df1bf0402,0x250101616293f160,0xf52fc1e4f05f076f,0xf05f1035f186f025,0x30101096f1b35f25,0x618f0df4d37d21f0,0x187fe3f21f0d1f4c,0x5c9f87f0e3fa6f16,0xf016f4ce1f8f0df1,0xf02141ed07c04c26,0xc34f3bbf1c1f1bc2,0x3981f97ff1f347f4,0xabfe7f13e8f9af09,0x42444f1919191913,0x24b6fe2f36f0287f,0x231f12afa7f2e3f4,0x1c5f2d5f4131f00f,0xf92f2145f03f245f,0x6f258f40b2f45f31,0xa3f021bf05b55f0c,0x301030cbf309ff8f,0x40df50fdbf104e8f,0xdf02f1840df0b3f8,0xd6fb3f73f0d6f840,0xf2e6f0f7f2e5f626,0xbf275f41cb0e6f23,0x9f2087f20309b0aa,0x97f203030301cb52,0xf202033f20c1f91f,0x2f098f2012ff6f4c,0x5f7af0d2f31b103c,0xff8fa3fc3f17f028,0xf07fc11df117f3c3,0x020239f6030e0f46,0x1cb127f01431a39f,0x7c0795f031cb30cb,0xa1f04c0a8f69f10f,0xf0adfbf121079f4c,0xf60f70fa2f183f79,0x2f04c6a6f89f4c47,0x7f609b132fd3f4c2,0x4c30303064c087f5,0x67f4cbd7f0df04c6,0x9bf79f0304c56f63,0xf02b8f0274f1267f,0x1421f9b42010419a,0x023af67f06f1d7f0,0x179fcc9f0df004f1,0xf40910cf0105208f,0xdf0699fee0df1677,0x4047f0dffbf01bf0,0xbb9f40a9f40cf140,0x04b9f1457f040409,0x3f242f024242421f,0x89f80f09b09b97f5,0x76f041d3f52f47f4,0xf02f01dfb3fa11df,0x18fd6f0bfe11df27,0x3011b1dbffaf51c2,0xf19091cb1cf1911b,0xb01b1e9f9191cbf9,0xb01b1961b6e9f911,0xf01202141f3f1b1c,0xf01421b3f02104eb,0x031f43b09f0df407,0x0229f04f15f6f06f,0x104f91490261bf02,0x26af306202030910,0x04f105f06f1011df,0x08bf404f419f0df0,0x06f2cf4004f142cf,0x6f1af41af0404504,0x269f31f4d8f3b420,0x206f0af459f06f04,0xf4b7f37fa5f203cf,0x402141420203b2c7,0xda7f2af7c0c01df2,0x1dfd7f3afb5fb5fe,0xf7c06af011df20f0,0x11df427f04f05b4a,0x1010cb1cb1495f0a,0x62f01bbbbf1cbf0f,0xd6f0263f01b024cb,0x43dbf8afa5f19f01,0xc12141b04061e7f9,0x17f0411b211b0317,0x30343aaf4a3f0343,0xaaf04c3f009f9431,0xab6029431b041b04,0xf0616060212a4f10,0xb6fc4f082f2102b4,0x9f5f0d2f10ccc2f1,0x2123621df2091e9f,0x2521df0721df6d4f,0x2f02103903ed07c1,0xf248f132130393fb,0x45115f20af01cc28,0xf04040b9f40486f0,0x540400cf435f1425,0xaf424baf0404f414,0x1c8fbafbaf401afb,0xc4cc75ff3f921df4,0x1b421b45f41b96fc,0xafa5f20211b24e6f,0xfbf0dfa31df085f8,0xf0238f1265fd9f55,0xaf2021202103b2ea,0xfedf7fd5fc5f7c0c,0xf2018f2108fe5fe5,0xd0daf7c17c148f28,0xf921df2431dfed1e,0x011df08f3afc5f2a,0xfa7f5cf1111df28f,0x6fe5fb5fdaf4afd5,0xf105af38f93fc7fc,0x20321df48f6af2d7,0x4040212faf010ed1,0xe7fc1f1b84f9af41,0xaaf400bf4140494f,8619311168]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 827 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[Kk,Jf,Jl,Jd,Je,Ja,Jc],[Kk,Jf,Ju,Je,Ja,Jc,Jb],[Kk,Jf,Jd,Ja,Jg,Jc,Jb],[Kk,Ji,Jd,Ja,Jc,Jb],[Kk,Ju,Je,Ja,Jc,Jb],[Kk,QN,Je,Ja,Jc,Jb],[Kk,Jn,Je,Ja,Jc,Jb],[Kk,Js,Je,Ja,Jc,Jb],[Kk,JG,Je,Ja,Jc,Jb],[Kk,Jd,Je,JS,Jc,Jb],[Kk,Jd,Je,JC,Jc,Jb],[Kk,Jd,Ja,Jg,Jc,Jb],[699050,Jd,Je,Ja,Jc,Jb],[V5,KV,Jd,Ja,Jc,Jb],[917518,Jd,Je,Ja,Jc,Jb],[Vs,Jd,Ja,Jg,Jc,Jb],[Qx,Jf,Ju,Je,Ja,Jc,Jb],[Qx,Jd,KP,Ja,Jc,Jb],[Qx,Jd,Je,JS,Ja,Jc,Jb],[V6,Jd,Je,Ja,Jc,Jb],[573186602,Jd,Je,Ja,Jc,Jb],[KF,Jf,Jl,Jd,Je,Ja,Jc],[KF,Jf,Jo,Jd,Ja,Jc],[KF,Jf,Jd,Ja,Jg,Jc,Jb],[KF,Jd,Je,JS,Ja,Jc,Jb],[KF,Jd,K8,Ja,Jc,Jb],[2290780298,Jd,Je,Ja,Jc,Jb],[QH,Jo,Jd,Je,Ja,Jc,Jb],[QH,Jd,Je,JC,Jc,Jb],[Qc,Ji,Jd,Ja,Jc,Jb],[Qc,Ji,Jd,Ja,Jc,Jb,JK],[Qc,Jd,Je,Ja,Jc,Jb],[JX,Jf,Jd,Ja,Jg,Jc,Jb],[JX,Jm,Jd,Ja,Jg,Jc,Jb],[JX,Jm,Je,Ja,Jc,Jb],[JX,Jm,Ja,Jg,Jc,Jb],[JX,Jd,Je,Ja,Jc,Jb],[JX,Jd,Ja,Jg,Jc,Jb],[Ke,Jf,Jl,Jd,Je,Ja,Jc],[Ke,Jf,Jp,Je,Ja,Jb],[Ke,Jf,Jd,Ja,Jg,Jc,Jb],[Ke,Jl,Jd,Je,Ja,Jc,Jb],[Ke,Ks,Je,Jk,Jj,Jb],[Ke,Jn,Je,Ja,Jc,Jb],[Ke,Jd,Je,Ja,JC,Jc,Jb],[Ke,Jd,Ja,Jg,Jc,Jb],[Jf,Kf,Jo,Jd,Ja,Jc],[Jf,JB,Jo,Jd,Je,Ja,Jc],[Jf,Jv,Jl,Jd,Je,Ja,Jc],[Jf,Jv,Jp,Je,Ja,Jb],[Jf,Jv,Jd,Ja,Jg,Jc,Jb],[Jf,Q3,Jd,Je,Ja,JC,Jb],[Jf,Vu,Jd,Ja,Jg,Jb],[Jf,Ji,Jl,Jd,Je,Ja,Jc],[Jf,Ji,Jl,Jd,Ja,Jc],[Jf,Ji,Jl,Jd,Ja,Jc,Jb],[Jf,Ji,Jo,Jd,Ja,Jc],[Jf,Ji,Jo,Jd,Ja,Jc,Jb],[Jf,Ji,Ju,Ja,Jc,Jb],[Jf,Ji,Jp,Ja,Jc,Jb],[Jf,Ji,K6,Ja,Jc,Jb],[Jf,Ji,Jn,Ja,Jc,Jb],[Jf,Ji,J0,Ja,Jc,Jb],[Jf,Ji,Jx,Ja,Jc,Jb],[Jf,Ji,Jt,Ja,Jc,Jb],[Jf,Ji,Jd,Je,Ja,Jc,Jh],[Jf,Ji,Jd,Ja,JC,Jc,Jb],[Jf,Ji,Jd,Ja,JJ,Jc],[Jf,Ji,Jd,Ja,JJ,Jc,Jb],[Jf,Ji,Jd,Ja,Jg,Jc,Jb],[Jf,Ji,Jd,Ja,Jc,Jb,JK],[Jf,Ji,Jd,Ja,Jc,Jb,JD],[Jf,Ji,Jd,Ja,Jc,Jb,Jh],[Jf,Ji,Jd,Ja,Jc,JK],[Jf,Ji,Jd,Ja,Jc,JD],[Jf,Ji,Jd,Ja,Jc,Jh],[Jf,Ji,Jd,Jg,Jc,Jb],[Jf,Ji,XX,Ja,Jc,Jb],[Jf,0x000c000c888c888c,Jd,Ja,Jc,Jb],[Jf,Q6,Jd,Ja,Jc,Jb],[Jf,KQ,Jd,Ja,Jc,Jb],[Jf,JW,Jp,Je,Ja,Jb],[Jf,JW,Jt,Je,Ja,Jc,Jb],[Jf,Jl,Ju,Je,Ja,Jc],[Jf,Jl,Ju,Je,Ja,Jc,Jb],[Jf,Jl,Jp,Je,Ja,Jc],[Jf,Jl,Jp,Je,Ja,Jc,Jb],[Jf,Jl,JO,Jd,Je,Ja,Jc],[Jf,Jl,Jn,Je,Ja,Jc],[Jf,Jl,Jn,Je,Ja,Jc,Jb],[Jf,Jl,Js,Jd,Je,Ja,Jc],[Jf,Jl,Js,Je,Ja,Jc],[Jf,Jl,Jx,Je,Ja,Jc],[Jf,Jl,Jx,Je,Ja,Jc,Jb],[Jf,Jl,Jd,Jw,Je,Ja,Jc],[Jf,Jl,Jd,KP,Je,Ja,Jc],[Jf,Jl,Jd,Je,JA,Ja],[Jf,Jl,Jd,Je,JA,Ja,Jc],[Jf,Jl,Jd,Je,Ja,JC,Jc],[Jf,Jl,Jd,Je,Ja,Kp,Jc],[Jf,Jl,Jd,Je,Ja,Jc,Jh],[Jf,Jl,Jd,Je,Ja,Qw],[Jf,Jl,Jd,Je,Jc,Jh],[Jf,Jl,Jd,Ja,Jg,Jc],[Jf,Jl,KN,Je,Ja,Jc],[Jf,JN,Jd,Je,Ja,Jc],[Jf,JN,Jd,Je,Ja,Jc,Jb],[Jf,Qg,Jd,Je,Ja,Jc],[Jf,Xn,Jd,Je,Ja,Jc,Jb],[Jf,Kl,Jn,Je,Ja,Jc,Jb],[Jf,Kl,Jd,Je,Ja,Jc,Jh],[Jf,Jo,Ju,Je,Ja,Jc],[Jf,Jo,Ju,Je,Ja,Jc,Jb],[Jf,Jo,Jp,Jw,Jk,Jj],[Jf,Jo,Jp,Jw,Jk,Jj,Jb],[Jf,Jo,Jp,Je,Ja,Jc],[Jf,Jo,Jp,Je,Ja,Jc,Jb],[Jf,Jo,Ks,Je,Jk,Jj,Jc],[Jf,Jo,JO,Jd,Ja,Jc],[Jf,Jo,Jn,Je,Ja,Jc],[Jf,Jo,Jn,Je,Ja,Jc,Jb],[Jf,Jo,Jx,Je,Ja,Jc],[Jf,Jo,Jx,Je,Ja,Jc,Jb],[Jf,Jo,Jd,Jw,Ja,Jc],[Jf,Jo,Jd,Jw,Ja,Jc,Jb],[Jf,Jo,Jd,Je,JS,Ja,Jc],[Jf,Jo,Jd,Je,Ja,JC,Jc],[Jf,Jo,Jd,Je,Ja,Jc,Jh],[Jf,KV,Jd,Je,Ja,Jc,Jh],[Jf,Xq,Jd,Jk,Jj,Jc],[Jf,QA,Jd,Je,Ja,Jc],[Jf,Xs,Jd,Je,Ja,Jc],[Jf,J7,Jn,Ja,Jc,Jb],[Jf,J7,Jd,Ja,Jc,Jb],[Jf,Ju,Je,K8,Ja,Jc,Jb],[Jf,Ju,Je,Ja,JC,Jc,Jb],[Jf,Ju,Je,Ja,Jg,Jc,Jb],[Jf,Ju,Je,Ja,Jc,Jb,JD],[Jf,Ju,Je,Ja,Jc,Jb,Jh],[Jf,Ju,Je,Ja,Jc,JD],[Jf,Ju,Je,Ja,Jc,Jh],[Jf,Ju,Ja,Jg,Jc,Jb],[Jf,Qq,Je,Ja,Jc,Jb],[Jf,KY,Je,Ja,Jc,Jb],[Jf,Kr,Je,Ja,Jc,Jb],[Jf,KC,Ja,Jg,Jc,Jb],[Jf,Jp,Jw,Je,Ja,Jb],[Jf,Jp,Je,K8,Ja,Jc,Jb],[Jf,Jp,Je,Jk,Jj,J2],[Jf,Jp,Je,Ja,JC,Jc,Jb],[Jf,Jp,Je,Ja,Jg,Jc,Jb],[Jf,Jp,Je,Ja,Jc,JD],[Jf,Jp,Je,Ja,Jc,Jh],[Jf,Jp,Ja,Jg,Jc,Jb],[Jf,JI,Ks,Je,Jk,Jj,Jb],[Jf,JI,Jd,Je,Ja,Jb],[Jf,JI,Je,Ja,Jc,Jb],[Jf,JI,Je,Ja,Jb],[Jf,Ks,Je,Ja,Jc,Jb],[Jf,K6,Je,Ja,JC,Jc,Jb],[Jf,QN,Je,Ja,Jc,Jh],[Jf,Qk,Je,Ja,Jc,Jb],[Jf,JE,Jn,Je,Ja,Jb],[Jf,JE,Jd,Je,Ja,Jb],[Jf,JE,Je,Ja,Jc,Jb],[Jf,JE,Je,Ja,Jb],[Jf,KL,Jn,Je,Ja,Jc],[Jf,KL,Jd,Je,Ja,Jc],[Jf,Q9,Jd,Je,Ja,Jc],[Jf,JO,Jd,Ja,Jg,Jc,Jb],[Jf,XL,Je,Ja,Jc,Jb],[Jf,Jn,Je,JS,Jc,Jb],[Jf,Jn,Je,Ja,JC,Jc,Jb],[Jf,Jn,Je,Ja,Jg,Jc,Jb],[Jf,Jn,Je,Ja,Ko,Jc,Jb],[Jf,Jn,Je,Ja,Kp,Jc,Jb],[Jf,Jn,Je,Ja,Jc,JM],[Jf,Jn,Je,Ja,Jc,JD],[Jf,Jn,Je,Ja,Jc,Jh],[Jf,Jn,Je,Ja,KU,Jb],[Jf,Jn,Je,JC,Jc,Jb],[Jf,Jn,Ki,Ja,Jc,Jb],[Jf,Jn,Ja,Jg,Jc,Jb],[Jf,Js,Je,Ja,JC,Jc,Jb],[Jf,Js,Je,Ja,Jc,Jb],[Jf,XN,Je,Ja,Jc,Jb],[Jf,XP,Je,Ja,Jc,Jb],[Jf,J9,Je,Ja,Jc,Jb],[Jf,J0,Je,Ja,Jc,Jb],[Jf,Jm,Jd,Ja,Jg,Jc,Jb],[Jf,Jm,Je,Ja,Jc,Jb],[Jf,Jm,Ja,Jg,Jc,Jb],[Jf,Jx,Je,Jy,Ja,Jb],[Jf,Jx,Je,Ja,JC,Jc,Jb],[Jf,Jx,Je,Ja,Jg,Jc,Jb],[Jf,Jx,Je,Ja,Kp,Jb],[Jf,Jx,Je,Ja,Jc,JD],[Jf,Jx,Je,Ja,Jc,Jh],[Jf,Jx,Ja,Jg,Jc,Jb],[Jf,Vg,Je,Ja,Jc,Jb],[Jf,Jt,Je,Jy,Ja,Jc,Jb],[Jf,Jt,Je,JS,Ja,Jc,Jb],[Jf,Jt,Je,Ja,JC,Jc,Jb],[Jf,Jt,Je,Ja,Jc,Jh],[Jf,KS,Je,Ja,Jc,Jb],[Jf,VH,Je,Ja,Jc,Jb],[Jf,Kt,Je,Ja,Jc,Jb],[Jf,JG,Je,Ja,Jc,Jb],[Jf,JG,Je,Ja,Jc,Jh],[Jf,Jd,Jw,Je,Ja,Jc,Jh],[Jf,Jd,Jw,Ja,Jg,Jc,Jb],[Jf,Jd,JV,Je,Ja,Jc,Jh],[Jf,Jd,KO,Ja,Jc,Jb],[Jf,Jd,KP,Je,Ja,Jc,Jh],[Jf,Jd,KP,Ja,Jg,Jc,Jb],[Jf,Jd,KP,Ja,Jc,JD],[Jf,Jd,0xcccccccc444c444c,Ja,Jc,Jb],[Jf,Jd,QS,Je,Ja,Jc,Jh],[Jf,Jd,Je,K8,Ja,Jc,Jh],[Jf,Jd,Je,VP,Ja,Jc],[Jf,Jd,Je,Kh,Ja,Jb],[Jf,Jd,Je,JZ,Ja,JC,Jb],[Jf,Jd,Je,JZ,Ja,Jb],[Jf,Jd,Je,QD,Ja,Jc,Jb],[Jf,Jd,Je,JA,Ja,Jb],[Jf,Jd,Je,JS,Ja,Jc,JD],[Jf,Jd,Je,JS,Jc,Jh],[Jf,Jd,Je,Yi,Ja,Jc,Jb],[Jf,Jd,Je,Ja,0xfff0fff0fff2fff2,Jc,Jb],[Jf,Jd,Je,Ja,VT,Jc,Jb],[Jf,Jd,Je,Ja,K9,Jc,Jb],[Jf,Jd,Je,Ja,JC,Jc,JD],[Jf,Jd,Je,Ja,JC,Jc,Jh],[Jf,Jd,Je,Ja,J6,Jc,Jb],[Jf,Jd,Je,Ja,JJ,Jc],[Jf,Jd,Je,Ja,Jz,Jc],[Jf,Jd,Je,Ja,Jz,Jc,Jb],[Jf,Jd,Je,Ja,JR,Jc,Jb],[Jf,Jd,Je,Ja,J3,Jc,Jb],[Jf,Jd,Je,Ja,Jq,Jb],[Jf,Jd,Je,Ja,JP,Jc,Jb],[Jf,Jd,Je,Ja,JF,Jc,Jb],[Jf,Jd,Je,Ja,Kx,Jc,Jb],[Jf,Jd,Je,Ja,Vn,Jc,Jb],[Jf,Jd,Je,Ja,Jg,Jc,Jh],[Jf,Jd,Je,Ja,YC,Jb],[Jf,Jd,Je,Ja,VZ,Jb],[Jf,Jd,Je,Ja,Jc,JK],[Jf,Jd,Je,Ja,Jc,V2],[Jf,Jd,Je,Ja,Jc,Km],[Jf,Jd,Je,Ja,Jc,JM],[Jf,Jd,Je,Ja,Jc,Vq],[Jf,Jd,Je,Ja,Jc,J2],[Jf,Jd,Je,Ja,Jc,Kj],[Jf,Jd,Je,JC,Jc,Jh],[Jf,Jd,0xcccccccceeeceeec,Ja,Jc,Jb],[Jf,Jd,Qu,Ja,Jc,Jb],[Jf,Jd,Ki,Ja,Jc,Jb],[Jf,Jd,Ja,JC,Jg,Jc,Jb],[Jf,Jd,Ja,Jq,Jg,Jc,Jb],[Jf,Jd,Ja,Jq,Jg,Jb],[Jf,Jd,Ja,QT,Jc,Jb],[Jf,Jd,Ja,JF,Jg,Jc,Jb],[Jf,Jd,Ja,QW,Jc,Jb],[Jf,Jd,Ja,0xfffcfffcdddcdddc,Jc,Jb],[Jf,Jd,Ja,Jg,Kp,Jc,Jb],[Jf,Jd,Ja,Jg,Jc,Jb,Jh],[Jf,Jd,Ja,Jg,Jc,Jh],[Jf,XY,Je,Ja,Jc,Jb],[Jf,KM,Je,Ja,Jc],[V8,Ji,Jd,Ja,Jc,Jb],[Kf,JB,Jo,Jd,Ja,Jc],[Kf,Jn,Jd,Ja,Jg,Jc,Jb],[Kf,Jd,Je,JS,Ja,Jc,Jb],[Kf,Jd,Ja,Jz,Jc,Jb],[Q1,Ji,Jd,Ja,Jc,Jb],[Q1,Jd,Je,Ja,Jc,Jh],[JB,Jv,Jl,Jd,Je,Jc],[JB,Jv,Jo,Jd,Je,Ja,Jc],[JB,Ji,Jl,Jd,Jc,Jb],[JB,Ji,Jo,Jd,Ja,Jc,Jb],[JB,Ji,Jd,Ja,JJ,Jc,Jb],[JB,Ji,Jd,Ja,Jc,Jb,JK],[JB,Ji,Jd,Ja,Jc,Jb,JD],[JB,Ji,Jd,Jg,Jc,Jb],[JB,Jl,Js,Je,Ja,Jc],[JB,Jl,Jd,KO,Jc,Jb],[JB,Jl,Jd,Je,JA,Ja],[JB,Jl,Jd,Je,Jc,Jh],[JB,JN,Jd,Je,Ja,Jc,Jb],[JB,JN,Jd,Je,Jc,Jb],[JB,Kw,Jd,Je,Jc,Jb],[JB,QK,Jd,Je,Ja,Jc,Jb],[JB,Jo,Jd,Jw,Ja,Jc,Jb],[JB,Jo,Jd,KO,Ja,Jc,Jb],[JB,VA,Jd,Je,Ja,Jc,Jb],[JB,JI,Jd,Je,Ja,Jb],[JB,Js,Je,Ja,Jc,Jb],[JB,Jm,Je,Ja,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 827) (nx := stop_x_5) (decHints stop_P 2359 [0x417f40f11f05a3df,0xf0408f040f00f50f,0xdf304a12df040600,0x9a2df04062304e42,0x3543df03430a4043,0x2df4060640404040,0xf4040406434a2310,0x154933df69c21049,0x2043df04413df3b9,0xf01a1311b1304061,0xc6f219f3b13b12ab,0xf31df2133badbd31,0x3df23bd423193b2d,0x5202df2024131993,0x61f0543df443df31,0xdf6d20f0d3d15046,0xd150206160d158c1,0x23b81f041df2cd33,0xb323b30f36f4d2df,0xb62d1f7d31010405,0xfde2df226f040233,0xde1f224f3f2df0d0,0x4f624f71f16f30f8,0xb62a7d3a01623b23,0x36f101281f040233,0x2e2f64df1f8de1f2,0x047f121f2fa2f03b,0x2f303f13f1054f13,0x3003f1341dff7f0f,0xb3154f8b13131010,0xf01013f03df03419,0x02f01f83df21b93d,0x23b051df313b0105,0xf0126e6f31323f23,0x10d3f12101391fa2,0xf01091f3133f212f,0xa046f64f10433ff7,0x1df3b02020202020,0x991df23b9bf0cd5c,0x02a8f03b70f0206d,0x60f2106a1f60fe0f,0x3b80f1255f13b613,0x0d9f1422f1231316,0x1056056f1062f201,0x60105a1df74f1020,0x060641df606640df,0x1df7af142160243f,0xf42f52b8f164cfe1,0x12062602050101a8,0xb3036c1df2b1f32f,0x1461052f1606f0f3,0xb80f1216f5f124cf,0xdf12f5fe11df0d13,0x0fb1df260403d7c1,0x12f0f061626cf7af,0x1616f5f18c1df3b0,0xf06b1f040629c1df,0xb1616f5f6cf14660,0xf3b6163b121670f3,0x2f0b1f20fa91df70,0x53f080f3bf0f42f5,0x101462616012160f,0x0120206012106020,0xf63f030601210602,0x0f84f01010a1940d,0x01f090f9c2af8bf4,0x4ff2fb4f090f2103,0xc01df94fa4f0a9dd,0x3b02f01df91f0a21,0xdca41df93f083f20,0xf0b41df266f73f03,0x92f02320203c4fa7,0x92fd8f020e0f282f,0xcf032101c8f03a0f,0x2120203b194f3b25,0x1f73f72fe4fe5f20,0xf3a4fc8f92f0a1f0,0x5f03d8f02f4f0283,0x02060f2011f90f3e,0x020202020a230202,0x3b20120202020202,0xf3b70f35f0e8fa6f,0x0170f86f96f15f25,0x0202033b21030491,0x19ccbf120dc12501,0x619c219c161c1f9c,0x121f3a3f515151a1,0x9db2f157f9d6ab6f,0x6159d21f2101a3f5,0xf8f3af3b33b21b6f,0x31f16564afdc6131,0xf613245f321dc6dc,0xa0f151a0f51bafa0,0x09fa3f163b28fa61,0x1df21bd3221f11b5,0x651216248f126143,0xf5131ab3fd6f7c31,0x01026216238f1219,0x060375f06060dcf6,0x1df3409c21060121,0x6312df7d101c2f74,0xdf0219c01d2f9c12,0x007fb41df249c941,0xdf9c1319c127f90f,0xc2f095f15f9c1841,0xc3fd2fa41dfc41df,0xdf8d00f37f90f09c,0x012641df541df512,0x59f0b9c85fc3f07f,0x8f29f1f6f0202020,0xfcbf27f22f37f0b9,0x5ebf052069f84f95,0x068c620120202020,0xf89f677f367fd7f1,0x1316a94ffbfa3f21,0xf0d42df3177f5136,0xd32dfa01a3cfa11d,0x9d019d089f521df1,0x86fa1a19d6af1a1a,0x7fa09dfbf0a030a0,0x21df03fe32df4d08,0xdf133f09d99f0126,0x2131310a42df69f0,0xdf32a1a120a23121,0x9f1bf0dfa9f619f0,0x42df1e3f32f20cfb,0x87fa29f0df054fad,0xdfb4f63fb6fa656f,0xb3f3030301303f42,0x4f210a0f42df32a0,0x75f2cf60762df617,0x60106060e9ff3f31,0x103101010b101010,0xff9f0310101cf610,0xf45f0af31043f11a,0x666fc4f901df3031,0x621323130202e9f0,0x233b0f31dfd72df2,0x0406060103940df0,0xdf83f36c7f1cf17f,0x6f9f1f82df340011,0xa2df2152dc0b5fdc,0x603f3f0310092df7,0x36dc60af13535b60,0xdc02af3901df025f,0x60603940df069b30,0x111df639f092df30,0x22cf0606283f364f,0xf492dfc7f0202060,0x1afd9f97f192dfe1,0x5af30303dcb7f062,0x017a2df03040246f,0xdf03402303132362,0xfa11df3cf0603940,0x6afd7f020940df13,0x2a5f13143112fb2f,0xd2df29bf55f37af1,0x0405b323b0041df4,0x2040233b62613101,0xf2df002fde2dfe7f,0xaf6321df2c9f9af2,0x1803df721df03b2a,0xf515903df3013010,0xd8fa1caf0a0f01a0,0x03096fa131a0f151,0x3dff1f02030a0f0a,0xf01029afebfcafa0,0x3df01010aa0f921d,0x62bf0df023621ae0,0xc5faa9f0b59f0323,0xf60b1f20e3fa2032,0xa2faf7f12301f03d,0xa0413dfa20602030,0x0dfa30a460233b62,0xdfa3011fa608f07f,0x11fd6f53f18f38f0,0xdf41b13b65f3fbf0,0xb02141df89f10633,0x012606e6f1733df3,0xb13b32dbf31833df,0xa6f19fa1bf161323,0x1209c02121012301,0x61f233b126131090,0x1daf515af111df04,0xf011df1040c5ff4f,0xe03dff4fd5ffafc5,0x7f104012721df120,0x36231202e5f1202a,0x42123030833dfbbf,0x04319033b0203043,0xf031040a13c6f013,0x0519c3013341df47,0xd5f52f441df0c2f3,0x1216142123d3f031,0xdf48f3bad23b1212,0xfc1f4af3b3af1431,0x3b57fbaf79f0c11d,0x143df9428f80f80f,0x190223f3b0203140,0xa13f8f012e43df43,0xb5f1040123203042,0xb304912eaf3b1202,0x09f067f131153df1,0x40243df913b2d231,0x3df91202131553df,0xdf321bf013124034,0xeaf2f0f03d2f0853,0x43df9312010a0620,0x13143233b12a1310,0x130202023b36cf1a,0x0a076f3f31df1a13,0xa77f1316010a0602,0x10a005fa13141df1,0x20202dafac2f3030,0x4020203023202023,0xb1faf441df02c7f0,0xf09af101873df211,0x3b02241df99f921d,0xdfa31df211b10402,0x0df8af85fb7f0973,0xb258f020bf1202ee,0xbe7f81f202102023,0x0202020202a31df3,0x4caf020102020202,0x441df02008f207f0,0x8faafc3fe83dfe2f,0x101010200bf2f0f1,0x10150f741df02050,0x2a292060101062f2,0xf42121540124262a,0x1423f2429243051d,0x3502320209012014,0x1df68f20f91df202,0x1df420c242342025,0x0268f020c468f225,0x1df0be1df2020202,0xdf2020ce1df204bd,0x4202020402020ee1,0x023268f32468f20c,0x4152150ace1df202,0x02018c3242940c1b,0x0c92df4023020321,0x00230305b0230903]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[JB,Jm,Ja,Jg,Jc,Jb],[JB,Jd,Vi,Je,Ja,Jc,Jb],[JB,Jd,Je,X6,Ja,Jc,Jb],[JB,Jd,Je,Kh,Ja,Jb],[JB,Jd,Je,JA,Ja,Jb],[JB,Jd,Je,Ja,Jz,Jc,Jb],[JB,Jd,Je,Ja,Jq,Jb],[JB,Jd,Je,Ja,Kx,Jc,Jb],[JB,Jd,Je,JC,Jc,Jb],[JB,Jd,Je,J6,Jc,Jb],[JB,Jd,Je,JR,Jc,Jb],[JB,Jd,Ja,Jq,Jg,Jb],[4294115314,Jd,Je,Ja,Jc,Jb],[4294180848,Jd,Je,Ja,Jc,Jb],[Qd,Jd,Je,Ja,JR,Jc,Jb],[Qd,Jd,Je,Ja,Jc,Jb],[4294639600,Jd,Je,Ja,Jc,Jb],[Ky,Ji,Jd,Ja,Jc,Jb],[Ky,Jl,Jd,Je,Ja,Jc],[Ky,Jl,Jd,Je,Ja,Jc,Jb],[Ky,Jo,Jd,Je,Ja,Jc],[Ky,Jo,Jd,Je,Ja,Jc,Jb],[Ky,Jn,Je,Ja,Jc,Jb],[Ky,Jd,Je,0xccccccccfffefffe,Ja,Jc,Jb],[Ky,Jd,Je,Ja,JC,Jc,Jb],[Ky,Jd,Je,Ja,Jg,Jc,Jb],[Ky,Jd,Je,Ja,Jc,JD],[Ky,Jd,Je,Ja,Jc,Jh],[Ky,Jd,Ja,Jg,Jc,Jb],[V9,Jd,Ja,Jq,Jg,Jb],[V9,Jd,Ja,Jg,Jc,Jb],[Qe,Jd,Je,Ja,JP,Jc,Jb],[Qe,Jd,Je,Ja,Jc,Jb],[JQ,JH,Jd,Ja,Jg,Jc,Jb],[JQ,Ji,Jd,Ja,Jc,Jb],[JQ,JW,Jd,Je,Ja,Jc,Jb],[JQ,JW,Jd,Ja,Jg,Jc,Jb],[JQ,Ju,Jd,Je,Ja,Jc,Jb],[JQ,Ju,Jd,Ja,Jg,Jc,Jb],[JQ,Jp,Jd,Je,Ja,Jc,Jb],[JQ,Jp,Jd,Ja,Jg,Jc,Jb],[JQ,Jn,Jd,Ja,Jg,Jc,Jb],[JQ,Jx,Jd,Ja,Jg,Jc,Jb],[JQ,Jd,Je,Jy,Ja,Jc,Jb],[JQ,Jd,Je,Ja,J4,Jc,Jb],[JQ,Jd,Je,Ja,Jc,Jh],[JQ,Jd,Jy,Ja,Jg,Jc,Jb],[JQ,Jd,Ja,J4,Jg,Jc,Jb],[JQ,Jd,Ja,Jg,Jc,Jh],[Jv,Vt,Jd,Je,Ja,Jb],[Jv,Ji,Jl,Jd,Ja,Jc,Jb],[Jv,Ji,Jd,Ja,Jc,Jb,Jh],[Jv,Jl,Jp,Jd,Je,Ja,Jb],[Jv,Jl,Jd,Je,Jy,Ja,Jb],[Jv,JN,Jd,Je,Ja,Jc,Jb],[Jv,KC,Ja,Jg,Jc,Jb],[Jv,Jp,Jn,Je,Ja,Jb],[Jv,Jp,Jd,Ja,Jg,Jb],[Jv,J8,Je,Ja,J6,Jc,Jb],[Jv,J8,Je,Ja,Jc,Jb],[Jv,Js,Je,Ja,Jc,Jb],[Jv,J9,Jd,Je,Ja,Jb],[Jv,Jm,Jd,Ja,Jg,Jc,Jb],[Jv,Jm,Je,Ja,Jc,Jb],[Jv,Jm,Ja,Jg,Jc,Jb],[Jv,Jd,Je,Jy,Ja,Jb,Jh],[Jv,Jd,Je,Ja,JC,Jc,Jb],[Jv,Jd,Je,Ja,Jz,Jc,Jb],[Jv,Jd,Je,Ja,J3,Jc,Jb],[Jv,Jd,Qu,Ja,Jc,Jb],[Jv,Jd,Ki,Ja,Jc,Jb],[Jv,Jd,Jy,Ja,Jg,Jb],[Jv,Jd,Ja,J6,Jg,Jc,Jb],[Jv,Jd,Ja,Jq,Jg,Jb],[Jv,Jd,Ja,KE,Jg,Jc,Jb],[Jv,Jd,Ja,QW,Jc,Jb],[Jv,Jd,Ja,0xfffcfffcccccfffc,Jc,Jb],[Jv,Jd,Ja,Jg,Jc,Jb,Jh],[42950328330,Jd,Je,Ja,Jc,Jb],[Q2,Jn,Je,Ja,Jc,Jb],[Q2,Jd,Ja,Jg,Jc,Jb],[Q3,Jd,Je,Ja,JC,Jb],[Xa,Jd,Je,Ja,JR,Jb],[Vu,Jd,Ja,Jg,Jb,Jh],[0x00020002000a000a,Jd,Je,Ja,Jc,Jb],[KG,Jd,Je,Ja,Jc,Jb],[KG,Jd,Ja,Jg,Jc,Jb],[0x0002000a0002000a,Jd,Je,Ja,Jc,Jb],[Q4,Jd,Ja,Jq,Jg,Jb],[Q4,Jd,Ja,Jg,Jc,Jb],[0x00030000ffff0000,Jd,Ja,Jg,Jc,Jb],[Q5,Jm,Jd,Ja,Jg,Jc,Jb],[Q5,Jm,Ja,Jg,Jc,Jb],[0x00080008000a000a,Jd,Je,Ja,Jc,Jb],[Qp,Ji,Jd,Ja,JJ,Jc,Jb],[Qp,Ji,Jd,Ja,Jc,Jb],[Qp,Jd,Je,Ja,Jc,Jb],[Vv,Ji,Jd,Ja,Jc,Jb],[0x000a000a0000000a,Jd,Je,Ja,Jc,Jb],[0x000a000a00080008,Jd,Je,Ja,Jc,Jb],[JH,Ji,J0,Ja,Jc,Jb],[JH,Ji,Jd,Ja,JJ,Jc,Jb],[JH,Ji,Jd,Ja,Jc,Jb,JK],[JH,Ji,Jd,Jg,Jc,Jb],[JH,Jo,Jd,Jw,Ja,Jc,Jb],[JH,QA,Jd,Je,Ja,Jc,Jb],[JH,JI,Jd,Je,Ja,Jb],[JH,Js,Je,Ja,Jc,Jb],[JH,J0,Je,Ja,Jc,Jb],[JH,Jm,Je,Ja,Jc,Jb],[JH,Jm,Ja,Jg,Jc,Jb],[JH,KS,Je,Ja,Jc,Jb],[JH,JG,Je,Ja,Jc,Jb],[JH,Jd,Je,Kh,Ja,Jb],[JH,Jd,Je,JA,Ja,Jb],[JH,Jd,Je,Ja,JJ,Jc,Jb],[JH,Jd,Je,Ja,Ym,Jb],[JH,Jd,Je,Ja,Jq,Jb],[JH,Jd,Je,Ja,Jr,Jc,Jb],[JH,Jd,Je,Ja,0xfffd0000fffd0000,Jb],[JH,Jd,Je,JC,Jc,Jb],[JH,Jd,Je,JR,Jc,Jb],[JH,Jd,Je,J3,Jc,Jb],[JH,Jd,Ja,Jq,Jg,Jb],[JH,Jd,Ja,Jr,Jg,Jc,Jb],[Vw,Jl,Jd,Je,JA,Ja,Jb],[Vw,Jl,Jd,Je,Ja,Jc,Jb],[Xc,Jt,Je,Ja,Jc,Jb],[Vx,Jd,Ja,Jq,Jg,Jb],[Ji,K4,Jd,Ja,Jc,Jb],[Ji,Xd,Jd,Ja,Jc,Jb],[Ji,Jl,Js,Jd,Ja,Jc,Jb],[Ji,Jl,Js,Ja,Jc,Jb],[Ji,Jl,J0,Jd,Ja,Jc,Jb],[Ji,Jl,Jt,Jd,Ja,Jc],[Ji,Jl,Jd,JA,Ja,Jc,Jb],[Ji,Jl,Jd,JA,Ja,Jb],[Ji,Jl,Jd,Ja,Ku,Jc,Jb],[Ji,Jl,Jd,Ja,JJ,Jc],[Ji,Jl,Jd,Ja,Jc,Jb,JK],[Ji,Jl,Jd,Ja,Jc,JK],[Ji,Jl,Jd,Ja,Qw,Jb],[Ji,Jl,Jd,Jc,Jb,Jh],[Ji,Jl,KN,Ja,Jc,Jb],[Ji,JN,Jd,Ja,Jc,Jb],[Ji,JN,Jd,Ja,Jc,Jb,JK],[Ji,Qg,Jd,Ja,Jc,Jb],[Ji,Jo,Jn,Jd,Ja,Jc,Jb],[Ji,Jo,Jt,Jd,Ja,Jc],[Ji,KC,Ja,Jc,Jb],[Ji,JI,Jt,Jd,Ja,Jb],[Ji,JI,Jd,Ja,Jb],[Ji,J5,Jd,Ja,Jb],[Ji,JE,Jd,Ja,Jb],[Ji,KL,Jd,Ja,Jc,Jb],[Ji,KI,Jd,Ja,Jc,Jb],[Ji,Jn,Jd,Ja,JJ,Jc,Jb],[Ji,Jn,Jd,Ja,Jc,Jb,JK],[Ji,Jn,Jd,Ja,Jc,Jb,JD],[Ji,Jn,Jd,Jg,Jc,Jb],[Ji,Js,Jd,Ja,Jc,Jb],[Ji,Js,Je,Ja,Jc,Jb],[Ji,Js,Ja,Jc,Jb],[Ji,XQ,Jd,Ja,Jc,Jb],[Ji,J0,Jd,Ja,Jc,Jb,Jh],[Ji,Jm,Jd,Ja,Jc,Jb],[Ji,Jm,Ja,Jc,Jb],[Ji,Jt,Jd,Je,Ja,Jc,Jh],[Ji,Jt,Jd,Ja,JJ,Jc],[Ji,Jt,Jd,Ja,J3,Jc,Jb],[Ji,Jt,Jd,Ja,Jc,Jb,JK],[Ji,Jt,Jd,Ja,Jc,Jb,Jh],[Ji,Jt,Jd,Ja,Jc,JK],[Ji,Jt,Jd,Ja,Jc,JD],[Ji,Jt,Jd,Ja,Jc,Jh],[Ji,Jt,Jd,Ja,QY,Jb],[Ji,Jt,Ja,Jc,Jb,JU],[Ji,Ql,Jd,Ja,Jc,Jb],[Ji,Ql,Jd,Ja,Jc,Jb,JK],[Ji,Kt,Jd,Ja,Jc,Jb],[Ji,JG,Jd,Ja,Jc,Jb],[Ji,JG,Jd,Ja,Jc,Jb,Jh],[Ji,Jd,QP,Ja,Jc,Jb],[Ji,Jd,Kg,Ja,Jc,Jb],[Ji,Jd,0xaaaeaaae00000000,Ja,Jc,Jb],[Ji,Jd,QQ,Ja,Jc,Jb],[Ji,Jd,KM,Ja,Jc],[Ji,Jd,KM,Ja,Jc,Jb],[Ji,Jd,Je,Ja,Jc,Jb,JM],[Ji,Jd,VP,Ja,Jc,Jb],[Ji,Jd,Kh,Ja,Jb],[Ji,Jd,Vl,Ja,Jc,Jb],[Ji,Jd,JA,Ja,Jb],[Ji,Jd,Kn,Ja,Jc,Jb,JK],[Ji,Jd,Kn,Jc,Jb,Jh],[Ji,Jd,Ja,JC,Jc,Jb],[Ji,Jd,Ja,J6,Jc,Jb],[Ji,Jd,Ja,Ku,Jc,Jb,Jh],[Ji,Jd,Ja,JJ,Jz,Jc,Jb],[Ji,Jd,Ja,JJ,Jc,Jb,Jh],[Ji,Jd,Ja,JJ,Jc,Jh],[Ji,Jd,Ja,Jz,Jc,Jb],[Ji,Jd,Ja,Kd,Jb],[Ji,Jd,Ja,VW,Jc,Jb],[Ji,Jd,Ja,J3,Jc,Jb],[Ji,Jd,Ja,Jq,Jb],[Ji,Jd,Ja,Jr,Jc,Jb],[Ji,Jd,Ja,K3,Jc,Jb],[Ji,Jd,Ja,Ko,Jc,Jb,Jh],[Ji,Jd,Ja,KT,Jc,Jb,Jh],[Ji,Jd,Ja,Jc,Q0,Jb],[Ji,Jd,Ja,Jc,Jb,JK,Jh],[Ji,Jd,Ja,Jc,Jb,JK,V4],[Ji,Jd,Ja,Jc,Jb,V2],[Ji,Jd,Ja,Jc,Jb,JL],[Ji,Jd,Ja,Jc,Jb,J1],[Ji,Jd,Ja,Jc,Jb,JM],[Ji,Jd,Ja,Jc,Jb,Kj],[Ji,Jd,Ja,Jc,JK,Jh],[Ji,Jd,Ja,Jc,JL],[Ji,Jd,Jg,Jc,Jb,Jh],[Ji,KN,Ja,Jc,Jb],[K4,Jd,Je,Ja,Jc,Jb],[Q6,Jd,Ja,Jc,Jb,Jh],[Xd,Jd,Ja,Jc,Jb],[KQ,Jl,Jd,Ja,Jc,Jb],[KQ,Qg,Jd,Ja,Jc,Jb],[KQ,Jt,Jd,Ja,Jc,Jb],[KQ,Jd,Ja,Jc,Jb,Kj],[KQ,Jd,Ja,Jc,Jb,Jh],[KB,Jd,Ja,Jg,Jc,Jb],[JW,Js,Je,Ja,Jc,Jb],[JW,Jm,Je,Ja,Jc,Jb],[JW,Jm,Ja,Jg,Jc,Jb],[JW,Jd,Je,Ja,Jr,Jc,Jb],[JW,Jd,Ja,Jq,Jg,Jb],[JW,Jd,Ja,Jr,Jg,Jc,Jb],[JW,Jd,Jg,Jc,Jb,Jh],[Jl,Kw,Jd,Je,Ja,Jc],[Jl,Qi,Jd,Je,Ja,Jc,Jb],[Jl,J7,Jd,Ja,Jc,Jb],[Jl,VC,Jd,Je,JA,Ja,Jb],[Jl,Ju,Js,Je,Ja,Jc,Jb],[Jl,Ju,Jd,Je,JA,Ja,Jb],[Jl,Ju,Jd,Je,Jc,Jb,Jh],[Jl,Jp,Js,Je,Ja,Jc,Jb],[Jl,Jp,Jd,Jw,Je,Ja,Jb],[Jl,Jp,Jd,Je,JA,Ja,Jb],[Jl,Jp,Jd,Je,Jc,Jb,Jh],[Jl,KK,Js,Je,Ja,Jc,Jb],[Jl,KK,Jd,Je,Ja,Jc,Jb],[Jl,JE,Jd,Je,Ja,Jb],[Jl,KZ,Jd,Je,Ja,Jc,Jb],[Jl,QC,Jd,Je,Ja,Jc,Jb],[Jl,KH,Jd,Je,Ja,Jc,Jb],[Jl,VF,Jd,Ja,Jc,Jb],[Jl,VF,KN,Ja,Jc,Jb],[Jl,Vb,Jd,Ja,Jc,Jb],[Jl,K0,Js,Je,Ja,Jc,Jb],[Jl,K0,Jd,Je,JA,Ja,Jb],[Jl,K0,Jd,Je,Ja,Jc,Jb],[Jl,Jn,Js,Je,Ja,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 827) (nx := stop_x_5) (decHints stop_P 2063 [0x8c2dfbc2df05a3df,0x020451df20ce2df2,0xb102020c21521502,0x201eb10202303211,0x010204024207cf20,0xdf320c1c2020411b,0x03f33df551df0e33,0x751df30351c017cf,0x204773df2011b020,0x2121320202151df0,0xf320c92525253231,0x51df9d51df0c951d,0xf951df3a00c034ab,0x5054851df30cd51d,0x0913103040101010,0x3030391390131919,0x34019131c20c2101,0xf2d51df043039091,0x51df01e51df0983d,0x211b673df210414f,0x21cc104121fd1fd1,0xd0c161df31c02fd1,0x34fd461df361df9f,0x61dfa0cfd3fd00c0,0xc2060c2404261df0,0x0109012420c20120,0x20ab230c27d03204,0xdfb61df108dd41df,0xa0320ab761df2f61,0x0bb014d88f20bb30,0x1dffd961dfe1f012,0xf1f1016b2071dfa6,0xd150ac861df271df,0x61df9203023fb0cf,0xdf01052024203fdc,0xd61dffd2171df661,0xe61df42d51df10fb,0x61df420202e2f4fd,0x8cf0212012d61df7,0x1f30871df2010401,0x10491010a9cf0209,0xd22df30201202032,0xf0732df101210301,0x0133f671df02d71d,0x971df19b304139b1,0xcf8cf2320402319b,0xf112f020101239b9,0x2df002f7c2df003d,0x71dfcb103d2df2ec,0xb1212320405b3236,0xdf10fcc2dfd0f23c,0xe2dfc71df20406c2,0xbb71df1771dfcb0b,0x3df0ebe71df4cb2c,0x2540d33df94012f0,0x2020203020120451,0xdf1163df41212303,0xfc571dfb71df0e53,0x971df010e71df120,0x020673df21204101,0x20201c71df212101,0x01e71df040202120,0x1202020102106106,0x0cb4010409b40140,0x40204af71df09405,0xf310101643142040,0x0402362481df281d,0x1df381dfacf21012,0xb42881df6581df78,0x1b11b7b401943145,0x1b12102bf1b101b1,0x12041b81df1b11b1,0xe2df04040106b2cc,0xf81df41426f2df42,0x2291df0d1431046b,0x1df191df21621046,0x0df4231213104009,0x0430149b40120264,0x021491df46019431,0x21401020491df404,0x0610302159601240,0x3130302060403013,0x4020402943060941,0x13030591df404042,0x4021430319313030,0x1040214314030210,0x437bf303101021c9,0x40401b1030694313,0x21c0404691df0140,0x1df1eb691df591df,0xb101010310302079,0xdf41b412c73df101,0x7c1df64891df0151,0xfa91df10408c1df1,0x20200c0200c0991d,0x0404e0f2da1df020,0xfa1dfea1df24b1df,0x061ed1df6b120e0f,0xfa8f6d2b91df0106,0x020202020d91df3b,0xfda1df21401ea1df,0xffb120a1f240fa1d,0x1410150b1df12e1d,0xdf62e1df42ed1df4,0x520091df212141b1,0x40251df41c12b1df,0x1df1c4143b1df642,0xf02040251df46dc9,0x60f2040201044b1d,0x2401202640df0404,0x470f3bf1c0104604,0xf0210168f404268f,0x0bb1df9ab101ba1d,0x120678f212326156,0x203a1df32f606210,0xa1df032f1212a1df,0xb8ff52df062df124,0x3f101b91df6a1df0,0x208a1df29a1df104,0x16104021020640df,0x52eb1df05b723df2,0x15a23df602db1df1,0x1c1df68a1df2c1df,0xa1df2015ab09a1df,0x605b2bcf0150606a,0x2df046060206066b,0x2620426ba2df244a,0x1df2b1df40b1df04,0x1df060401b1df23b,0x46218cf02040267a,0xf12b2df5b1df2150,0xf5b1df6a1df03b2d,0x6125b10442f14620,0xdf5b06021020c1df,0x1df61015b25b28d2,0x1d23df210204026b,0x1df078f215461212,0x1f4a1df06152023a,0x15213bf21546242b,0x8f5b1dfab1df3bf2,0x1060522a1df0b1f7,0x3df65a1df0210102,0x1df616104013df11,0x6160013dfc91df8b,0x0601606061610402,0x0202101453f1a1df,0xfa23df5b0105b201,0x0121c1df6160723d,0x1df1046121010261,0x0210162f0d91dfab,0xf31843df301062f2,0x171047121bcf943d,0x0401210101209012,0x1df2cb1df4a83df2,0xf0a1df040cb1df3c,0x4040640df404f91d,0xf01041ca1df40401,0x4663df1563dfc93d,0x3df24024963df215,0x63df2b2df40c2486,0x91df5b1df1563df8,0x23b2df4140c42061,0x8f046963df663df4,0x01201010101280f7,0xc140401212502042,0x63df1c02024b2df1,0xc021024201c16027,0x1df0202a83df1c01,0x863df40204021c3c,0x20404cb1df963df1,0x0c51219b1df963df,0x1dfbcf0101010104,0x1df1c1df1db1df2c,0x1df863df401010eb,0x1401cb1df4620f8b,0x046f0f2c93df4010,0xf102610120412142,0xdf6c1df9c1df7c1d,0x1df04040202045c1,0xc1df1010401404cc,0x0610601010bc1dfa,0x2593df5251040401,0xb0d1df05dc1dffb0,0xdffbfc1dfec1df0f,0x9b40403571df0661,0x4103140153d1df03,0xfcb1040204040409,0x1c4d1df404012d1d,0xb40101047b410102,0xf21c01045d1df041,0x40405d1df4014d1d,0x202be1df02040402,0x11b6031204ee1df0,0x03040140dcf34042,0xe1df42802df272df,0x42c02df030372f21,0x02df472df02cd1df,0x420301f20e1df42c,0xdfc22df029b90f23,0x532df6172df02dd1,0x22df0272df94f2bb,0x9ba230a4f1e1df2c,0x2f0dd1df462df9b0,0x017d1df82f0219b8,0x0314c1762dfad1df,0x0272df9b0366fc4f,0x18bf02472df03d4f,0xf020410bb572df15,0xdf0402021202f72d,0xf040402021202f72,0x2df9b0401404082d,0xe4f0282df1092f28,0x82df0a92df92f19b,743532246054]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[Jl,Jn,Jd,Je,JA,Ja,Jb],[Jl,Js,Jx,Je,Ja,Jc,Jb],[Jl,Js,Je,Jy,Ja,Jc,Jb],[Jl,J0,Jd,Je,Ja,Jc,Jb],[Jl,Jx,Jd,Je,JA,Ja,Jb],[Jl,KS,Jd,Je,Ja,Jc,Jb],[Jl,JG,Jd,Je,Ja,Jc,Jb],[Jl,Jd,Kz,Je,Ja,Jc,Jb],[Jl,Jd,KO,Ja,Jc,Jb],[Jl,Jd,Qt,Ja,Jc,Jb],[Jl,Jd,Je,Jy,JA,Ja,Jb],[Jl,Jd,Je,Jy,Jc,Jb,Jh],[Jl,Jd,Je,JA,Ja,Ys,Jb],[Jl,Jd,Je,Ja,Ku,Jc,Jb],[Jl,Jd,Je,Ja,Kd,Jb],[Jl,Jd,Je,Ja,Kp,Jc,Jb],[Jl,Jd,Je,Ja,KT,Jc,Jb],[Jl,Jd,Je,Ja,Jc,V0,Jb],[Jl,Jd,Je,Ja,Jc,Jb,JL],[Jl,Jd,Je,Ja,Jc,Jb,J1],[Jl,Jd,Je,Ja,Jc,Jb,JM],[Jl,Jd,Je,Ja,Jc,Jb,Kj],[Jl,Jd,Je,Ja,Jc,JK],[Jl,Jd,Je,Ja,Jc,KA],[Jl,Jd,Je,Ja,Jc,JL],[Jl,Jd,Je,Ja,Jc,J1],[Vy,Jd,Je,Ja,Jc,Jb],[Vy,Jd,Je,Ja,Jc,Jb,KA],[Vy,Jd,Je,Ja,Jc,KA],[Xf,Jd,Je,Ja,Jc,Jb],[Xf,Jd,Je,Ja,Jc,Jb,J1],[Q7,Jd,Je,Ja,Jc,Jb],[Q7,Jd,Je,Ja,Jc,Jb,Km],[Xg,Jd,Je,Jc,Jb,Jh],[Qy,Jd,Je,Ja,Jc,Jb],[Qy,Jd,Je,Ja,Jc,Jb,J2],[JN,Ju,Jd,Je,Ja,Jc,Jb],[JN,Jp,Jd,Je,Ja,Jc,Jb],[JN,Jn,Jd,Je,Ja,Jc,Jb],[JN,Vc,Jd,Je,Ja,Jc,Jb],[JN,Jx,Jd,Je,Ja,Jc,Jb],[JN,Jt,Jd,Je,Ja,Jc],[JN,Jd,XZ,Je,Ja,Jc,Jb],[JN,Jd,JV,Ja,Jc,Jb],[JN,Jd,Je,Jy,Ja,Jc,Jb],[JN,Jd,Je,0xfff00000fff30000,Ja,Jc,Jb],[JN,Jd,Je,Ja,Jc,Jb,JK],[JN,Jd,Je,Ja,Jc,Jb,JU],[JN,Jd,Je,Jc,Jb,Jh],[Kw,Jd,Je,Ja,Jc],[Kw,Jd,Je,Ja,Jc,Jb],[Kw,Jd,Je,Ja,Jc,Jb,Jh],[Kw,Jd,Je,Ja,Jc,Jh],[Kw,Jd,Je,Jc,Jb],[Kw,Jd,Je,Jc,Jb,Jh],[Qg,K7,Je,Jy,Ja,Jc,Jb],[Qg,Jd,Je,Ja,Jc,Jb,Kj],[Xh,Jd,Je,Ja,Jc,Jb,Jh],[0x000fffff000ccccc,Jd,Je,Ja,Jc,Jb],[0x22202220aaaaaaaa,Jd,Je,Ja,Jc,Jb],[0x2220fff02220fff0,Jd,Je,Kh,Ja,Jb],[KJ,Jd,Ja,Kx,Jc,Jb],[QI,Jn,Je,Ja,Jc,Jb],[QI,Jd,Ja,Jg,Jc,Jb],[Qi,Jo,Jd,Ja,Jc,Jb],[Qi,Jd,Ja,Jg,Jc,Jb],[Xn,Jd,Je,Ja,Jc,Jb],[0x33303330ffff3330,Jd,Je,Ja,Jc,Jb],[Kl,JG,Jd,Je,Ja,Jc,Jb],[Kl,Jd,Je,Ja,Jc,Jb,JM],[Kl,Jd,Ja,Kx,Jc,Jb],[QK,Jd,Je,Ja,Jc,Jb,Jh],[QK,Jd,Ja,Jg,Jc,Jb],[Jo,J7,Jn,Jd,Ja,Jc,Jb],[Jo,Ju,JO,Ja,Jc,Jb],[Jo,Jp,Jn,Je,Ja,Jc,Jb],[Jo,Jp,Jd,Jw,Ja,Jb],[Jo,JE,Jn,Jd,Je,Ja,Jb],[Jo,JE,Jd,Je,Ja,Jb],[Jo,KH,Jd,Ja,Jc,Jb],[Jo,JO,Jn,Ja,Jc,Jb],[Jo,JO,Jt,Jd,Ja,Jc],[Jo,Jn,Jx,Je,Ja,Jc,Jb],[Jo,Jn,Jd,Jw,Ja,Jc,Jb],[Jo,Jn,Jd,Je,Ja,KU,Jb],[Jo,Jn,Je,Ja,Jc,Jb,JU],[Jo,J9,Jd,Je,Ja,Jc,Jb],[Jo,J0,Jd,Ja,Jc,Jb],[Jo,Jt,Jd,Jw,Ja,Jc],[Jo,VH,Jd,Je,Ja,Jc,Jb],[Jo,JG,Jd,Je,Ja,Jc,Jb],[Jo,Jd,Jw,Jy,Ja,Jb],[Jo,Jd,Jw,Ja,Jc,Jb,Jh],[Jo,Jd,Je,QE,Ja,Jc,Jb],[Jo,Jd,Je,JS,Ja,Jc,Jb],[Jo,Jd,Je,QF,Ja,Jc,Jb],[Jo,Jd,Je,Ja,Kd,Jb],[Jo,Jd,Je,Ja,Jc,Jb,V1],[Jo,Jd,Je,Ja,Jc,Jb,YI],[Jo,Jd,Je,Ja,Jc,Jb,JL],[Jo,Jd,Je,Ja,Jc,Jb,J1],[Jo,Jd,Je,Ja,Jc,Jb,JM],[Jo,Jd,Je,Ja,Jc,Jb,Kj],[Jo,Jd,Je,Ja,Jc,JL],[Jo,Jd,Je,Ja,Jc,J1],[Jo,Jd,Ja,Ku,Jc,Jb],[Jo,Jd,Ja,JR,Jc,Jb],[Jo,Jd,Ja,JP,Jc,Jb],[Jo,Jd,Ja,Jc,Jb,JK],[Jo,Jd,Ja,Jc,Jb,Km],[Jo,Jd,Ja,Jc,Jb,J2],[Xo,Jd,Je,Ja,Jc,Jb,JL],[Xo,Jd,Je,Ja,Jc,JL],[Xp,Jd,Je,Ja,Jc,Jb,J1],[0x3333333322202220,Jd,Je,Ja,Jc,Jb,JM],[Vz,Jd,Ja,Jc,Jb,Jh],[0x3333333333300000,Jd,Je,Ja,Jc,Jb,Kj],[KV,QN,Jd,Je,Ja,Jc,Jb],[KV,JG,Jd,Je,Ja,Jc,Jb],[KV,Jd,Je,Ja,KT,Jc,Jb],[0x3333333333323332,Jd,Ja,Jc,Jb,Jh],[Xr,Jd,Ja,Jc,Jb],[VA,Jd,Je,Ja,Jc,Jb],[QA,Jn,Jd,Je,Ja,Jc,Jb],[VB,Jd,Je,Ja,Jc,Jb],[0x333c333c333c333c,Jd,Ja,Jc,Jb],[KW,Js,Je,Ja,Jc,Jb],[KW,Jm,Ja,Jc,Jb],[KW,JG,Je,Ja,Jc,Jb],[0x444c444c44444444,Js,Je,Ja,Jc,Jb],[J7,JE,Jd,Ja,Jb],[J7,KL,Jd,Je,Ja,Jc,Jb],[J7,KL,Jd,Ja,Jc,Jb],[J7,Jn,Jd,QR,Ja,Jc,Jb],[J7,Jt,Jd,Ja,Jc,Jb],[J7,Jd,Je,Ja,Jc,Jb,JM],[J7,Jd,Ki,Ja,Jc,Jb],[J7,Jd,Ja,Jc,Jb,JM],[J7,Jd,Ja,Jc,Jb,Jh],[J7,Jd,Ja,KU,Jb],[0x444f444f44444444,Jd,Je,Ja,Jc,Jb],[Xv,Jd,KM,Je,Ja],[Xv,Jd,Je,Ja,Jb],[Ju,JO,Ja,Jg,Jc,Jb],[Ju,KI,Je,Ja,Jc,Jb],[Ju,Js,Je,Ja,Jc,Jb],[Ju,Jm,Je,Ja,Jc,Jb],[Ju,Jm,Ja,Jg,Jc,Jb],[Ju,Kt,Je,Ja,Jc,Jb],[Ju,Jd,Je,Ja,Jz,Jc,Jb],[Ju,Jd,Je,Ja,Jr,Jc,Jb],[Ju,Jd,Je,Jg,Jc,Jb,Jh],[Ju,Jd,Ja,Jq,Jg,Jb],[Ju,Jd,Ja,Jr,Jg,Jc,Jb],[Ju,Jd,Jg,Jc,Jb,Jh],[Ju,Je,Ja,JC,Jc,Jb],[Ju,Je,Ja,JR,Jc,Jb],[Ju,Je,Ja,Jc,Jb,Km],[0x5550555055555550,Je,Ja,J6,Jc,Jb],[0x5550555077707770,Kt,Jd,Je,Ja,Jc,Jb],[Qq,JI,Jd,Je,Ja,Jb],[Qq,Jd,Jg,Jc,Jb],[Kr,Jd,Jg,Jc,Jb],[Xx,Jd,Je,Ja,Jz,Jc,Jb],[Qj,Jd,Ja,Jq,Jg,Jb],[QL,Je,Ja,JP,Jc,Jb],[KC,Jm,Ja,Jc,Jb],[KC,VL,Ja,Jg,Jc],[KC,Je,Ja,Jc,Jb,Jh],[KC,Ja,Jg,Jc,Jb,Vp],[KC,Ja,Jg,Jc,Jb,Jh],[KC,Ja,Jg,Jc,Vp],[Jp,KI,Je,Ja,Jc,Jb],[Jp,Jn,Jw,Je,Ja,Jb],[Jp,Jn,Je,Ja,Jc,Jb,JD],[Jp,Js,Je,Ja,Jc,Jb],[Jp,Jm,Je,Ja,Jc,Jb],[Jp,Jm,Ja,Jg,Jc,Jb],[Jp,JG,Je,Ja,Jc,Jb],[Jp,JG,Je,Ja,Jc,Jb,Jh],[Jp,Jd,Jw,Je,Ja,Jb,Jh],[Jp,Jd,Jw,Ja,Jg,Jb],[Jp,Jd,Je,Ja,J6,Jb],[Jp,Jd,Je,Ja,Jz,Jc,Jb],[Jp,Jd,Je,Ja,JP,Jb],[Jp,Jd,Je,Ja,Jr,Jc,Jb],[Jp,Jd,Je,Ja,Jb,J2],[Jp,Jd,Ja,Jq,Jg,Jb],[Jp,Jd,Ja,Jr,Jg,Jc,Jb],[Jp,Je,Ja,Jc,Jb,JM],[JY,JG,Jd,Je,Ja,Jc,Jb],[JY,JG,Jd,Je,Ja,Jb],[JY,Jd,Je,Ja,Jc,Jb,Jh],[JY,Jd,Je,Ja,Jb],[JY,Jd,Je,Ja,Jb,Jh],[Xz,Jd,Je,Ja,Jb],[JI,Jn,Jd,Je,Ja,Jb],[JI,Vd,Jt,Jd,Je,Ja,Jb],[JI,Vd,Jd,Je,Ja,Jb],[JI,Jt,Jd,Je,Ja,Qa,Jb],[JI,Jt,Jd,Je,Ja,Jc,Jh],[JI,Jt,Jd,Je,Ja,Jh],[JI,Jd,Je,Ja,Qa,Jb],[JI,Jd,Je,Ja,J3,Jc,Jb],[JI,Jd,Je,Ja,J3,Jb],[JI,Jd,Je,Ja,Jc,Jb,Jh],[JI,Jd,Je,Ja,Jb,Jh],[JI,Jd,Ja,Jg,Jc,Jb],[JI,Jd,Ja,Jg,Jb],[JI,Je,Ja,Jb,JU],[0x5555555555545554,Je,Ja,Jc,Jb,Jh],[Qk,Je,Ja,Jc,Jb],[Kb,Jm,Jd,Ja,Jg,Jc,Jb],[Kb,Jm,Je,Ja,Jc,Jb],[Kb,Jm,Ja,Jg,Jc,Jb],[Kb,Jd,Ja,Jg,Jc,Jb],[0x555a555a555a555a,Je,Ja,Jc,Jb],[KR,Jd,Ja,Jg,Jc,Jb],[KR,Jd,Ja,Jc,Jb],[J5,Jd,Je,Ja,Jb],[KK,Js,Jd,Je,Ja,Jc,Jb],[KK,Js,Je,Ja,Jc,Jb],[JE,KL,Jd,Je,Ja,Jb],[JE,JO,Jn,Je,Ja,Jb],[JE,Jt,Jd,Je,Ja,Jb],[JE,Jd,Je,Ki,Ja,Jb],[JE,Jd,Je,Ja,Jg,Jb],[JE,Jd,Je,Ja,Jb,JM],[JE,Jd,Je,Ja,Jb,JD],[JE,Jd,Je,Ja,Jb,Jh],[JE,Jd,Ki,Ja,Jb],[JE,Jd,Ja,Jg,Jb],[JE,Je,Ja,Jb,JU],[0x555f0000ffff0000,Jd,Je,Ja,Jb],[KZ,Jd,Je,Ja,Jc,Jb],[KL,Jd,Je,Ja,KU,Jb],[XF,Jd,Je,Ja,Jc,Jb],[QC,Jd,Je,Ja,Jc,Jb],[0x7770777055505550,KI,Jd,Je,Ja,Jc,Jb],[XG,Jd,Je,Jc,Jb,Jh],[0x7773777355505550,Jd,Je,Ja,Jc,Jb],[KH,Jn,Je,Ja,Jc,Jb],[KH,Jd,Je,Ja,Jc,Jb,Jh],[KH,Jd,Ja,Jg,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 827) (nx := stop_x_5) (decHints stop_P 2009 [0x682df0e23df5a3df,0x30273f07d1dfeb42,0xe92dfaa2df892df0,0x1df0106b60312042,0x0892df109bfcd29d,0x3df030a2f2103c8f,0x92df11f8d1df0271,0x7d1df0293fe23dfa,0x020401204c92df02,0x92df0201204d92df,0xa2df042042b33dfe,0xb4a2df1eb24eb022,0x4046a2df0401015f,0x8a2df017a2df0401,0x302b33dfaa2df021,0x3df0303010303010,0x4ba2df32010302c3,0x02094cdfd1df1c21,0xfcd1df01202ca2df,0x10e1df0317c1da2d,0xe1df03eddd1df030,0x0102030140424011,0x0301404ca2df040a,0x0430103040140424,0x3e1df41c01040434,0x024394021313976f,0xdf1c014040430313,0x05f5e1df4e1dfe30,0xdf42043940121394,0x1372df4ab15f28e1,0xb86f29e1df0922df,0xe1dfe30df4203abb,0x30df46b6406b25f7,0x031016b35f6e1dfe,0xbf23b23bf1ac96f1,0xabf41df24e8f0343,0x02ae1df41d81df43,0x121fb490fb1fb49a,0x42743df040302942,0x020204240373243b,0x1df23020202f91df,0x1df230304040200a,0x0a230202de1df06d,0xf120131ac1df2103,0x1fb1fb0fb104fe1d,0x206203021e30dffb,0xf1911b01b1023091,0xf21531461212b53d,0x0f1df21204010f1d,0x1df1b1231a512121,0xb11b11b12101b11f,0x03151012022f1df1,0x5012021595753103,0x30ecf6b251204051,0xdf1913941ab16159,0xb10a32df972df3f1,0xf1bb4f1df58f1df5,0xdf9f1df121bb332d,0xf35f1dfa3f21f4f1,0xc16314c5304cb62d,0x10c62df4c662df14,0x2dfbb1314c31f45f,0x36b317f1df531577,0x212317f1df3936b4,0x3df13bf1df1c72df,0x3151b133df351070,0xb301b233df64f1df,0x0333dfdc5b163151,0xb2f121fa2dfe72df,0x33b2df6b06b9f1df,0x1255f31936f1df12,0x303051ccf62d03df,0x2141fb6315230306,0x0c5df1df1ef1df91,0x1c2d33df0251b11b,0x2051df12143df021,0x91912643df0943df,0x6313121213419191,0x17c10a43df7c1212,0xd8f1df1b43dfed13,0x91fb0fb663df131e,0x9292931d93df9153,0xf1df1935f8fbf1df,0x35e93df9851df39f,0xfccf5f1dfaf1df1b,0x1df392ef1df1b909,0x63df19312963df06,0xb63df193f1df312a,0x7c1a19adf1df311b,0x31ed1317c10a43df,0x3f327c3030310209,0x6f32002df1b4240b,0x3d81df202042401d,0x1017040321512131,0x230433df24e6f240,0x5f302df401b40615,0x4ca2df2060294206,0xdf3060309d2df202,0x24b92df042064f13,0x31075f10246ca2df,0x02df306b316b4232,0x156becf32030dcf4,0x610606402df602df,0x46b316b12033df30,0xf306b360605b2310,0x0504040ecf31602d,0x0921212021010202,0xb02df404612df05b,0x02091ab142131ab9,0x120da2df30082df4,0xd2df305b0ab93030,0xab17d412df03020d,0xf2df08d2dfab0430,0x8d712df102df2df7,0x3131ab9fcfab4bf0,0x6b4ab1ab141613df,0x1c20abc1f42a43df,0x02df253df2553df0,0x424f02df1281df0b,0xfab16bf02df1d2f3,0x2383dfd73df0823d,0xdf0112df85f1ab10,0x23df2b83df0ab012,0x0fcf381df1683df9,0x2c23df012df212df,0x4c3f07f4bff23df0,0x761df212df0112df,0x94105b0140402401,0x2df131951df41040,0x9b143f1df3f1df61,0x8c03131ab4010410,0x2020b12df2010201,0xe12df01020202020,0x0df022dff12dfebf,0xa43df3420861df84,0x403dfbb10ab79f42,0xbb102483dfe73df0,0x2df1322df5ee0df0,0x1011b10105b0bb22,0xf202161df422df1b,0x2030f722df207d2d,0x0420205217d2df20,0x3b02020203b01202,0x2e72df11b03b0520,0xc32df1b0315bb530,0x534f1df103b32df0,0x30425a2df01c82df,0xbb230bb1b3060302,0x0bb01b10bb1bba31,0x32dff22df028f2df,0xdfcb232dfbb014df,0x0306822df034a671,0xbb1306fbf623df03,0xf0bb01303dfbb020,0x0bb432df1832df89,0xfa22df1b2df0b2df,0xfa2df4235d3fb22d,0x2df2b43df5b2df40,0x01332df0bb57f0e2,0x032df1203df103df,0xf1df101067f132df,0x1df02a53df01c235,0x313ea2df1432df48,0xe1df3131832df77f,0xdf0403dfbb021204,0x2df599f0bb102f73,0x493df0bb632df193,0x32df581df0503df2,0xa03b32df0632df12,0x822df60822df3010,0xdf3142df630442df,0xf7f0df1031a06042,0x242df8d1df30542d,0x42df8f0df342df31,0xf30002df311a1df6,0x1c43df0121218d1d,0x0cf23128c0313120,0x30120101010942df,0x2dfb42dfb9f0cf02,0xf20e3f30a138c2b1,0x42df742df1012a1d,0x1204232c42dfb9f8,0x8c10942dfb42df10,0x0310a03a1df20303,0x04a1df2e3f38c102,0x20c42df120520202,0x2042012021212120,0x5a1df2101e81df30,0x1cb352df01bb1b20,0xf652dfcb1bb23104,0xdfcb04031cbbb1d1,0x2df010f9f2df2052,0xfcb171f752dfcb05,0x1dfcb452dfbb2d1d,0x1cb02693df102177,0x91010552dfbb0c9f,0x17bc52df10121091,0xf1d52df6b02793df,0x1961df6be52df097,0xf062dfa5f1d9f012,0x030209d1df306f1d,0xdf19b30323040424,0x3d1df9b67a1df562,0x9f3034c1762df303,0x10303130862df60e,0xc04c010301940df3,0x3604c31060862df4,0x0f9f1862df4c014c,0x04c3d62df14c14c1,0x3104c31031f3f303,0x07e1df304c14c0af,0x030304c310901df3,0x2df04c362cf962df,0x62df011afa62dfc5,0x940df010a61df4ce,0xf072df04219b2020,0xb3871df172dfc01d,0xab6b030303031b19,0x032123aa1df6b301,0x040321ab402af303,0x1ab1ab10ab1ab435,0x2df53107f1df1030,0xb01bb0215103bb67,277294587]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[VE,Jd,Je,Ja,Jc,Jb],[0x7777777777707770,Jd,Je,Ja,Jc,Jb],[0x8880888088888888,Js,Je,Ja,Jc,Jb],[0x88808880aaaaaaaa,Jd,Je,Ja,Jc,Jb],[XH,Jd,Je,Ja,Jc,Jb],[JO,Jn,Je,Ja,KU,Jb],[JO,Jn,Ki,Ja,Jc,Jb],[JO,Jn,Ja,Jg,Jc,Jb],[JO,Js,Je,Ja,Jc,Jb],[JO,JG,Je,Ja,Jc,Jb],[JO,Jd,Ja,Jz,Jc,Jb],[JO,Jd,Ja,Jr,Jc,Jb],[KI,Jn,Je,Ja,Jc,Jb],[KI,Jx,Je,Ja,Jc,Jb],[KI,Jd,Je,Ja,Yp,Jc,Jb],[0x88888888fff8fff8,Jd,Je,Ja,Jc,Jb],[Va,Jn,Je,Ja,Jc,Jb],[0x888c888c000c000c,Jt,Jd,Ja,Jc,Jb],[Vb,Jd,Ja,Jc,Jb,Jh],[XI,Jd,Je,Ja,Jc,Jb],[K0,Js,Je,Ja,Jc,Jb],[K7,Jd,Je,Ja,Jc,Jb],[K7,Je,Jy,Ja,Jc,Jb],[K7,Je,Ja,Jc,Jb],[Jn,Js,Je,Ja,Jc,Jb],[Jn,Jm,Je,Ja,Jc,Jb],[Jn,Jm,Ki,Ja,Jc,Jb],[Jn,Jm,Ja,Jg,Jc,Jb],[Jn,Kt,Je,Ja,Jc,Jb],[Jn,Jd,QR,Je,Ja,Jc,Jb],[Jn,Jd,K1,Je,Ja,Jc,Jb],[Jn,Jd,JV,Ja,Jg,Jc,Jb],[Jn,Jd,Je,Kh,Ja,Jb],[Jn,Jd,Je,JA,Ja,Jb],[Jn,Jd,Je,Ja,Yk,Jc,Jb],[Jn,Jd,Je,Ja,JJ,Jc,Jb],[Jn,Jd,Je,Ja,Jz,Jc,Jb],[Jn,Jd,Je,Ja,Jq,Jb],[Jn,Jd,Je,Ja,Jr,Jc,Jb],[Jn,Jd,Je,Ja,Kx,Jc,Jb],[Jn,Jd,Je,JC,Jc,Jb],[Jn,Jd,Je,JR,Jc,Jb],[Jn,Jd,Je,J3,Jc,Jb],[Jn,Jd,Ja,Jq,Jg,Jb],[Jn,Jd,Ja,Jr,Jg,Jc,Jb],[Jn,Qt,Ja,Jc,Jb],[Jn,Je,Ja,JC,Jc,Jb],[Jn,Je,Ja,JR,Jc,Jb],[Jn,Je,Ja,Kd,Jb],[Jn,Je,Ja,Kp,Jc,Jb],[Jn,Je,Ja,Jc,Jb,KA],[Jn,Je,Ja,Jc,Jb,J1],[Jn,Je,Ja,Jc,Jb,Km],[Jn,Je,Ja,Jc,KA],[Vc,Jd,Je,Ja,Jc,Jb],[XM,Jd,Je,Ja,Jc,Jb],[XM,Je,Ja,Jc,Jb],[J8,Jd,Je,Ja,J6,Jc,Jb],[J8,Jd,Je,Ja,Jc,Jb],[J8,Je,Ja,J6,Jc,Jb],[J8,Je,Ja,Jc,Jb],[Js,Jx,Je,Ja,Jc,Jb],[Js,Jd,Je,JA,Ja,Jc,Jb],[Js,Jd,Je,JA,Ja,Jb],[Js,Jd,Je,Ja,JC,Jc,Jb],[Js,Jd,Je,Ja,Qw,Jb],[Js,Jd,Ja,Jg,Jc,Jb],[Js,KN,Je,Ja,Jc,Jb],[Js,Qs,Je,Ja,Jc,Jb],[Js,Jw,Je,Ja,Jc,Jb],[Js,Je,Jy,Ja,Jc,Jb],[Js,Je,JA,Ja,Jc,Jb],[Js,Je,JA,Ja,Jb],[Js,Je,Ja,JC,Jc,Jb],[Js,Je,Ja,J4,Jc,Jb],[Js,Je,Ja,Jc,Jb,JU],[Js,Je,Ja,Jc,Jb,Jh],[Js,Je,Ja,Qw,Jb],[Js,Ja,Jg,Jc,Jb],[XO,Jd,Je,Ja,Jc,Jb],[0xaaa0aaaaaaaaaaaa,Je,Ja,Jc,Jb],[J9,Jd,Jw,Je,Ja,Jb],[J9,Jd,Je,Ja,Jc,Jb,JD],[Ve,Jd,Je,Ja,Jz,Jc,Jb],[Ve,Jd,Je,Ja,Jc,Jb],[J0,Jd,Ja,JJ,Jc,Jb],[J0,Jd,Ja,Jg,Jc,Jb],[Ka,Jm,Jd,Ja,Jg,Jc,Jb],[Ka,Jm,Je,Ja,Jc,Jb],[Ka,Jm,Ja,Jg,Jc,Jb],[Ka,Jd,Ja,Jq,Jg,Jb],[Ka,Jd,Ja,Jg,Jc,Jb],[Kc,Jd,Je,Ja,JP,Jc,Jb],[Kc,Jd,Je,Ja,Jc,Jb],[Kc,Je,Ja,JP,Jc,Jb],[Kc,Je,Ja,Jc,Jb],[Vf,Jd,Je,Ja,Kx,Jc,Jb],[Vf,Jd,Je,Ja,Jc,Jb],[Jm,Jx,Je,Ja,Jc,Jb],[Jm,Jx,Ja,Jg,Jc,Jb],[Jm,Jd,JV,Ja,Jc,Jb],[Jm,Jd,Je,Ja,JR,Jc,Jb],[Jm,Jd,Ja,JR,Jg,Jc,Jb],[Jm,Jd,Ja,Jr,Jc,Jb],[Jm,Jd,Ja,Jg,Jc,Jb,JT],[Jm,Jd,Ja,Jg,Jc,Jb,Jh],[Jm,JV,Ja,Jc,Jb],[Jm,Je,Jy,Ja,Jc,Jb],[Jm,Je,Ja,JR,Jc,Jb],[Jm,Je,Ja,J4,Jc,Jb],[Jm,Je,Ja,Jc,Jb,JT],[Jm,Je,Ja,Jc,Jb,JU],[Jm,Je,Ja,Jc,Jb,Jh],[Jm,Jy,Ja,Jg,Jc,Jb],[Jm,Ja,JR,Jg,Jc,Jb],[Jm,Ja,J4,Jg,Jc,Jb],[Jm,Ja,Jr,Jc,Jb],[Jm,Ja,Jg,Jc,Jb,JT],[Jm,Ja,Jg,Jc,Jb,JU],[Jm,Ja,Jg,Jc,Jb,Jh],[KD,Jd,Je,Ja,Jc,Jb],[KD,Jd,Ja,Jg,Jc,Jb],[Jx,JG,Je,Ja,Jc,Jb],[Jx,Jd,Je,Ja,Jz,Jc,Jb],[Jx,Jd,Je,Ja,Jr,Jc,Jb],[Jx,Jd,Ja,Jq,Jg,Jb],[Jx,Jd,Ja,Jr,Jg,Jc,Jb],[Jx,Je,Ja,Jc,Jb,JL],[Jx,Je,Ja,Jc,Jb,JM],[Jx,Je,Ja,Jc,JL],[XU,Jd,Je,Ja,Jc,Q0,Jb],[XU,Jd,Je,Ja,Jc,Jb],[Jt,Jd,Jw,Je,Ja,Jc,Jh],[Jt,Jd,KO,Ja,Jc,Jb],[Jt,Jd,QS,Je,Ja,Jc,Jh],[Jt,Jd,Je,Ja,JC,Jc,Jb],[Jt,Jd,Je,Ja,J6,Jc,Jb],[Jt,Jd,Je,Ja,Jz,Jc],[Jt,Jd,Je,Ja,Qa,Jc,Jb],[Jt,Jd,Je,Ja,JR,Jc,Jb],[Jt,Jd,Je,Ja,Yr,Jc,Jb],[Jt,Jd,Je,Ja,J3,Jc,Jh],[Jt,Jd,Je,Ja,JP,Jc,Jb],[Jt,Jd,Je,Ja,KT,Jc,Jh],[Jt,Jd,Je,Ja,Jc,JK],[Jt,Jd,Je,Ja,Jc,Km],[Jt,Jd,Je,Ja,Jc,JM],[Jt,Jd,Je,Ja,Jc,Vq],[Jt,Jd,Je,Ja,Jc,J2],[Jt,Jd,Je,Ja,Jc,Kj],[Jt,Jd,Je,Ja,QY,Jh],[Jt,Jd,Ja,Jg,Jc,Jh],[KS,Jd,Ja,Jg,Jc,Jb],[Ql,Jd,Je,Ja,Jc,Jb],[0xaaaaaaaa000aaaaa,Je,Ja,Jc,Jb],[0xaaaaaaaa88808880,Jd,Je,Ja,Jc,Jb],[VI,Jd,Je,Ja,Jc,Jb],[Kt,Jd,JV,Ja,Jc,Jb],[Kt,Jd,Je,Ja,Yt,Jc,Jb],[Kt,Je,Ja,Jc,Jb,JU],[0xaaaaaaaaaaa00000,Jd,Je,Ja,Jc,Jb],[JG,Jd,Je,Ja,J3,Jc,Jb],[JG,Jd,Je,Ja,Jg,Jc,Jb],[JG,Jd,Je,Ja,Ko,Jc,Jb],[JG,Jd,Je,Ja,KT,Jc,Jb],[JG,Jd,Je,Ja,0xffffaaaaffffaaa0,Jb],[JG,Jd,Ja,Jg,Jc,Jb],[JG,Jd,Ja,Jg,Jc,Jb,Jh],[JG,Je,Ja,J4,Jc,Jb],[JG,Je,Ja,Jc,Jb,JU],[JG,Je,Ja,Jc,Jb,YO],[VJ,Je,Ja,Jc,Jb,Jh],[Jd,0xaaaaaaaafff0fff0,Je,Ja,Jc,Jb],[Jd,QP,Je,Ja,Jc,Jh],[Jd,VK,Je,Ja,Jc,Jb],[Jd,Vh,Je,Ja,Jc,Jb],[Jd,Vh,Je,Ja,Jc,Jb,Jh],[Jd,VL,Ja,Jg,Jc],[Jd,Kg,Je,Ja,Jc,Jb],[Jd,Kg,Ja,Jg,Jc,Jb],[Jd,Kg,Ja,Jc,Jb],[Jd,QQ,Je,Ja,Jc,Jb],[Jd,KM,Je,Ja,Jc,Jh],[Jd,KM,Je,Ja,0xffffaaafffff0000],[Jd,KM,Ja,Jg,Jc],[Jd,VM,Je,Ja,Jc,Jb],[Jd,Kz,Je,Ja,Jc,Jb],[Jd,Kz,Je,Ja,Jc,Jb,Jh],[Jd,K1,Je,Ja,Jc,Jb],[Jd,Qm,Je,Ja,Yu,Jc],[Jd,Qm,Je,Ja,Jc,Jh],[Jd,Qm,Ja,Jg,Jc],[Jd,0xbbbbbbbbbbb0bbb0,Je,Ja,Jc,Jb],[Jd,0xccc0ccc0eeeaeeea,Je,Ja,Jc,Jb],[Jd,0xccc8ccc8fffafffa,Je,Ja,Jc,Jb],[Jd,Jw,Je,Ja,Jc,Jb,JM],[Jd,Jw,Jy,Ja,Jg,Jb],[Jd,Jw,Ja,Jz,Jc,Jb],[Jd,Jw,Ja,Jr,Jc,Jb],[Jd,X2,Je,Ja,Jc,Jb],[Jd,0xcccc0000fffcfff0,Je,Ja,Jc,Jb],[Jd,Vi,Je,Ja,Jc,Jb,Jh],[Jd,JV,Je,JS,Ja,Jc,Jb],[Jd,JV,Je,Ja,Jc,Jb,V1],[Jd,JV,Je,Ja,Jc,Jb,JM],[Jd,JV,Kh,Ja,Jb],[Jd,JV,Ja,Jq,Jb],[Jd,KO,Qu,Ja,Jc,Jb],[Jd,KO,Ja,Jc,Jb,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 827) (nx := stop_x_5) (decHints stop_P 1930 [0xb972df104015a3df,0x72df9b424301431b,0x621310462010243a,0x04306230316305cb,0xb1014292df05b6b6,0x43572df042b72df6,0x343672df023df423,0xdf772dfd93df4234,0xdf23afc72df40a63,0xf2872df1c021cd63,0x3466b40b02dfb72d,0x1266b2662df13561,0x305130351ac25130,0x1060130215305130,0xf242104042040402,0x9b039b304624f01d,0x029b182df6382df3,0x06219b1482df6201,0x82df6102301bc1df,0x62329bba1df29b05,0x3063762df09b0dcf,0x3063862df0cb05b2,0x3962dffd2df05b30,0xb0d52df6b0430306,0x2df2af2dfa62df0c,0xf6b06e1f392df098,0x3463950df316882d,0x33df15206b366b31,0xf233dfecf6b63020,0xf015c53df063b62d,0x953df10120130f1d,0x3df01eb012030313,0x01013152a7f012c3,0x843df152943df012,0x62df5bfab42605b2,0xf017b01206b4af4c,0x6b16bb5f1412053d,0x3dfd62dfcc10101c,0x14152030b72df235,0xa82df306912df36b,0x2df320130605b350,0x3df0c52df107b0b5,0x1b7f06b782df0208,0xf1193df06bb82df0,0x783dfe62dfcce52d,0xbb82df882dfacf02,0x0492df40a12df405,0x40945b01d82df043,0x3010919103e82df0,0x1303018f1df305b0,0xb01435b35b292df3,0x2df3431303ab0605,0xb212143210366b92,0x0310215125b21515,0xb09310601a22df9b,0x262df9b03b22df09,0x69b0692df9b439b4,0x792df93362df9b04,0x0592df9b931ca1df,0x30310103023029b3,0xb12c22df9b892df0,0xf2a2df282df2140e,0xf4682df802df791d,0xf04303da1df2c02d,0x020202020202992d,0x203020f72df20202,0x420424620640df60,0x4202182df03a2df3,0xcf9b49b304cc1df0,0xf2462df9b282df09,0x9be92df2039bea1d,0xdf9b1a2df282df24,0xf2c02df4682df802,0x04329b4e92dffa1d,0x49b0a2dff92df434,0x9b6a2df0a52df432,0x302d92df02030320,0x29b040208a2df424,0xf204029b29b4b1df,0x640df2562df0382d,0xd22df031019b3202,0xfd7f020902121303,0x20129f1df101ea2d,0x5bf042016aff62df,0xb066bc11df4162df,0x66be22df3431303a,0x91df0df52df0d128,0xdf4cfe11df291df4,0x1ed1df2b2df6b3b2,0x6b03d12062df106b,0x2df1b4b2df6b7af5,0xb10acf22dfcb106d,0x0cb131cb3cb03155,0xd12dfef2df48b2df,0xdf2bb052dfe12df0,0xdf052dfcb0d0fbf2,0xaccb6b2df116fcb2,0xdf01f93df417b2df,0x1782df2183df1f12,0x1ab2dfac108af1ac,0x9af1cb02893df108,0xf1b03159bb2dfac0,0x146315230101032d,0xb1490303132df0cb,0xf1b949cb5b152df1,0x2c2dfcb1c2df0c2d,0x52dfcb53c2df5b93,0xdfcbaf1df5bcb032,0x2df64152cb430fb2,0x0ac2df61463150ac,0xdf02cb1303502301,0xff2dff1fb03df352,0xc0102f020ace12df,0xf2145b3106dc2dfa,0xdf1012145b195d2d,0x3df200d2df104982,0x2dfbb2df20201cd6,0xe2df882df1d2df55,0xdc2df20fcf591df8,0xdf5d2df2232df06f,0x321df722df36f2d2,0x2dfe2f204201d2df,0xaaf204bf952df4ac,0xd2df2d2df04fc2df,0x2df2151ed2df5b75,0xcb13bd2df021510f,0x910230fb1fb5b0fb,0xf143595b245b405b,0x04ab02321cb4ad2d,0xf30320cbcd2df091,0x36b1df2652df412d,0xb02030603143025b,0x2df031425b943025,0xfb06b2df1391df5e,0x0cb12cf2df0dc1df,0x1df00e2dffb1e2df,0x404f5b05b982dfb7,0xe2df3e2df40451df,0x6e2dfa51df424cb4,0xb7e2df040450ab10,0xdf8e2dfe51df420c,0xfcff81df6e2df882,0xdf06f7b2dfee2df2,0xdf0f2df9e2df2452,0xe2df24d1df06f0e2,0x722df712df392dfa,0x1df24f752dfcb2df,0xe2df9e2df240406b,0x210f04f2dfee2dff,0x02ee2df02012024f,0x9c2df34f204bf402,0xdf2021e2df852df4,0x45f2df20f2df4ae2,0x521df023201bbcb0,0x2df0bb10bb303df1,0xf0cb088f993df29b,0xbb403df1bb01621d,0x60a03d71df0503df,0xc01acbaf03041240,0x12df2a3df0301021,0xdf0ac10101021acf,0x3a3df603dfac1921,0xf0bb2df2101022df,0x05603dfdc2df781d,0xf303031061010503,0xdf0423121012302d,0x23b2303104013a42,0x3df78f78f20c72df,0x12df4204913104d0,0x023013bf1df0610c,0x31622df1b20420a1,0x5212154a231ccf01,0x20120603e1df3121,0x05e1df3512121520,0x20202020202020a1,0x2df02127c2df0120,0x61310460105f7fec,0x06010fd1df3113df,0x3950df1315046031,0xf6131425131213df,0xf23121051303313d,0x42df0203101a513d,0x034152142a13df44,0x3063010a10813df6,0x02a13df6b4030310,0x2df042df052ac2df,0x608ffc2df123df54,0x8f4642df02913df0,0x42df0a12df812df1,0x0bad13df0123df41,0xdf316b13df040313,0x3e13df0c13df4e42,0x0a2020a42523df94,0xb10401ac82df1202,0x342df0421a03bb1b,0xf202303a3623df01,0x0605bab205217d2d,0x2dfab0ab1ab10232,0x93df205b541df08d,0x0abc23df01d41dfa,0x61dfab923df823df,0x3df6641df8d2df0b,0x212120610122dfb2,0x02020202020d23df,0x1df1205212020202,0x1ab106bab841df94,0x1a41dfb41df040ab,0x4c41df01902df042,0xf396bf23dfa02df0,0x0ecf6b6a32df703d,0x3dfbb1df6b101012,0xd2df202042020313,0xf919101040208219,0x7b0fb0211b31b32d,0xf4533df045f53df4,0x03df332df5bf1f1d,0xb63df2e93df428fd,0x2dfcc2f1df1c0424,0x533df121b2021c43,0xc4011b104011b4cc,0x53df5150101b0c00,0x19733df12243df05,0x1212b53df1202df2,0x43202020212b73df,32]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[Jd,KP,Je,JS,Ja,Jc,Jb],[Jd,X3,Jk,Jj,Jc,Jb],[Jd,0xcccccccc88808880,Je,Ja,Jc,Jb,JM],[Jd,Qt,Ja,Jc,Jb,Jh],[Jd,X4,Je,Ja,Jc,Jb],[Jd,QS,Ja,Jc,Jb,V4],[Jd,X5,Ja,Jc,Jb,Jh],[Jd,Je,K8,JS,Ja,Jc,Jb],[Jd,Je,X6,Ja,Jc,Jb],[Jd,Je,Vj,Ja,Jc,Jb],[Jd,Je,0xcccfcccfccc0ccc0,Ja,Jc,Jb],[Jd,Je,Kh,Ja,Yy,Jb],[Jd,Je,Kh,Ja,Jc,Jb,Jh],[Jd,Je,Kh,Ja,Jb,Vr],[Jd,Je,Kh,Ja,Jb,Jh],[Jd,Je,0xeeeaeeeaccc0ccc0,Ja,Jc,Jb],[Jd,Je,Yb,Ja,Jc,Jb],[Jd,Je,Yc,Ja,Jc,Jb],[Jd,Je,Ki,Ja,Jc,Jb,JM],[Jd,Je,Ki,Ja,KU,Jb],[Jd,Je,Ye,Ja,Jc,Jb],[Jd,Je,Vl,Ja,Jc,Jh],[Jd,Je,0xeeeeeeeeeee0eee0,Ja,Jc,Jb],[Jd,Je,Jy,Ja,J6,Jb],[Jd,Je,Jy,Ja,Jz,Jc,Jb],[Jd,Je,Jy,Ja,JP,Jb],[Jd,Je,Jy,Ja,Jr,Jc,Jb],[Jd,Je,Jy,Ja,Jb,J2],[Jd,Je,Jy,JP,Jb],[Jd,Je,Jy,Jg,Jc,Jb,Jh],[Jd,Je,JZ,Ja,JC,Jc,Jb],[Jd,Je,JZ,Ja,JC,Jb],[Jd,Je,JZ,Ja,Jb],[Jd,Je,QD,Ja,Jc,Jb],[Jd,Je,0xfff00000fffc0000,Ja,Jb],[Jd,Je,JA,Ja,J6,Jb],[Jd,Je,JA,Ja,Jc,Jb,Jh],[Jd,Je,JA,Ja,Jb,Jh],[Jd,Je,QE,Ja,Jc,Jb,JD],[Jd,Je,QE,Jc,Jb,Jh],[Jd,Je,JS,Ja,Jc,Jb,JD],[Jd,Je,JS,Jc,Jb,Jh],[Jd,Je,0xfff0fff088808880,Ja,Jc,Jb,Km],[Jd,Je,QF,Ja,Jc,Jb,JD],[Jd,Je,QF,Jc,Jb,Jh],[Jd,Je,Yi,Ja,Jc,Jb],[Jd,Je,0xfff0fff0ccc00000,Ja,Jc,Jb,J2],[Jd,Je,Yj,Jc,Jb,Jh],[Jd,Je,Ja,K9,Jc,Jb],[Jd,Je,Ja,JC,Ko,Jc,Jb],[Jd,Je,Ja,JC,Kp,Jc,Jb],[Jd,Je,Ja,0xfff30000fff00000,Jz,Jc,Jb],[Jd,Je,Ja,Ku,Jc,Jb,Jh],[Jd,Je,Ja,0xfff33333fff00000,Jc,Jb],[Jd,Je,Ja,JJ,Jc,Jh],[Jd,Je,Ja,Jz,Jc,Jb,JU],[Jd,Je,Ja,Yl,Jc,Jb],[Jd,Je,Ja,Ym,Jb],[Jd,Je,Ja,Qa,Jc,Jb],[Jd,Je,Ja,0xfff7fff7fff0fff0,Jc,Jb],[Jd,Je,Ja,Kv,JR,Jb],[Jd,Je,Ja,Kv,Jb],[Jd,Je,Ja,VV,JR,Jc,Jb],[Jd,Je,Ja,0xfff8fff888888888,Jc,Jb],[Jd,Je,Ja,Yp,Jc,Jb],[Jd,Je,Ja,Yq,J3,Jc,Jb],[Jd,Je,Ja,Kd,Jg,Jb],[Jd,Je,Ja,Kd,Jb,JD],[Jd,Je,Ja,Kd,Jb,Jh],[Jd,Je,Ja,Yr,Jc,Jb],[Jd,Je,Ja,0xfffafff0fff0fff0,Jc,Jb],[Jd,Je,Ja,VW,Jc,Jh],[Jd,Je,Ja,0xfffafffaccc8ccc8,Jc,Jb],[Jd,Je,Ja,J3,QY,Jb],[Jd,Je,Ja,Yt,Jc,Jb],[Jd,Je,Ja,J4,Jr,Jc,Jb],[Jd,Je,Ja,0xfffafffffff0fff0,Jc,Jb],[Jd,Je,Ja,Yu,Jc,Jb],[Jd,Je,Ja,Jq,JP,Jb],[Jd,Je,Ja,Jq,Jc,Jb,Jh],[Jd,Je,Ja,Jq,Jb,Jh],[Jd,Je,Ja,Jq,Jb,Kq],[Jd,Je,Ja,QU,JP,Jc,Jb],[Jd,Je,Ja,0xfffcfff0cccc0000,Jc,Jb],[Jd,Je,Ja,0xfffcfff0fffffff0,Jc,Jb],[Jd,Je,Ja,Jr,Jc,Jh],[Jd,Je,Ja,KE,Jc,Jb],[Jd,Je,Ja,K3,Jc,Jb],[Jd,Je,Ja,JF,Jc,Jb],[Jd,Je,Ja,Qo,Jc,Jb],[Jd,Je,Ja,Jg,Jc,Jb,JL],[Jd,Je,Ja,Jg,Jc,Jb,J1],[Jd,Je,Ja,Jg,Jc,Jb,JM],[Jd,Je,Ja,Jg,Jc,Jb,Kj],[Jd,Je,Ja,Jg,Jc,JL],[Jd,Je,Ja,0xfffcfffffff0fff0,Jc,Jb],[Jd,Je,Ja,Yy,Jc,Jb],[Jd,Je,Ja,0xfffdfffdfff0fff0,Jc,Jb],[Jd,Je,Ja,0xfffefffefff0fff0,Jc,Jb],[Jd,Je,Ja,YC,Jb],[Jd,Je,Ja,YF,Jb,Jh],[Jd,Je,Ja,0xffff0000fffc0000,Jb,Jh],[Jd,Je,Ja,Jc,0xffffaaa0aaa0aaa0,Jb],[Jd,Je,Ja,Jc,0xfffffff0fff5fff0,Jb],[Jd,Je,Ja,Jc,0xfffffff0fffcfff0,Jb],[Jd,Je,Ja,Jc,Jb,0xffffffff3330fff0],[Jd,Je,Ja,Jc,Jb,0xffffffff5550fff0],[Jd,Je,Ja,Jc,Jb,0xffffffff77707770],[Jd,Je,Ja,Jc,Jb,0xffffffffaaa00000],[Jd,Je,Ja,Jc,Jb,0xffffffffaaa0fff0],[Jd,Je,Ja,Jc,Jb,JT],[Jd,Je,Ja,Jc,Jb,0xffffffffbbb0bbb0],[Jd,Je,Ja,Jc,Jb,0xffffffffccc0fff0],[Jd,Je,Ja,Jc,Jb,0xffffffffddd0ddd0],[Jd,Je,Ja,Jc,Jb,Vr],[Jd,Je,Ja,Jc,Jb,0xffffffffeee0eee0],[Jd,Je,Ja,Jc,Jb,YN],[Jd,Je,Ja,Jc,Jb,0xfffffffffff50000],[Jd,Je,Ja,Jc,Jb,0xfffffffffff5fff0],[Jd,Je,Ja,Jc,Jb,0xfffffffffff8fff8],[Jd,Je,Ja,Jc,Jb,Kq],[Jd,Je,Ja,Jc,Jb,0xfffffffffffcfff0],[Jd,Je,Ja,Jc,JK,Jh],[Jd,Je,Ja,Jc,KA,Jh],[Jd,Je,Ja,Jc,KA,YN],[Jd,Je,Ja,Jc,JL,JD],[Jd,Je,Ja,Jc,JL,0xffffffffdddcdddc],[Jd,Je,Ja,Jc,JL,Jh],[Jd,Je,Ja,Jc,J1,JD],[Jd,Je,Ja,Jc,J1,Jh],[Jd,Je,Ja,KU,Jb,JM],[Jd,Je,JC,Jc,Jb,Jh],[Jd,Je,J6,Jc,Jb,Jh],[Jd,Je,JR,Jc,Jb,Jh],[Jd,Qu,Ja,Jc,Jb,Jh],[Jd,X9,Ja,Jc,Jb,Jh],[Jd,Ki,Ja,Jc,Jb,JM],[Jd,Ki,Ja,Jc,Jb,Jh],[Jd,Ki,Ja,KU,Jb],[Jd,Jy,Ja,Jq,Jg,Jb],[Jd,Jy,Ja,Jr,Jg,Jc,Jb],[Jd,Jy,Jg,Jc,Jb,Jh],[Jd,JA,Ja,Jg,Jc,Jb],[Jd,JA,Ja,Jg,Jb],[Jd,Ja,JC,Jg,Jc,Jb],[Jd,Ja,J6,Jg,Jc,Jb],[Jd,Ja,Ku,JJ,Jc,Jb],[Jd,Ja,Ku,Jg,Jc,Jb],[Jd,Ja,JJ,Jc,Jb,JK],[Jd,Ja,0xfff3fff3aaa2aaa2,Jc,Jb],[Jd,Ja,0xfff3fff3fff2fff2,Jc,Jb],[Jd,Ja,JR,Jg,Jc,Jb],[Jd,Ja,Kd,Jg,Jb],[Jd,Ja,J3,Jg,Jc,Jb],[Jd,Ja,J4,Jq,Jg,Jb],[Jd,Ja,J4,Jr,Jg,Jc,Jb],[Jd,Ja,Jq,JP,Jg,Jb],[Jd,Ja,Jq,Jr,Jc,Jb],[Jd,Ja,Jq,Jr,Jb],[Jd,Ja,Jq,Jg,YA,Jb],[Jd,Ja,Jq,Jg,Jc,Jb,Jh],[Jd,Ja,Jq,Jg,Jb,JU],[Jd,Ja,Jq,Jg,Jb,Jh],[Jd,Ja,Jq,Jg,Jb,Kq],[Jd,Ja,QT,Jc,Jb,Kj],[Jd,Ja,QT,Jc,Jb,Jh],[Jd,Ja,Jr,Jg,Jc,Jh],[Jd,Ja,KE,Jg,Jc,Jb],[Jd,Ja,K3,Jg,Jc,Jb],[Jd,Ja,K3,Jc,Jb],[Jd,Ja,JF,Jg,Jc,Jb],[Jd,Ja,Qo,Jg,Jc,Jb],[Jd,Ja,Qo,Jc,Jb],[Jd,Ja,QW,Jc,Jb,Jh],[Jd,Ja,Kx,Jg,Jc,Jb],[Jd,Ja,Kx,Jc,Jb,JD],[Jd,Ja,QX,Jc,Jb],[Jd,Ja,Jg,Kp,Jc,Jb],[Jd,Ja,Jg,KT,Jc,Jb],[Jd,Ja,Jg,KT,Jc,Jb,Jh],[Jd,Ja,Jg,Jc,Q0,Jb],[Jd,Ja,Jg,Jc,Jb,JK],[Jd,Ja,Jg,Jc,Jb,KA],[Jd,Ja,Jg,Jc,Jb,JL],[Jd,Ja,Jg,Jc,Jb,Vp],[Jd,Ja,Jg,Jc,Jb,J1],[Jd,Ja,Jg,Jc,Jb,Km],[Jd,Ja,Jg,Jc,Jb,JM],[Jd,Ja,Jg,Jc,Jb,JT],[Jd,Ja,Jg,Jc,Jb,Vq],[Jd,Ja,Jg,Jc,Jb,J2],[Jd,Ja,Jg,Jc,Jb,Kj],[Jd,Ja,Jg,Jc,Jb,Kq],[Jd,Ja,Jg,Jc,KA],[Jd,Ja,Jg,Jc,JL],[Jd,Ja,Jg,Jc,Vp],[Jd,Qv,Jg,Jc,Jb],[Jd,J3,Jg,Jc,Jb],[Jd,J4,Jg,Jc,Jb,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 827) (nx := stop_x_5) (decHints stop_P 1760 [0x2343df012615a3df,0x4a933df212833df1,0x6161602041b13df3,0x2df42523df312104,0x4041c13df3421a10,0x20c9209316212120,0x2532df1b01b32901,0xf9102042424045cf,0x1232101911b1eb2d,0x1b1213125311b312,0x21b3121329393021,0x01b1c32df05b0139,0x13c53df106102326,0xcb60523623130202,0x4021211b3601b350,0x92df90620705101b,0xb4204db40163df45,0x7b0fb2df4041b40f,0x1c2261df40405941,0x15453df205533df0,0x5df1dfdf1dff53df,0xef1df17b0c2df191,0x101361df4a33df15,0x92dfa82df4f92df0,0x51df4041400a2df9,0x0463dfd82df19105,0xf803df0482df2404,0x212121010101e03d,0x27cf40141692df41,0x3dfe5f2041a032eb,0xc2042eb10a420471,0x12413df030201421,0xc230203733df0410,0x20421c20513df341,0xb4020341c20202a0,0x10420130b93df409,0xb01047a2df092df0,0x52fb1c93df40414f,0x4125bf1fb1fb1fb1,0x4020314201949639,0x33b40943df643df9,0x212125bf2438f204,0x1301243024109b40,0x63df4141ad2df414,0x9d43df0751df419c,0xc63dfe82df1b51df,0x2101c214040ff1df,0x04f71dfd43df3409,0x1434042424320202,0xf40950a3df202104,0xf01040919101cd2d,0x019191c61df9f43d,0x0401a3df40d13df4,0x9191924021210101,0x4042424302020201,0xf0302921c0310419,0x0204202020ccf43d,0x1b17b17b11c2df41,0x1b31210461df4251,0x4904813dfeaf2041,0x7b1b12101b414219,0x2c2df11b241b0a12,0xa33df92101c422df,0x415c2df412020423,0x93f02df94cc1b21b,0x202cc12121214294,0x12dff82dfd72df20,0xfb1dfd32df903df3,0x2853df610633df2d,0x132020202023b101,0x253dfa121217c17c,0x121ed1323553df7c,0xcf0323753dfed012,0x353dfa053df2121b,0x5453dfa121213231,0x7c17c1dd2df7c023,0x2457c3653df017c1,0x232021b9105b4025,0xe13df30102021241,0x3010a42194304041,0xa941c03df4101040,0x30231010405043a1,0x2030c1df23a412df,0x01b121959043a430,0x104130931a430512,0xa1a4094323404130,0x31a430a1201b1230,0x431b1a40940423df,0x2341f13df3401239,0x3df3a0341f13df30,0x318e1df307c17c61,0x1df307c17c0613df,0xd13a0307c310518e,0xed0a01a9e1dfed1e,0xa0343401b3103030,0x94023df349a03434,0x6030920409202142,0xb36fd2df09203023,0xf0ec1dffb11bfb01,0xdf0263df17b2283d,0x0e2dffbd53df1063,0x83dffc1df2393df0,0xd53df1363dfcc018,0x1df020d1df1e2df0,0x61df363df263dffe,0x20120204e71df01d,0x4492df0212040201,0x404463df04040402,0x4163df14040792df,0x15fb663df1540240,0x1515152e1df563df,0x51c93df05251fb15,0x5f210fb763df0121,0x3df963df0d013dff,0x4504024010210186,0xfd51df42c63df040,0xa3df017e2df0d63d,0x61df4e63dfc63df1,0x3df104040202040e,0x4f51df124c81dfc6,0xdf02408e2dff63df,0xcce63df2d63df981,0x2df4db2df01f63df,0x42017b522df1b04c,0xfbb2df173df561df,0x632dfcc603dfb81d,0xf5d1dfccd53df11c,0x2df2021b2cc2373d,0x12df691dff63dfb8,0xdf2bf273dfab2df0,0xfcc173dfd53df222,0xb473dfb73df2891d,0x07b0101b0573df27,0x2273df1b11b1d1df,0x1b41263df4371df0,0x1012104121373df0,0x2112df402a73df02,0x4263df04913df0bf,0xdf4473df21b41042,0x58f2322df1b07b73,0x11b063df01b223df,0x1b573df2121b41b0,0x212df4020101b27b,0xae2df2d2df881df2,0x3df373df42363df4,0x2df181df07c2df47,0x0732dfccbe2df23d,0x73df121cce53df14,0x20201c0ce2df2026,0x1ca83df202773df0,0x2df2512df192df02,0x32dfa03dfde2df4d,0xe83df2fb1df1040e,0xdf873df23b10181f,0x2020ee2df2020973,0x2ee2df02a73df020,0x10202044f293df20,0x2df25d2df04ac2df,0x12b73df12101210f,0x97ae1df9212313df,0xdf081f2df01d81df,0xf0c51df4583df073,0x101081df21052f2d,0x1040152105f2df10,0xdf6cf21021021040,0x20a83df2423d1113,0x2df03b0103b05101,0x7c683dfd73df017f,0x0d41dfb83dff61df,0x18f2df03b0120202,0x88fd83dfedf73df0,0x31df2612df292df0,0x0120093df240401f,0x083dfbcfaf2df051,0x2193df071df783df,0xdf2712df392df021,0x1df041dff32dfb03,0x0120293df240400c,0x832df1b09036f201,0xdf11b213df141df2,0x11b01b241b01bf53,0x3df283df010cf2df,0x0252393df171df88,0x3df241df2932df1b,0x41b01b063df11b32,0x3b0803b0121201b2,0x3df383df05df2df0,0x3b203b0e41df7cc8,0xa3df08ff2df03b05,0x3df5271df43a3df2,0x02400a3df20204a1,0x021a3df0123df404,66]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[KN,Je,JA,Ja,Jb],[KN,Je,Ja,Jc,Jb,Jh],[KN,Je,Ja,Qw,Jb],[KN,Ja,Jg,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 827) (nx := stop_x_5) (decHints stop_P 19 [0x202042021215a3df,0x0000020204a3df20]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3) ++ stop_d_6_4) ++ stop_d_6_5)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1217 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[Kk,Jf,Jd,Je,Ja,Jc,Jb],[Kk,JH,Jd,Je,Ja,Jc,Jb],[Kk,Jd,Je,Ja,Jc,Jb],[Kk,Jd,Je,Ja,Jc,Jb,Jh],[V5,Jd,Je,Ja,Jc,Jb,Jh],[Vs,Jd,Je,Ja,Jc,Jb],[Vs,Jd,Je,Ja,Jc,Jb,Jh],[Qx,Jf,Jd,Je,Ja,Jc,Jb],[Qx,Jd,KP,Jk,Jj,Jc,Jb],[V6,Jd,Je,Jk,Jj,Jc,Jb],[KF,Jf,Jo,Jd,Jk,Jj,Jc],[KF,Jf,Jd,Je,Ja,Jc,Jb],[KF,Jd,K8,Jk,Jj,Jc,Jb],[QH,Jf,Jd,Je,Ja,Jc,Jb],[QH,Jd,Je,Ja,Jc,Jb],[Ke,Jf,Jp,Je,Jk,Jj,Jb],[Ke,Jf,Jd,Je,Ja,Jc,Jb],[Ke,Jd,Je,Ja,Jc,Jb],[Jf,Kf,Jo,Jd,Jk,Jj,Jc],[Jf,Kf,Jd,Je,Ja,Jc,Jb],[Jf,JB,Jd,Je,Ja,Jc,Jb],[Jf,Jv,Jp,Je,Jk,Jj,Jb],[Jf,Jv,Jd,Je,Ja,Jc,Jb],[Jf,JH,Jd,Je,Ja,Jc,Jb],[Jf,Ji,Jd,Je,Ja,Jc,Jb],[Jf,Ji,Jd,Ja,Jc,Jb],[Jf,JW,Jd,Je,Ja,Jc,Jb],[Jf,Jl,Jd,Je,Ja,Jc],[Jf,Jl,Jd,Je,Ja,Jc,Jb],[Jf,KJ,Jd,Je,Ja,Jc,Jb],[Jf,QJ,Jd,Je,Ja,Jc,Jb],[Jf,Kl,Jd,Je,Ja,Jc,Jb],[Jf,Jo,Jp,Je,Jk,Jj,Jc],[Jf,Jo,Jp,Je,Jk,Jj,Jc,Jb],[Jf,Jo,JO,Jd,Jk,Jj,Jc],[Jf,Jo,Jx,Je,Jk,Jj,Jc],[Jf,Jo,Jx,Je,Jk,Jj,Jc,Jb],[Jf,Jo,Jd,Jw,Jk,Jj,Jc],[Jf,Jo,Jd,Jw,Jk,Jj,Jc,Jb],[Jf,Jo,Jd,Je,Ja,Jc],[Jf,Jo,Jd,Je,Ja,Jc,Jb],[Jf,QA,Jd,Je,Jk,Jj,Jc],[Jf,Ju,Je,Ja,Jc,Jb],[Jf,Jp,Jw,Je,Jk,Jj,Jb],[Jf,Jp,Je,K8,Jk,Jj,Jc,Jb],[Jf,Jp,Je,Jk,Jj,Jc,JD],[Jf,Jp,Je,Ja,Jc,Jb],[Jf,JI,Jd,Je,Jk,Jj,Jb],[Jf,JI,Je,Jk,Jj,Jc,Jb],[Jf,JI,Je,Jk,Jj,Jb],[Jf,Ks,Je,Jk,Jj,Jc,Jb],[Jf,K6,Je,Ja,Jc,Jb],[Jf,Qk,Je,Jk,Jj,Jc,Jb],[Jf,Q9,Jd,Je,Jk,Jj,Jc],[Jf,JO,Jd,Je,Ja,Jc,Jb],[Jf,Jn,Jd,Je,Ja,Jc,Jb],[Jf,Jn,Je,Ja,Jc,Jb],[Jf,Jx,Jd,Je,Ja,Jc,Jb],[Jf,Jx,Je,Jk,Jj,Kp,Jb],[Jf,Jx,Je,Jk,Jj,Jc,JD],[Jf,Jx,Je,Ja,Jc,Jb],[Jf,Vg,Je,Jk,Jj,Jc,Jb],[Jf,Jt,Jd,Je,Ja,Jc,Jb],[Jf,Jt,Je,Ja,Jc,Jb],[Jf,KS,Je,Jk,Jj,Jc,Jb],[Jf,Kt,Je,Jk,Jj,Jc,Jb],[Jf,Jd,Qs,Je,Ja,Jc,Jb],[Jf,Jd,Jw,Je,Ja,Jc,Jb],[Jf,Jd,JV,Je,Ja,Jc,Jb],[Jf,Jd,KP,Je,Ja,Jc,Jb],[Jf,Jd,KP,Jk,Jj,Jc,JD],[Jf,Jd,Je,K8,Ja,Jc,Jb],[Jf,Jd,Je,Kh,Jk,Jj,Jb],[Jf,Jd,Je,Jk,Jj,VZ,Jb],[Jf,Jd,Je,Jk,Jj,Jc,Km],[Jf,Jd,Je,Jk,Jj,Jc,J2],[Jf,Jd,Je,Jy,Ja,Jc,Jb],[Jf,Jd,Je,Kn,Ja,Jc,Jb],[Jf,Jd,Je,JS,Ja,Jc,Jb],[Jf,Jd,Je,Ja,JC,Jc,Jb],[Jf,Jd,Je,Ja,Jg,Jc,Jb],[Jf,Jd,Je,Ja,Ko,Jc,Jb],[Jf,Jd,Je,Ja,Kp,Jc,Jb],[Jf,Jd,Je,Ja,Jc,Jb,JD],[Jf,Jd,Je,Ja,Jc,Jb,Jh],[Jf,Jd,Je,Ja,Jc,JD],[Jf,Jd,Je,Ja,Jc,Jh],[Jf,Jd,Ja,Jg,Jc,Jb],[Kf,JB,Jd,Je,Ja,Jc,Jb],[Kf,JH,Jd,Je,Ja,Jc,Jb],[Kf,Jo,Jd,Ja,Jc,Jb],[Kf,Jn,Jd,Je,Ja,Jc,Jb],[Kf,Jd,Je,Ja,Jc,Jb,Jh],[Kf,Jd,Ja,Jg,Jc,Jb],[Q1,Jd,Je,Ja,Jc,Jb],[4293918720,Jd,Je,Ja,Jc,Jb],[JB,Jv,Jd,Je,Ja,Jc,Jb],[JB,Ji,Jd,Je,Ja,Jc,Jb],[JB,Ji,Jd,Ja,Jc,Jb],[JB,Jl,Jd,Je,Ja,Jc],[JB,Jl,Jd,Je,Ja,Jc,Jb],[JB,Jl,Jd,Je,Jc,Jb],[JB,KJ,Jd,Je,Ja,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1217) (nx := stop_x_6) (decHints stop_P 2032 [0x60a7bff5f60b25df,0xf3a00f3a20f03cd4,0xfcf0dcf6240f3650,0x13150df6d304062d,0xa0137bfcd4142324,0x010f0d43ad02d601,0xdf4150dfa4309349,0x3a434bd6d340a3e4,0x0f419432ad4dfa24,0x30db8d101eb1a23d,0x43430db4e4df4314,0x0e41dffaf610db1a,0xf94d62061df125c2,0xf6233b62a30f3ad1,0x31314d34b315164d,0x136512ebf6c71f31,0xdf310f41df1226f5,0x213134f43f1f1361,0x64df616f26fa24f1,0xdf48f61df1f314a1,0x51dfa5c0241df961,0x7060a36f06461dff,0xc40df3c4df02b080,0xf1308b121044f360,0xaf108b112f8b1346,0x5c0a8f6010051dfe,0x133fa98f1a12f131,0xca1fe0f1010094df,0xf51214b6c264fa05,0x0bab71df43121260,0x0f312a133b101202,0x030c2301d30b3026,0x61df248f00bd91df,0x3020a50df06cf10a,0x8b1312131213070f,0x7d1df31a05c3132f,0x32068feaf10b15c0,0x01d22fa56f1232f1,0x0206550dffcf0623,0xf2f372df6106060a,0xf10b104017676121,0xdf21161df312621d,0xf1073f82f1216451,0x3f84f53f80fe4fc4,0xf90f61e2f612df64,0x0f6852df94f0b50d,0x3f82f72f83f10101,0xb4f8bf66f1c50df7,0xf0f01f52f63f0a4f,0x1f92fd4f62f090f6,0x1011f101010142fb,0x11fa2f0315aaf10b,0x40f21f0bbf16f201,0x5f00bc6f02b6f33f,0x2f31f23b23b296f3,0xbfa3f45f02a50dfb,0xfa6ff4f86f0215fc,0x0abf42f43f55f276,0xb2aa2df64f040202,0x1df125c232e7f320,0x005fe8f93f25f2a4,0x22f020b2f31fb1f2,0xf15c121010901212,0x33b126131a16641d,0xf081f23dd2dfd6f2,0x541df261df20c50d,0x5109012510201020,0xdbf3b1202119f251,0x175f5151a6ac2f12,0xc1faf6f2108b29f5,0xd2f8b1313136c215,0x17f31c3f51515136,0x39f515175f516c61,0xf3b2149f32f6f11b,0x3b03b1559f27f626,0xf16185f6d2f551df,0x39f53f3b29fc3fe6,0x9f2df944f2832151,0xf310107cf2602151,0x0f212c1f17f65f07,0x70f95f60f23b49f8,0xf0b69f214b512515,0xf47f030f89f19f0d,0xdf0b101ad00f633d,0x771df2671df0b550,0x7f5052f7f0dfd3f1,0x9f67f0e6f65f77f5,0x6c0f60101f4f93f9,0x5175ff6f51e3f351,0x3a1ab9f16a651a9f,0xaf0ba197f8b1a51a,0x2f5c0a87f01b9fa0,0x9f120b5c521df0b1,0xfa1a9f5c0f0fa5fc,0xfa0a2f5c29fc1f97,0x4b132f5c76f05fd9,0x4ba21cf314b8b212,0x124b1e9fa4bf9f21,0xb124bf3f24b24b8b,0xfa6a0b32e9f46fa0,0x1af2a0b0afbc0bc2,0xf20a0901df3e63df,0x0ba4b062fd5f321d,0xa7f514b511af30b2,0x0751df1040173273,0xaf1216a7f361df31,0x3b30df3015fd2f34,0xb61df67b3df0601d,0x461df32af05c0fbf,0xf3060600b06111df,0x22d3b30df7a3dfe7,0xfe11dfc7f35b65b3,0xf0e0f3b7f02ddb3d,0xee0df7af60c3df6a,0xafc01df4cfb5f00b,0x1dfa11df32f01df3,0x06063f8af5af6201,0x3085f07f3cf3619f,0xc0d7f86f25fc11df,0x5060b05a02010615,0x35135a108f8b1310,0xc5f06215c5118f51,0xb0cfb5f0508f5c03,0x1f5cff7f12010210,0xf5cc3f17f18f3100,0x14ba6fe8f28fa0ca,0xf21010614df3d5f2,0x0b61cf125c20851d,0xfa20b23620ba30b3,0xf8f0df20be5f431d,0x211fadaf90ff3ff9,0xeaf8b13123a6038f,0x02faf366c34ba2a1,0x0df0201e1f054df6,0x1079f20561df3065,0x176171f654df6120,0x51df12a9f1615040,0x8f69f21661df310a,0x6abf0bf539f49f15,0x61954df4628464df,0xf2623b10c51df121,0x2161064df44d611b,0x41df3b0b10d51df1,0xbff31df6141df310,0x1141df51ebf351ab,0x51764df9617f1f63,0x06263b62b9f89f61,0x12512441df3b3101,0xc31a12641df316c3,0x1351a262061df316,0x51ae3f1531361df5,0xdfdaf8b1661df513,0x5f013d03184df941,0xf61df1dafcaf00bb,0x3f20761df3010d8f,0x20d84dfd41df210b,0x20c8f171df202020,0x4df34fe5f0306bf0,0xbf07bf064dfd1f76,0xfb7f00b0220f0307,0xdf9bf01271df02e5,0xdf306bf00b59fb41,0x94614df431df0c41,0xdfa8f0cd4336f034,0xf47fe11dfc7f3294,0xfc5f47f0b20e7f9a,0x1df901df0431df87,0x7f151df212194fc6,0xf21f861df251df32,0x174f5c841df1741d,0xdf2824f26bf21f30,0x51df23f230408041,0xaf024af1018b4dfb,0xf7f0b20baf23d3f5,0xf073f82f10202c9f,0xdf2650df3b23b258,0x33b25c2951df1e51,0xa2d7f10194dfa23b,0x294dfa1a2a1a12a2,0x08fa35c26af15c10,0x32b6fa1a1a371df1,0xf380b28a884df938,0x3bc4f20bfaf32a57,0x4df4342309fa0232,0xb31d30a984df033e,0xf0bf5f38f3a67f30,0x023195f31bfd4f8c,0xdf3b2a6bfb2f31f3,0x3bb41df151dfa141,0x18f77f1313cf680b,0x3b151e4f3b03b97f,0x1df3540df38f3f8f,0x1df251df0f31df44,0xdf0b30ac41df0386,0xf99fc11df0303fd4,0xcf0a0a31df3d9f28,0x2f84f571dfe51df2,0x33b3341dfdbf0bf9,0xab2f6bf31f03b37f,0xd50f0f4dfc61df02,0x5df071df291f03f0,0xdf371df0a1f98fa0,0x721df7f0df8af115,0xf5cfbf0df02921df,0x73f650df82f202a5,0x1df55f2571df8cf0,0xb23b2b8f0e61dfd6,0x20c300c20c56f023,0x1df30c2a20c23a03,0x3431314323101297,0x3c71df2828413df2,0x971df215160f2131,0x01b3df1015b01231,0x2439cf6146315231,0xa421324321320a29,0x49cf202828202028,0x17d2070b21512121,0x71df20d71df20b10,0xdb0807924df00b0e,0x10ad1df20102b010,0x033bf030c23132b0,0x702f71dfa0081df3,0xcf02023200c04010,0x020281df581df0ca,0x0450df572df712df,0x0381df481df0cacf,0xfcc2df382df181df,0xf2981df2bf02781d,0x0403a2df4020dc2d,0x991df0202391df02,0xf202bf302181df02,0x881df200d2dfd81d,0x2010f71df202bf20,0x02891df020201020,35]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[JB,Kl,Jd,Je,Ja,Jc,Jb],[JB,Jo,Jd,Je,Ja,Jc,Jb],[JB,JO,Jd,Je,Ja,Jc,Jb],[JB,Jt,Jd,Je,Ja,Jc,Jb],[JB,Jd,Jw,Je,Ja,Jc,Jb],[JB,Jd,JV,Je,Ja,Jc,Jb],[JB,Jd,KO,Je,Ja,Jc,Jb],[JB,Jd,KO,Ja,Jc,Jb],[JB,Jd,Je,Qu,Ja,Jc,Jb],[JB,Jd,Je,Kn,Jc,Jb],[JB,Jd,Je,Ja,Jg,Jc,Jb],[JB,Jd,Je,Ja,Ko,Jc,Jb],[JB,Jd,Je,Ja,Jc,Jb,JD],[JB,Jd,Je,Ja,Jc,Jb,Jh],[JB,Jd,Je,Ja,Jc,Jh],[JB,Jd,Qu,Ja,Jc,Jb],[JB,Jd,Ja,Jg,Jc,Jb],[Ky,Jd,Je,Ja,Jc,Jb],[JQ,Jd,Je,Ja,Jc,Jb],[JQ,Jd,Ja,Jg,Jc,Jb],[Jv,JH,Jd,Je,Ja,Jc,Jb],[Jv,Ji,Jd,Ja,Jc,Jb],[Jv,Jl,Jd,Je,Ja,Jc,Jb],[Jv,QJ,Jd,Je,Ja,Jc,Jb],[Jv,Jo,Jd,Je,Ja,Jc,Jb],[Jv,Jp,Jd,Je,Ja,Jb],[Jv,Jn,Jd,Je,Ja,Jc,Jb],[Jv,Jt,Jd,Je,Ja,Jc,Jb],[Jv,Jd,Je,Jy,Ja,Jb],[Jv,Jd,Je,Kn,Ja,Jc,Jb],[Jv,Jd,Je,QE,Ja,Jc,Jb],[Jv,Jd,Je,Ja,J6,Jc,Jb],[Jv,Jd,Je,Ja,Jg,Jc,Jb],[Jv,Jd,Je,Ja,Ko,Jb],[Jv,Jd,Je,Ja,Jc,Jb,JD],[Jv,Jd,Je,Ja,Jc,Jb,Jh],[Jv,Jd,Ja,Jg,Jc,Jb],[Q2,Jd,Je,Ja,Jc,Jb],[Vt,Jd,Je,Ja,Ko,Jc,Jb],[Vt,Jd,Je,Ja,Jc,Jb],[Vu,Jd,Ja,Jg,Jb],[0x0002000200020002,JH,Jd,Je,Ja,Jc,Jb],[Q5,JH,Jd,Je,Ja,Jc,Jb],[0x000a0000000a0000,Jd,Je,Ja,Jc,Jb],[Vv,JH,Jd,Je,Ja,Jc,Jb],[Vv,Jd,Je,Ja,Jc,Jb],[JH,Ji,Jd,Je,Ja,Jc,Jb],[JH,Ji,Jd,Ja,Jc,Jb],[JH,Jl,Jd,Je,Ja,Jc,Jb],[JH,KJ,Jd,Je,Ja,Jc,Jb],[JH,Kl,Jd,Je,Ja,Jc,Jb],[JH,Jo,Jd,Je,Ja,Jc,Jb],[JH,Ju,Je,Ja,Jc,Jb],[JH,JO,Jd,Je,Ja,Jc,Jb],[JH,Jn,Je,Ja,Jc,Jb],[JH,Jt,Jd,Je,Ja,Jc,Jb],[JH,Jd,Jw,Je,Ja,Jc,Jb],[JH,Jd,JV,Je,Ja,Jc,Jb],[JH,Jd,Je,Ja,Jg,Jc,Jb],[JH,Jd,Je,Ja,Ko,Jc,Jb],[JH,Jd,Je,Ja,Jc,Jb,JD],[JH,Jd,Je,Ja,Jc,Jb,Jh],[JH,Jd,Ja,Jg,Jc,Jb],[0x000a000aaaaaaaaa,Jd,Je,Ja,Jc,Jb],[Xc,Jd,Je,Ja,Jc,Jb],[Ji,JW,Jd,Ja,Jc,Jb],[Ji,Jl,Jd,Je,Ja,Jc,Jb],[Ji,Jl,Jd,Ja,Jc,Jb],[Ji,KJ,Jd,Ja,Jc,Jb],[Ji,QJ,Jd,Ja,Jc,Jb],[Ji,Kl,Jd,Ja,Jc,Jb],[Ji,Jo,Jd,Ja,Jc,Jb],[Ji,Ju,Jd,Ja,Jc,Jb],[Ji,Jp,Jd,Ja,Jc,Jb],[Ji,K6,Jd,Ja,Jc,Jb],[Ji,Jn,Jd,Je,Ja,Jc,Jb],[Ji,Jn,Jd,Ja,Jc,Jb],[Ji,J0,Jd,Ja,Jc,Jb],[Ji,Jx,Jd,Ja,Jc,Jb],[Ji,Jt,Jd,Je,Ja,Jc,Jb],[Ji,Jt,Jd,Ja,Jc,Jb],[Ji,Jd,XX,Ja,Jc,Jb],[Ji,Jd,Je,Kn,Ja,Jc,Jb],[Ji,Jd,Je,Ja,Jc,Jb,Jh],[Ji,Jd,K2,Ja,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1217) (nx := stop_x_6) (decHints stop_P 1564 [0x09010201050b25df,0xf191df20200c020c,0xdf24f2df144f513d,0x1df2302915128091,0x70f232691df020a9,0x9971dff81df281df,0x10e93df0c0081df2,0x23f91df00c300c70,0x14df102b34df3030,0x91df0202a540df04,0x10754df1b02320a2,0x1df0c02320400c70,0x4df2791df61620f8,0xf20c302415120c86,0x20c2e81df020c91d,0x32040e54df202024,0x4df020091df30c02,0x91df30cf54df07e5,0x20e54df0c881df00,0x8070202070202020,0x491df20207b4df20,0x91df0200c2acf020,0x3a2020adb010202b,0x581df238320a2832,0xc81dfb81dfa02023,0x02f54df406e4df20,0x0db02bf20230c934,0xe4df08e54df2bf04,0xf905df805df02026,0xf02acf591df0350d,0x32ca1df10b020a1d,0x101d37bfda1df012,0xfea1df1ba1df0b10,0xa1df3106a1df1b1d,0x1dfa09a1dfaa1dff,0x223f7a1df8a1df0b,0x1df32fd121202720,0x8f2cb1dfaab1df1c,0xdf28b1dfa0c1df77,0xb1df28202091f2c1,0x6b1dfbcfeb1df203,0xb1dffdfb1dfbb1df,0xb1dffd3c1df78f2d,0x1df0101275c1df29,0x12b31030402df17f,0x7b1010952df10303,0xc17c1df8c1df0fc1,0x0204020a2df64f0f,0x012eb321d1df3212,0x7c1df22f29c1dfeb,0xbf71df202ebac1df,0x7b020201ed2df01e,0x2df9128150202121,0x312108d1df21528f,0xf1dd15d081df25d1,0x1df122d1df10153d,0xc1df30ec1df32fdc,0x0be0f101ed3df019,0x0312b3bd1df10301,0x0714df10303dc1df,0x8c1218c09d1df232,0x774df1b40df18c23,0xd1df0212bcd1df10,0x2020eb0eb2ac1df6,0x202125102010e1df,0x11e1df01010eb010,0x10101301eb02b020,0xd1df0d1dffc1df10,0x281eb1eb2eb13ebd,0x106b4df217104081,0xb17b127b014d1df2,0x26c1df1212b17b27,0xb0f8a684df918323,0x1bc1dfa032a12121,0xf034e4df43423b0f,0xdf2e1df3db1a784d,0xeb30a6d1df2318c1,0x724df10a1f10db1a,0x108d11f4dfdd1df0,0x705dffd1df23b1df,0x1df025d1df3d1df0,0xdf56f12ec1df7bcc,0xdf7b22e1df07bcd1,0xc03e1df1017b2ed1,0x305e1df124e1df15,0x1dfa2a10adb01212,0x0202020db080706c,0x8f02707b77b6c1df,0xdf6128e1df07fc7b,0x0303c02df0305202,0x05b34bf0102df123,0x61d3010102019431,0x2df03f02df0002df,0x0df2b30df2040690,0xf202994df122b2d4,0x0207010201206f1d,0x802df314102df104,0x1df07019191ccf96,0xdf1ccf9f1df10f6f,0x401d4020af1dfbf1,0x0404002df0404020,0x1010302301203ecf,0x09021051303602df,0x02f1df9092910531,0xcf2df915129836b9,0x1df9691931096032,0x191ad01373df03df,0x4bf013105b020109,0x09342d05b00b3093,0xdf0606020601d302,0x010603ff1df03f02,0x1df3104021ce1df5,0xdf13041df1df40ef,0x1462a54df41239e1,0x0202080208013149,0x94ccf010202df404,0x3b02dfa02df04094,0x3010a23e1df10104,0x32408f1df3159310,0xa020230319393930,0x4040bdcf301d3020,0xcf302df0d0202080,0xb1df4112df012dfc,0x01020200b0202106,0x517b101412df3d02,0x92df042147420101,0x11b2df248a2df04e,0x412727212632df62,0x2042043f20240125,0xdf04721522df4120,0x22df4e12df042a12,0xf1dff12df2122df0,0x12df272df422df06,0x732df532df912df8,0xdf012450df322df4,0xd12dfc12df0fc222,0x1f0b12df20552df1,0x181df0322df442fb,0x1710821217c1df02,0x90901717352df1fc,0xa62df082813df081,0x5101fc12121252df,0x22f2df8781909051,0xdf707703df403df8,0x22df1510e52df032,0x53f80f1922df2198,0x3df5151281df9215,0xf072dfb62df01057,0x17b152ff42df052d,0x21f0fb42dfc62df0,0x44df662f0b50df01,0x0702b3df316b05b1,0xdf0605b2152df015,0xf0822df332df1432,0x32df05b344dfc42d,0x0fc0132df232df14,0xff22dfd62dfe22df,0x7104e3df5e3df163,0x2f832dfd22df1fc1,0xf932df072f9f1dfe,0x01f0101057b1a12d,0x4df212128444df62,0x12615040172721f1,0xc32df922df242df2,0x12832df61e42df61,0xd32df2142dff32df,0xfe32df0650df90f6,0x2df0106f1df2162d,0xc22dfb22df10fc44,0x042df090f6542df0,0x80510b12df2342df,0x1c871dfd42df83f0,0x0201c720207b4df2,0x34494df043032402,0x7414694df24ad4df,0xf414684fc32df094,0x414741949490172d,0x452df08210414207,881119]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Ji,Jd,Jy,Ja,Jc,Jb],[Ji,Jd,Kn,Ja,Jc,Jb],[Ji,Jd,Ja,Ku,Jc,Jb],[Ji,Jd,Ja,JJ,Jc,Jb],[Ji,Jd,Ja,J4,Jc,Jb],[Ji,Jd,Ja,Jg,Jc,Jb],[Ji,Jd,Ja,Ko,Jc,Jb],[Ji,Jd,Ja,Jc,Jb,JK],[Ji,Jd,Ja,Jc,Jb,JU],[Ji,Jd,Ja,Jc,Jb,JD],[Ji,Jd,Ja,Jc,Jb,Jh],[Ji,Jd,Jg,Jc,Jb],[Q6,Jd,Kn,Ja,Jc,Jb],[Q6,Jd,Ja,Jc,Jb],[KQ,Jd,Jy,Ja,Jc,Jb],[KQ,Jd,Ja,Jc,Jb],[0x000e000e000e000e,Jd,Je,Ja,Jc,Jb],[0x000f000000000000,Jd,Je,Ja,Jc,Jb],[JW,Jl,Jd,Je,Ja,Jc,Jb],[JW,Jo,Jd,Je,Ja,Jc,Jb],[JW,Jp,Jd,Je,Ja,Jb],[JW,Jt,Jd,Je,Ja,Jc,Jb],[JW,Jd,Je,Jy,Ja,Jb],[JW,Jd,Je,Ja,Jg,Jc,Jb],[JW,Jd,Je,Ja,Jc,Jb,JD],[JW,Jd,Je,Ja,Jc,Jb,Jh],[JW,Jd,Ja,Jg,Jc,Jb],[0x000f0000ffff0000,Jd,Je,Ja,Jc,Jb],[Jl,KW,Jd,Je,Ja,Jc,Jb],[Jl,Ju,Jd,Je,Ja,Jc,Jb],[Jl,Jp,Jd,Je,Ja,Jc,Jb],[Jl,JO,Jd,Je,Ja,Jc,Jb],[Jl,Jn,Jd,Je,Ja,Jc,Jb],[Jl,Js,Jd,Je,Ja,Jc,Jb],[Jl,Js,Je,Ja,Jc,Jb],[Jl,Jx,Jd,Je,Ja,Jc,Jb],[Jl,Jt,Jd,Je,Ja,Jc],[Jl,Jd,KN,Je,Ja,Jc,Jb],[Jl,Jd,Qs,Je,Ja,Jc,Jb],[Jl,Jd,Jw,Je,Ja,Jc,Jb],[Jl,Jd,Je,Jy,Ja,Jc,Jb],[Jl,Jd,Je,JA,Ja,Jc,Jb],[Jl,Jd,Je,JA,Ja,Jb],[Jl,Jd,Je,Kn,Ja,Jc],[Jl,Jd,Je,Ja,J4,Jc,Jb],[Jl,Jd,Je,Ja,Jc,Jb,JU],[Jl,Jd,Je,Ja,Jc,Jb,Jh],[Jl,Jd,Je,Ja,Qw,Jb],[Jl,Jd,Je,Jc,Jb,Jh],[Jl,Jd,Ja,Jg,Jc,Jb],[Jl,KN,Je,Ja,Jc,Jb],[Xg,Jd,Je,Ja,Jc,Jb],[JN,Jd,Je,Ja,Jc,Jb],[Qg,Jd,Je,Jy,Ja,Jc,Jb],[Qg,Jd,Je,Ja,Jc,Jb],[KJ,Jn,Jd,Je,Ja,Jc,Jb],[KJ,Jd,JV,Ja,Jc,Jb],[KJ,Jd,Je,Ja,Jc,Jb,Jh],[QI,Jd,Je,Ja,Jc,Jb],[Qi,Jo,Jd,Jk,Jj,Jc,Jb],[Qi,Jd,Je,Ja,Jc,Jb],[0x222a222a222a222a,Jd,Je,Ja,Jc,Jb],[QJ,Jd,Je,Ja,Jc,Jb,Jh],[0x33303330fff0fff0,Jd,Je,Ja,Jc,Jb],[0x3330fff03330fff0,Jd,Je,Ja,Jc,Jb],[Kl,Jn,Jd,Je,Ja,Jc,Jb],[Kl,Jd,JV,Ja,Jc,Jb],[Kl,Jd,Je,Ja,Jc,Jb,Jh],[QK,Jd,Je,Ja,Jc,Jb],[Jo,Ju,Jd,Je,Ja,Jc,Jb],[Jo,Jp,Jd,Jw,Jk,Jj,Jb],[Jo,Jp,Jd,Je,Ja,Jc,Jb],[Jo,KH,Jd,Jk,Jj,Jc,Jb],[Jo,JO,Jt,Jd,Jk,Jj,Jc],[Jo,JO,Jd,Ja,Jc,Jb],[Jo,Jn,Jd,Je,Ja,Jc,Jb],[Jo,Jx,Jd,Je,Ja,Jc,Jb],[Jo,Jt,Jd,Jw,Jk,Jj,Jc],[Jo,Jt,Jd,Je,Ja,Jc],[Jo,Jd,Jw,Ja,Jc,Jb],[Jo,Jd,Je,Jk,Jj,Jc,Jb,J1],[Jo,Jd,Je,Jk,Jj,Jc,J1],[Jo,Jd,Je,Jy,Ja,Jc,Jb],[Jo,Jd,Je,Ja,J4,Jc,Jb],[Jo,Jd,Je,Ja,Jc,Jb,JU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1217) (nx := stop_x_6) (decHints stop_P 1658 [0x2df017b17b1b25df,0xdf462df01722dfe6,0xdf02652df1c02905,0xf3f4df1752df0250,0xdfa52df015752f4d,0x824e3df815151e12,0xf4f4df2f4df4f4df,0x832df2af1df1132d,0x32df24f1df3f1df1,0xfb52df02a4fb4f1d,0xf215172381dfe52d,0xdf381dfd52dfc52d,0x52df010515151f12,0x086a1df062df0fcf,0xdf3f4df87b5e3df8,0x1ccf41432df02515,0x2df70b32dfa32df7,0x72df421582f120a2,0xfc7262df172acf01,0xf12510178f362df7,0xfc12562df010762d,0xf4df4f4df515df81,0x32dfbf1df1232df4,0x42df8bf66f142dff,0xdf15e2f88f642df7,0x1dff62df862df652,0x52df122df022df48,0xdf0481df7962df06,0x51515151522df622,0xf542df05f4df1810,0x9332df782821650d,0xf7e4fc4f1242df21,0x70581df92151842d,0xdf045712151522df,0x04350df172df4932,0xf62df862df4a52df,0x414741d52dfc52df,0x342df042df0e52df,0x942dfa42df92fd4f,0x322df4752df010f4,0x0562df322df250df,0x801401662df8c1df,0x072151773f521787,0xdfc8f02087820202,0x72df010712102472,0x872df08781772df9,0x0fc672dfa72dfd8f,0xf10b202077d02078,0x1202b40df2dbfd3d,0xdf04040eb4014eb2,0x1210910401404c72,0xd91912df2df15218,0xf0101e40df05d195,0x11f23151210201a2,0x010107101011f101,0x72df401017b80208,0x72df01040919191d,0x9121231518b1df4f,0x2030204019191910,0x8014040282df40db,0xdf01e72df8d0207b,0xdf4182df082df282,0x210202b02017b9b1,0x2913df0202723df0,0x20242b2df2020120,0x782df883df292df0,0xf0982df1ab1c23df,0xf0692df40201882d,0xf93f0423b2dfda2d,0x83df192df982dff4,0x1a43dfa82df02025,0x01c82df0d82df1bb,0xf024b2dfea2df042,0xfd82dfb82df76f05,0x212122a3df429c1d,0x4212547212793df3,0x202415f242392df0,0xa92df944df02a2df,0xb92df0316b17a3df,0xeb0582df4020b3df,0x5f042fa2df092df0,0x2322d3df020386f2,0xc3dfdc3df20d3df0,0x5ff82df992df040e,0x782df4a92df26bf3,0x35f2a82df9bc92df,0xb2d3df20812df96f,0xf2cd3df9bbd3df20,0xf4a92df7d3df6d3d,0xe82df9b792df782d,0x9bd92df912df96f2,0x01992df01781df24,0x031ac1cc3dfc92df,0xf64f0202401f92df,0x0df2120b203a6fe8,0xb12df202026bf254,0x2b30df022d3df020,0x2df20c6f20202120,0x3df020206bf02049,0x50df0120a64df43d,0x1b24d3df62124202,0x01254721212964df,0xf2b82dfeb482df04,0xfd92df02420424ab,0xfdbca2df1fb15d3d,0x4202015a2df06a2d,0xf020b2df04672df0,0xc3df212ac1df6a2d,0x0eb484df206d3dfd,0xbf92df312df992df,0x0c12dfa3f2c82dfe,0xf12024eb5a2df204,0xb7d3dfec3df2725d,0xa2df892df584df2e,0xb92df682df212df7,0xfd12dfcbf2882df4,0x027981df2eb45a2d,0x7bf40249d3df0402,0x020eb9a2df040140,0xd3df027a1df8a1df,0x0202d84df021202a,0xdf026bf02024a2df,0xdf4db2bd3df32825,0x982df430584df484,0x2df42041a2df31f2,0xf2bf2024a6a2df32,0xdf2925df5204ba2d,0x0dfeb2dbcd3df0d3,0x2eb222df45f202b4,0x2d82dfa32db202eb,0xa25df02bf2a23b2f,0x350dfdd3df1d3df2,0x20fe4dfee4df27b2,0xf20202250df55f20,0x5825df2b30df2d3d,0x2df2725df12925df,0x2020422dfc6f2059,0x919101d02070800b,0xc2df8f1df4cb2df0,0xf45c3df2c2df0405,0x2dfe30df1478522d,0xdf721489c2df218c,0xdf3c2dffb2df41c2,0xdf4c2df20c2dfe30,0xf522df7f8f09fac2,0x24e30df7c2df6c2d,0xc81dfb81dfbc2df4,0xd2df1bc1dfe30df2,0x210db3d2df5a3df2,0x213d2df010772df1,0xbdb6a3df4a3df20b,0x2dfb3f201b40df2e,0x05b6b102eb02eb72,0x03031523fa3df101,0x8d2df17c54df1213,0x4dfc64df2db94212,0x92132934313213e6,0x10b129e1df101031,0x1232ad2df129d2df,0x0bd2df8131b1235a,0x2df71f1217ce1df1,0x1482df305bd2dfcd,0x30350df080e1f120,0xdb08702040a64df4,0x29c4df0870208020,0x31f93df06b015080,0xf05b20e2df015205,0x121e2df15256b119,0xfdbf259253249302,0x0db921920909fd2d,0x53e2df122b520151,0xf1ab5e81df2e2df2,0xbb23df1ab1abb83d,0xf16b181210033dfa,0x5e2df12203dfef2d,0x4f1ab1abe6f65f19,0xf513575ff6f12511,0xb1bbf83df1bb7e2d,0x50253dfbb743df1b,0xf2df11f2df918121,0xc1f6e2df12303dff,0x515bb7e2df1bb29f,0x38bae2df51515151,0x87ce2df213512612,0x03df825b993df707,0xe2df3803dfae2df5,0xfce2df35e2df131b,0xa3df6b53232151d2,0x3df66b06b0b44dfd,0x6b910103b3df6bb9,0xdf5dfe2df184e2df,0xf003df29e2df18e2,0x2df191be2df6b344,0x07f0f2df66e2dfde,0x3ee2df822df6b85f,0x4dfacc93df1ac151,0xdf5151591ac810a0,0x5d131acc3f17fde2,0x20283f2df2126512,0x616ce2df23b814df,0x71513f2df922df21,0xfbd2df85d454df78,0xe2df5ddf1df1ee2d,0xf839f49f13f2df27,0x2df5d903df87603d,0x15df81df7f2df26f,0x8b13515130ff2df3,0x1fb594df1fb303df,0xfb81215d0874dffb,0x103df151fb6f2df1,0x1154df912915d192,0xbf2df19191218919,0x29a1dfaa1df1215d,0xdf464df1210794df,0xaf2df281312120f2,61940113]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[Jo,Jd,Je,Ja,Jc,Jb,Jh],[Jo,Jd,Jk,Jj,Jc,Jb,Km],[Jo,Jd,Jk,Jj,Jc,Jb,J2],[Xp,Jd,Je,Jk,Jj,Jc,Jb,J1],[Vz,Jd,Ja,Jc,Jb],[KV,Jd,Je,Ja,Jc,Jb,Jh],[Xr,Jd,Jk,Jj,Jc,Jb],[QA,Jd,Je,Ja,Jc,Jb],[0x333f0000333f0000,Jd,Je,Ja,Jc,Jb],[Xs,Jd,Je,Ja,Jc,Jb],[KW,Jn,Je,Ja,Jc,Jb],[KW,Jd,Je,Ja,Jc,Jb,Jh],[KW,Jd,Ja,Jg,Jc,Jb],[J7,Jn,Jd,Je,Ja,Jc,Jb],[J7,Jn,Jd,Ja,Jc,Jb],[J7,Jd,Ja,Jc,Jb],[Ju,JO,Je,Ja,Jc,Jb],[Ju,Jx,Je,Ja,Jc,Jb],[Ju,Jd,Je,Ja,Jg,Jc,Jb],[Ju,Jd,Je,Ja,Jc,Jb,JD],[Ju,Jd,Je,Ja,Jc,Jb,Jh],[Ju,Jd,Ja,Jg,Jc,Jb],[Qq,Jt,Jd,Je,Ja,Jc,Jb],[Qq,Jd,Je,Ja,Jc,Jb],[Kr,Jd,Je,Ja,Jc,Jb],[KC,Jd,Ja,Jg,Jc,Jb],[KC,Je,Ja,Jc,Jb],[KC,Ja,Jg,Jc,Jb],[Jp,KI,Je,Jk,Jj,Jc,Jb],[Jp,Jn,Je,Ja,Jc,Jb],[Jp,Jd,Jw,Je,Ja,Jb],[Jp,Jd,Je,Jk,Jj,Jb,J2],[Jp,Jd,Je,Ja,Jg,Jc,Jb],[Jp,Jd,Je,Ja,Jc,Jb,JD],[Jp,Jd,Je,Ja,Jc,Jb,Jh],[Jp,Jd,Ja,Jg,Jc,Jb],[Xz,Jd,Je,Jk,Jj,Jb],[JI,Jt,Jd,Je,Ja,Jc,Jb],[JI,Jt,Jd,Je,Ja,Jb],[JI,Jd,Je,Ja,Jc,Jb],[JI,Jd,Je,Ja,Jb],[JI,Je,Jk,Jj,Jb,JU],[K6,Jd,Je,Ja,Jc,Jb,Jh],[K6,Jd,Ja,Jg,Jc,Jb],[QN,Jd,Je,Ja,Jc,Jb,Jh],[Qk,Je,Jk,Jj,Jc,Jb],[XA,Jd,Je,Ja,Jc,Jb],[JE,Jn,Jd,Je,Ja,Jb],[JE,Jd,Je,Ja,Jc,Jb],[JE,Jd,Je,Ja,Jb],[KL,Jn,Jd,Je,Ja,Jc,Jb],[KL,Jd,Je,Ja,Jc,Jb],[XG,Jd,Je,Ja,Jc,Jb],[KH,Jd,Je,Ja,Jc,Jb],[VE,Jd,Je,Jk,Jj,Jc,Jb],[Q9,Jd,Je,Ja,Jc,Jb],[XH,Jd,Je,Jk,Jj,Jc,Jb],[JO,Jn,Jd,Je,Ja,Jc,Jb],[JO,Jn,Je,Ja,Jc,Jb],[JO,Jt,Jd,Je,Ja,Jc,Jb],[JO,Jd,Je,Kn,Ja,Jc,Jb],[JO,Jd,Je,Ja,Jc,Jb,Jh],[JO,Jd,Ja,Jg,Jc,Jb],[KI,Jx,Je,Jk,Jj,Jc,Jb],[KI,Jd,Je,Ja,Jc,Jb],[Va,Jd,Je,Ja,Jc,Jb],[0x888a888a888a888a,Jd,Je,Ja,Jc,Jb],[Vb,Jd,Ja,Jc,Jb],[XL,Jd,Je,Ja,Jc,Jb],[0xaaa0aaa000000000,Jd,Je,Ja,Jc,Jb],[Jn,Jx,Je,Ja,Jc,Jb],[Jn,Jt,Jd,Je,Ja,Jc,Jb],[Jn,Jd,Jw,Je,Ja,Jc,Jb],[Jn,Jd,JV,Je,Ja,Jc,Jb],[Jn,Jd,Je,Ki,Ja,Jc,Jb],[Jn,Jd,Je,Ja,Jg,Jc,Jb],[Jn,Jd,Je,Ja,Ko,Jc,Jb],[Jn,Jd,Je,Ja,Jc,Jb,JM],[Jn,Jd,Je,Ja,Jc,Jb,JD],[Jn,Jd,Je,Ja,Jc,Jb,Jh],[Jn,Jd,Je,Ja,KU,Jb],[Jn,Jd,Ki,Ja,Jc,Jb],[Jn,Jd,Ja,Jg,Jc,Jb],[Jn,Je,Ja,J4,Jc,Jb],[Jn,Je,Ja,Jc,Jb,JU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1217) (nx := stop_x_6) (decHints stop_P 1481 [0x4854df09302b25df,0x5f2df95f23864df9,0x591928327f2df919,0x19803df24b384b92,0xf319903df21b381b,0x3df00b6f4df7c03d,0x24142402402102e0,0x32013df4113df37f,0x4b421b213df42d0f,0xf2021413df24b512,0x3df15d0894df393d,0x125d869f2ef1df61,0x93df20b208010205,0x90879f2010102db2,0x4c3df1c3df05b020,0xf20bd4df30305b07,0x4df414d4df40d44d,0x02040b13df4020f4,0x4df2125df615df07,0x6b07070a13df70e4,0x23df10ca3df3105b,0xbe13df223df01503,0x23df04e2df310605,0x3df0023df3105b73,0x13df423dfd13df62,0xf123df0878ee0dff,0x5101582df523dffb,0xf833df733df15b17,0xf0140405e2dfa23d,0x2050101014dfe04d,0xab4df0144dfab080,0xfab0a23df12eb4df,0xab1ab1abd3f1d23d,0xab133df010233df1,0xd4df3138121ab1df,0x191844dfab12121d,0xab1f23dfab77f57f,0xdf201fb2dfab0ab1,0xd4df301a3df407e4,0xdfa44df0544df20f,0xf0ad499f67f04944,0x0ab1ab1533df233d,0xf244df982df982df,0xf2225df715df344d,0x57f0dfe23df0744d,0x433df333df533df0,0x020d40df0bb1dfab,0xdf02540df00a3df1,0x02b33df0202028f0,0xdf00b0db08070202,0x070202c33df028f0,0x3df00cf52ac4df08,0x325df815df0705d3,0x020143df70044df2,0x22df70b0707bf0df,0x43df70102343df0a,0x3df2643df443df01,0x72543df0a22df724,0x4f131231bcc1df02,0xf05b038b743df511,0x43df853df02b2c3d,0x1df06e2df943df58,0xf843df0e3df171dc,0x53df553df353dfa9,0x82dff43df07e2df0,0x3df5131351e3f31b,0x4dfbb02080203155,0x43dfbb02bb4df070,0xbb1053df0bbc9f1b,0x1dfbb453df015bb1,0xe4df311e3df910cb,0x3dfd34dfbb121210,0x015bb1bb197fa194,0xf304205150c2dfbb,0x4df30c34df201e4d,0x9fae34dff34df06d,0x43dfd43dfe43df0d,0x2dfd82df0bb1bb1f,0xdf804df0201303d8,0xf05a5fc43df02915,0xdb1dfbb753df653d,0x53df2124b1ec1df0,0xf2f9f120914df10e,0xdf18c1218c10663d,0x63df263df18c2363,0x3df763dff3f1cf20,0x63dfb22df21313b3,0xff9f18c20a94df14,0x8c2863df018ca63d,0x18c163df563df121,0xdf12ff1dff53df12,0x1b63df2f3f1cfc63,0x291df963df2c22df,0x3121c63df8b14b8b,0x020b34df3540df02,0x0320205202020202,0x50df0540dffd4df3,0xdf310bd312cf3031,0x0b10124b03030013,0x22b0a0be63df20b2,0xfc73df02b05208c0,0xe73df0d13df1183d,0x1c01dfa73df973df,0x3af01020108e2df3,0xdf01010101010101,0xf01df2af383dfb73,0xe22df1283dfd73df,0x3df09e2dff73df10,0xf30c40df3092df08,0xe13df02036b17a3d,0x3973df683dff13df,0x0df2120011df3030,0xdf202125202db2b3,0x08702020f22df111,0x51a83df0802bc4df,0xe83dfc83df515251,0x92dfd83df01ae2df,0x2f83df5114f15153,0x3131510b94df2720,0x514b54b1518a7f21,0x8b3df010170393df,0x3df7303106b31573,0xdfc83dfeb3df5b8a,0x493df00b593df3c3,0x2df693df5b3a73df,0x4df12172531430be,0x040173024df210a1,0x01c2ce2df3121315,0x201c720201cf94df,0xf0a83df5e4df4240,0xdf317d4df313d83d,0x414341893df34093,0x807f4df820312307,0xf02a15dfe83df87b,0x200b707a23df693d,0x01a93df720404af5,0x3df51960df121351,0x30a4dfd93df037c9,0xb31510983df2f1df,0x23df131b93df3720,0xf7232743dfc93dfb,0x215153232151032d,0x23071712f93df151,0xb878020281f02071,0x0101692df1a3df00,0x2cc4df0e40df0807,0x3df02b080701b5f0,0xf04df02b02020248,0xf30de2df31e0f05b,0xc0123df62020150d,0xf32124df3b73df08,0x3df039b3df06550d,0x10074df1060303f5,0x0405b2254df01570,0x50613df3106843df,0x10174df6060ee2df,0x5b3012b54df61526,0x106b3df61469d2df,0x3df5b0131ea3df6b,0x4dfc73df374df032,0xa3df6b0593df6227,0x0206b3606b360608,0xcb4dfd73df07b058,0x8a3df6b0693df402,0xea3df432df015af0,0xdf4b3df06b19cf6b,0x6c4df101206b35b3,0xe1df1012a012b020,0x274df0353010d7f4,0xf423df223df8e4df,0xdf30323e73df2e4d,0x2306b3102d30ba11,0x03f73df13b0f3583,0x3df3915b783df36b,0x2df6b0ba3df3cf94,0x05311c2df306b333,0xdb0523df409e4df2,0x30883df30a083df0,0x306b3102d40c11df,0xdf5ae4df374df030,0xf2e4df0e40df0623,0xdf354cf493df683d,0xae4df08323df0fe2,0xa3df028e4df183df,0xdf473df06b367af9,0xb15df283df07b573,0xf432df8afaa3df02,0xeb1df6bbb3dfab3d,0xf091910b5b373df0,0x02383dfba1dffb3d,0xcb3df05b00f2df31,348383]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[Js,Jd,Je,Ja,Jc,Jb],[Js,Je,Ja,Jc,Jb],[XN,Jd,Je,Ja,Jc,Jb],[XP,Jd,Je,Ja,Jc,Jb],[J9,Jd,Je,Ja,Jc,Jb],[J0,Jd,Je,Ja,Jc,Jb],[Jm,Jd,Je,Ja,Jc,Jb],[Jm,Jd,Ja,Jg,Jc,Jb],[Jm,Je,Ja,Jc,Jb],[Jm,Ja,Jg,Jc,Jb],[XT,Jd,Je,Ja,Jc,Jb],[Jx,Jt,Jd,Je,Ja,Jc,Jb],[Jx,Jd,Je,Jy,Ja,Jb],[Jx,Jd,Je,Ja,Jg,Jc,Jb],[Jx,Jd,Je,Ja,Jc,Jb,JD],[Jx,Jd,Je,Ja,Jc,Jb,Jh],[Jx,Jd,Ja,Jg,Jc,Jb],[Jx,Je,Ja,Jc,Jb,JU],[Vg,Jd,Je,Ja,Jc,Jb],[Jt,Jd,Qs,Je,Ja,Jc,Jb],[Jt,Jd,Jw,Je,Ja,Jc,Jb],[Jt,Jd,Je,Jk,Jj,Jc,Km],[Jt,Jd,Je,Jk,Jj,Jc,J2],[Jt,Jd,Je,Jy,Ja,Jc,Jb],[Jt,Jd,Je,Ja,J3,Jc,Jb],[Jt,Jd,Je,Ja,Jc,Jb,Jh],[Jt,Jd,Je,Ja,Jc,JD],[Jt,Jd,Je,Ja,Jc,Jh],[Jt,Jd,Je,Ja,QY,Jb],[Jt,Jd,Ja,Jg,Jc,Jb],[Jt,Je,Ja,Jc,Jb,JU],[KS,Jd,Je,Ja,Jc,Jb],[VH,Jd,Je,Ja,Jc,Jb],[XV,Jd,Je,Ja,Jc,Jb],[VI,Jd,Je,Jk,Jj,Jc,Jb],[Kt,Jd,JV,Jk,Jj,Jc,Jb],[Kt,Jd,Je,Ja,Jc,Jb],[Kt,Je,Jk,Jj,Jc,Jb,JU],[JG,Jd,Je,Ja,Jc,Jb],[JG,Jd,Je,Ja,Jc,Jb,Jh],[Jd,QP,Je,Ja,Jc,Jb],[Jd,VK,Je,Jk,Jj,Jc,Jb],[Jd,XY,Je,Ja,Jc,Jb],[Jd,KM,Je,Ja,Jc],[Jd,KM,Je,Ja,Jc,Jb],[Jd,0xbbb0bbb0bbb0bbb0,Je,Ja,Jc,Jb],[Jd,X0,Je,Ja,Jc,Jb],[Jd,Qm,Je,Ja,Jc],[Jd,Qm,Je,Ja,Jc,Jb],[Jd,Qs,Je,Ja,Jc,Jb,Jh],[Jd,Qs,Ja,Jg,Jc,Jb],[Jd,0xccc0ccc0fff0fff0,Je,Ja,Jc,Jb],[Jd,0xccc0fff0ccc0fff0,Je,Ja,Jc,Jb],[Jd,Jw,Je,Jy,Ja,Jb],[Jd,Jw,Je,Kn,Ja,Jc,Jb],[Jd,Jw,Je,Ja,Jc,Jb,Jh],[Jd,Jw,Ja,Jg,Jc,Jb],[Jd,X2,Je,Jk,Jj,Jc,Jb],[Jd,Vi,Je,Ja,Jc,Jb],[Jd,JV,Je,Ja,Jc,Jb,Jh],[Jd,JV,Kh,Jk,Jj,Jb],[Jd,JV,Ja,Jg,Jc,Jb],[Jd,JV,Ja,Jc,Jb,JD],[Jd,KO,Ja,Jc,Jb],[Jd,Qt,Ja,Jc,Jb],[Jd,X4,Je,Jk,Jj,Jc,Jb],[Jd,QS,Je,Ja,Jc,Jb,Jh],[Jd,Je,X8,Ja,Jc,Jb],[Jd,Je,0xcccf0000cccf0000,Ja,Jc,Jb],[Jd,Je,VP,Ja,Jc,Jb],[Jd,Je,0xddd0ddd0ddd0ddd0,Ja,Jc,Jb],[Jd,Je,Kh,Jk,Jj,Jb,Vr],[Jd,Je,Kh,Ja,Jc,Jb],[Jd,Je,Kh,Ja,Jb],[Jd,Je,Ya,Ja,Jc,Jb],[Jd,Je,0xeee0eee0eee0eee0,Ja,Jc,Jb],[Jd,Je,Yd,Ja,Jc,Jb],[Jd,Je,Ye,Jk,Jj,Jc,Jb],[Jd,Je,Vl,Ja,Jc,Jb],[Jd,Je,K2,Ja,Jc,Jb,Jh],[Jd,Je,Jk,Jj,Jc,Jb,Vr],[Jd,Je,Jk,Jj,Jc,J1,JD],[Jd,Je,0xfff0000000000000,Ja,Jc,Jb],[Jd,Je,Jy,Ja,Jg,Jc,Jb],[Jd,Je,Jy,Ja,Jc,Jb,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1217) (nx := stop_x_6) (decHints stop_P 1469 [0xc3df0162132b25df,0x773df01301d37bff,0xdf02793df320b301,0x2df9d3df7a3df913,0xf09bcc3dfc23df00,0x02e7fad3df32a43d,0x2060532df61d3df2,0xfc13df193df23230,0x23df61f8d3df7a3d,0xdf2873df9b3a3dfc,0xdd3df3d3dfe7fad3,0xb4d3df732df632df,0xf2c72df9b5d3df29,0x1d1df9b391dfbd3d,0x2321df020db08070,0xf01010e40df01020,0xdf0e40df080701aa,0x50e3df521df02dc4,0x2d1df01f2df1e3df,0x12673df12b121081,0x3df621df102dff2f,0x71e92df302f2df5e,0xc4df3210184f3df0,0xdf0a13df707223fe,0x3df202dfcf3df8a3,0x2b43df0cb1f3dfd2,0xa32df72bafef3df3,0x5f3df0232303f3df,0xe3df080f1df7f4df,0x273dff63dfae3df6,0x1f13fc15df7f3df2,0x02df204dfaa3df09,0xf0143df702e23df3,0xdf02c43df0cb2f3d,0xf72921df721df504,0xf3df728f3df0a32d,0xdfa13df73d1df026,0xfd23df5bbf3df8a3,0xf3df2073dfcb7e3d,0xf9f3dfb32df754fd,0xf3df2d72dfcbaf3d,0x3df4d1dfcb491dff,0x23df1f1df104dfaa,0xdfcb8e3df143df7e,0x2df702f404df2173,0xf2e72dfcb004dfb3,0x2304df7591df604d,0xd206a4df15d1dfcb,0x301020518c21202d,0x00b105030b31015c,0xc15450ac801caf01,0x7f11f3dfac01010a,0x4df0105ac1ac1acf,0x3135ac13591ac3b0,0xc2df3051ac1ac18f,0x8f3013013023b0f3,0x03030ac310904df2,0x3dfd33df425df013,0xcf2f3dfa1f0202ae,0xfacd04dfc04df055,0xb02055c05020fb1d,0xf64df602102d5f02,0x24df20b50df61012,0x04012474df126012,0x324df210d14df615,0x52314df513f2df21,0xb31521024df24b31,0x4dfdaf8b1324df24,0xf10b102025a4dfb1,0x1872df052daf412d,0x51df21020424df30,0xf663df29a4df0208,0xdfe32df20303763d,0x0dfc14df0b101c14,0x863df2db2042a054,0x042df238f30963df,0x2131323b20310320,0x4c2df2151242df20,0xc14df02a50df38f3,0xdf363df524df0202,0x624df20303023463,0x0314df342dfc32df,0x3e14df2023514df2,0xdd8c209a4df25c20,0x524df28c442df202,0x525df9f4df2c50df,0xfa63df27b2c33df0,0x202b50df2020b63d,0x0b2c63df120624df,0x0200b542df2e63df,0x8cdd7f1df1010b2a,0x8c724dfeaf402df1,0xd020201010a2df30,0x10104f2df3648f01,0x121212e53df12b12,0xdf31313f50df1562,0x3c24df3c12651b24,0xf1df3aa4dfd24df0,0x3718321510a33df8,0x0dff23df131ba3df,0x2df7fafe24df3195,0xb53232151c24df84,0x31d6d3e24df54b34,0x0df034df01623261,0x02b434df013023d4,0xc53df1a53df953df,0xf893df60c40df323,0x4dfdcf734df0b13d,0xf5f834df3d43df90,0x942df534df134df6,0x05f2df36fd2df060,0x04230234df1a2df3,0xd53dfb53df3db304,0xdfe43df340a540df,0xf634df6d934dfa31,0x2df30113df36a42d,0xdf20b20b0334df1a,0xcb42df2dd28c0ca4,0x14f51a021c34df28,0x71df1d34df5114f5,0x2771df0b05010206,0xdf1644df010544df,0x0f42df1744df2823,0x2db771df20b20b05,0x52df2923df122b20,0x08701020544df200,0x80102080802fc4df,0xdf81010c44df20b0,0x1010da4df20b0e44,0xdf01020d44df2082,0x3df7070204230450,0x80707082d15df081,0x0802b02020720db0,0x74df17105720d4df,0x354dfb74dfc74df9,0xf01b04040156f2df,0x020201c7201c3b4d,0x14dff43dfdb03032,0xdf41423241460bf3,0xf2df40713df419d4,0xb080db1414247417,0x2053df7b70cd2df1,0x2e15df87087b58f0,0x72b72040354df7b8,0xdf8b11b517b554df,0x5d175d204b4df654,0x43021691df854df2,0x492e2df041461bf2,0x14254142132513df,0xfad2df20c54df212,0xf3df3f3df214ea3d,0xe2df2020e05df219,0x13132d54df121513,0x413dff05dfc24df2,0x4df01716c2df2151,0xdff54df08786cf41,0xf8cb3df0b01013a2,0x14a2df364df0015d,0xdf24b64b54b16510,0x41df514df3093464,0x4df4942329041463,0xf52540c541424156,0x020201525250fb4d,0x41df206d2df20201,0x40125202db252df5,0x021d4df017807120,0x1751d64df21b2131,0x122d4df100c4df17,0xa3df5152c64df015,0xdf7641df12602dff,0xdfb64df1c54df352,0xdfe64df2d64df7d2,0x212101c4df121891,0x3d4df02078070b5b,0xf215121010205702,0xc4df452df20b474d,0x9040574df2010102,0x4df9e71df574df20,0xf21b1310207d3067,0xf513135128b12d4d,0x1020128171a10e4d,0xb1fb80fb0af3dffb,0xf05fb1fb1354df0f,0x01d74df07b12db4d,0x12100c1dffba74df,0xffb1212315fb1fb8,0x0f7c2dffb0195d2d,1773339]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[Jd,Je,Jy,Ja,Jc,Jb,Kj],[Jd,Je,Jy,Ja,Jc,Jb,Jh],[Jd,Je,JA,Ja,Jc,Jb],[Jd,Je,JA,Ja,Jb],[Jd,Je,Kn,Ja,Jc,Jb,Jh],[Jd,Je,Kn,Ja,Jc,Jh],[Jd,Je,Kn,Jc,Jb,Jh],[Jd,Je,QE,Ja,Jc,Jb],[Jd,Je,0xfff0fff033303330,Ja,Jc,Jb],[Jd,Je,JS,Ja,Jc,Jb],[Jd,Je,QF,Ja,Jc,Jb],[Jd,Je,Yj,Ja,Jc,Jb],[Jd,Je,Ja,JC,Jc,Jb],[Jd,Je,Ja,Yk,Jc,Jb],[Jd,Je,Ja,J6,Jc,Jb],[Jd,Je,Ja,0xfff0ffff00000000,Jc,Jb],[Jd,Je,Ja,0xfff2fff2fff2fff2,Jc,Jb],[Jd,Je,Ja,Ku,Jc,Jb],[Jd,Je,Ja,0xfff3fff0fff3fff0,Jc,Jb],[Jd,Je,Ja,JJ,Jc,Jb],[Jd,Je,Ja,Jz,Jc,Jb],[Jd,Je,Ja,0xfff4fff4fff4fff4,Jc,Jb],[Jd,Je,Ja,0xfff50000fff50000,Jc,Jb],[Jd,Je,Ja,0xfff5fff0fff5fff0,Jc,Jb],[Jd,Je,Ja,0xfff5fff500000000,Jc,Jb],[Jd,Je,Ja,0xfff5fff5fff0fff0,Jc,Jb],[Jd,Je,Ja,JR,Jc,Jb],[Jd,Je,Ja,Kd,Jc,Jb],[Jd,Je,Ja,Kd,Jb],[Jd,Je,Ja,Qv,Jc,Jb],[Jd,Je,Ja,VW,Jc,Jb],[Jd,Je,Ja,J3,Jc,Jb],[Jd,Je,Ja,J4,Jg,Jc,Jb],[Jd,Je,Ja,J4,Jc,Jb,JD],[Jd,Je,Ja,J4,Jc,Jb,Jh],[Jd,Je,Ja,Jq,Jc,Jb],[Jd,Je,Ja,Jq,Jb],[Jd,Je,Ja,JP,Jc,Jb],[Jd,Je,Ja,Jr,Jc,Jb],[Jd,Je,Ja,Kx,Jc,Jb],[Jd,Je,Ja,Jg,Jc,Jb,JU],[Jd,Je,Ja,Jg,Jc,Jb,Jh],[Jd,Je,Ja,Ko,Jc,Q0,Jb],[Jd,Je,Ja,Ko,Jc,Jb,Jh],[Jd,Je,Ja,0xffff0000000f0000,Jc,Jb],[Jd,Je,Ja,YB,Jc,Jb],[Jd,Je,Ja,Kp,Jc,Jb],[Jd,Je,Ja,YD,Jc,Jb],[Jd,Je,Ja,YE,Jc,Jb],[Jd,Je,Ja,KT,Jc,Jb],[Jd,Je,Ja,KT,Jc,Jb,Jh],[Jd,Je,Ja,Jc,Q0,Jb],[Jd,Je,Ja,Jc,Jb,V1],[Jd,Je,Ja,Jc,Jb,JK],[Jd,Je,Ja,Jc,Jb,YI],[Jd,Je,Ja,Jc,Jb,YJ],[Jd,Je,Ja,Jc,Jb,V2],[Jd,Je,Ja,Jc,Jb,YK],[Jd,Je,Ja,Jc,Jb,KA],[Jd,Je,Ja,Jc,Jb,JL],[Jd,Je,Ja,Jc,Jb,J1],[Jd,Je,Ja,Jc,Jb,Km],[Jd,Je,Ja,Jc,Jb,JM],[Jd,Je,Ja,Jc,Jb,YM],[Jd,Je,Ja,Jc,Jb,JU,JD],[Jd,Je,Ja,Jc,Jb,JU,Jh],[Jd,Je,Ja,Jc,Jb,Vq],[Jd,Je,Ja,Jc,Jb,J2],[Jd,Je,Ja,Jc,Jb,JD,Jh],[Jd,Je,Ja,Jc,Jb,Kj],[Jd,Je,Ja,Jc,Jb,Jh,YO],[Jd,Je,Ja,Jc,Jb,Jh,V4],[Jd,Je,Ja,Jc,KA],[Jd,Je,Ja,Jc,JL],[Jd,Qu,Ja,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1217) (nx := stop_x_6) (decHints stop_P 1565 [0x972df405df1b25df,0x1023d2df3d2df010,0x72df04505df02010,0x1fb14de4dfd74dfa,0x2df04d2dfeb230fb,0x10146d1df6a2df6a,0x1eb1eb201ebee4df,0xb3df121eb2484df0,0xe4df2a41df12ecf0,0xeb384df12552df1f,0x0991df584df21eb1,0x52df0472dfd05df2,0x2dc2dfec2df04027,0x202cc2dffc2df040,0x20a0d2df1d2df230,0xf2df684df1080170,0x0872784df0202b08,0xdf08010702020208,0x2dfb71df884df954,0x1702984df0200b9f,0xf0af2dfb84df5080,0x7807c84df020c40d,0x094f84df021c8020,0x3dffcfdb3df7b3df,0xd3dfb30dffc3df63,0xf614df633df02408,0x41852df0f4df407b,0xcd1d949490424142,0xdf4d91df03e4df40,0xf0084df1f74dfe74,0x0bda1df0142b6e1d,0xdf27d1df0194df24,0x7c3df6c3df2141b3,0xf121512728210b20,0xf8c3df0122b2284d,0xf4bc3dfac3df9c3d,0xdfeb0b933df07f1d,0x4df468f0714df153,0x191241241952df1f,0x4e4df40eb774df19,0xb40df384dfeb3bf0,0x181710eb020eb0eb,0x4df1a1df12120407,0xf01525403df1fc3f,0x75151518a2df494d,0x1df52fc204057585,0x2802df12b3df282a,0x28451df215f1df20,0x94df215120272828,0xb3df993df7215156,0xe3df2e3df033df43,0xdf0e33df2f1df403,0x14df2253df5bfa04,0xf7551df7cf794df8,0x454df78e52dfe52d,0x4245bf874dfc71df,0x45bf1394df2a91df,0xf5bf20a91dfdb421,0xd4df087080708d1d,0x2b01025d4df01024,0x026d4df091910120,0x020db02020120202,0xbfeb3df8b3df0904,0xf3df74f3df733df4,0xfa14df733df0240b,0x77f4df7f4df8751d,0x05e4df4051503df8,0x94dfc94df14f91df,0x2e94df12b7e1df0d,0x4a1df3a1df7d4df4,0xb010121020501012,0xf4df2a4df1fb3df0,0x2df3a4df50f52df8,0x1019a2df4a4df0bf,0x200b05425df052b0,0xdf062df20b5a1df0,0x42107a4df2020d40,0x34dff02df9b3df02,0x1df0201d40150df0,0xdf4525df9f4df285,0x4202042142142162,0x0db4214011a4df20,0x841cf3df49d1df02,0xf020804091919210,0xf0ea1df1207b2a4d,0x9191911c1df4ba4d,0x1df3121b0f3a4df1,0x4df401218a4df9fa,0xa4df040625df4073,0xb1df307a4df20db4,0x17b101d30d40df40,0xdf017b17b717b77b,0x1217b28d4df12fa4,0x51df12a02df4b3df,0x1d54df77b262df79,0xdf0b4df217bea4df,0xf14101211b4dfb91,0xdfde3dfce3dfbe3d,0xb043df0ce1df4ee3,0xdf1d14df353df7b0,0x603df8087b87ba51,0x4040c74df974df7b,0x22b4df7b7ea4df1b,0x5b1df4b1df9d4df4,0xdf5b3dfa93df27b2,0xf20133dfb02dfba4,0x453dfccb04dfae1d,0x028554df27362df2,0xdf2f72dfcca74df2,0x3df8d2df821205b4,0x40f3dffe3df1416b,0xdf8c51df1219e1df,0xf1e2df87e05dfe05,0x12c91df42151f05d,0x21520c91dfdb4215,0x208020120ef3df20,0x402029b4df020101,0x20ff3df23233df42,0x4134dfe51df343df,0x428428420172df40,0xb4dffa4df42d74df,0x842c1df5b4df2db0,0x210a101210412132,0xa562df20234dfa2a,0x210db02010a03202,0x5df0c3df12821521,0xdfa015c107c4df11,0xc0205015c10b1aa2,0x0f108c4df1717105,0x15df1b0f1b0f2a2b,0xb1ba2dfa01db1db2,0xfae14df30a31db1d,0x4662df315df0334d,0xfa04db213dfa142a,0x4df01013db30ba2d,0xa203e1df4214df11,0x2121762df415df92,0xdf3a54df0db2a2db,0x101d070208010cf2,0xf161dff14df31313,0x515df80f2f30824d,0xf32151703df703df,0xc2df031b2df2ad4d,0x2df3105151215179,0x17212107020801df,0x1f20261df2021212,0x2020db2040a62df8,0xf0b2525257252501,0xd4df30615df81c3d,0x04d4df302b2df20b,0x0101015b2df6b2df,0xfab4df1e04df0b01,0xd4df310b62df715d,0xf123203dfef2df1d,0x2df0fd4df302a03d,0xda2df0db33b2dfda,0x2c3df0b010101012,0xc62df915dfbb4df1,0x3dfff2df0e4df310,0xdf302c03df123130,0xf304b2dfea2df1e4,0xc8b2df9b2df06d4d,0x833df1313c3df315,0xf8217361df024df3,0x51803df803dfa15d,0x7d4df30a84df2321,0x5151aab2dfbb2df0,0xf3853dff04df0303,0x30150df461df124d,0x2dfb15dfcb4df01d,0xe2df254dfd62df15,0x64df003df3b54df0,0xf0302d03df132312,0x1a2fa2df0db3fa2d,0x4df3131075850130,0x91b84df2813120e2,0xf3032813bac2dfa0,0xdf02364df040834d,0xdfc84df020231e03,0x0c40df3a50dfacb2,0x61df224df30131d3,0xdf80be1f30a24df5,0x101a2db302090d15,0xdf3553dfb0f13135,0xf30b24df661df324,0xdf903dfe15df8071,0xdf232b74dfb0f903,0xeb2df09d4df30e84,0x92832931b0fdb2df,0x21328abc2dff84df,0x4df761df424df301,0x15dfdb4df13da0f2,0x31103df310e62dff,0xb2df0db02f03df12,0x4df40db20b2dfdb0,0x40313df664df4093,0xdf3db4c4df0cb2df,0xd63dfa34df31d0b1,0xfabc2df42564df94,0x0b5b2c1df3db5c4d,0xd4df0125df84c3df,0x14df0b01017b2dfc,0x72df225dfeb4df10,0xdf0b03dfed4df500,0x020701013b2dffd4,0x026e4df0787a61df,709087]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[Jd,X9,Ja,Jc,Jb],[Jd,Ki,Ja,Jc,Jb],[Jd,Jy,Ja,QT,Jc,Jb],[Jd,Jy,Ja,Jg,Jc,Jb],[Jd,Kn,Ja,QW,Jc,Jb],[Jd,Kn,Ja,Jg,Jc,Jb],[Jd,Ja,J4,Jg,Jc,Jb],[Jd,Ja,Jq,Jg,Jc,Jb],[Jd,Ja,Jq,Jg,Jb],[Jd,Ja,QT,Jc,Jb],[Jd,Ja,Jr,Jg,Jc,Jb],[Jd,Ja,QW,Jc,Jb],[Jd,Ja,Jg,Ko,Jc,Jb],[Jd,Ja,Jg,Jc,Jb,JU],[Jd,Ja,Jg,Jc,Jb,Jh],[KN,Je,Ja,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1217) (nx := stop_x_6) (decHints stop_P 298 [0xe4df07870b7b25df,0x87b61df020701027,0x81bd1df029e4df07,0x04df010102405df0,0x12f15df0fcb72df0,0x4dfbe4dfde4df07b,0x2cd1df03c1dffbce,0x20572df202020208,0x25df05204df02020,0x07b8f4df027f4df6,0xf4dfaf4df1b1df02,0xf1b0ae3df10bcf4b,0x3dfc04df7b70ee1d,0xdf1817bd61df1265,0x005df0082df7bbe4,0x3b1df1025df1b202,0xd1df7b2df4df77b2,0x012dfaf4dfab3dfe,0xfff4df9e3df333df,0x105df27f33dfde1d,0xbcf4dfbe4dfe61df,0x5df2262df7512df7,0xf305df27b0a1df20,0xdf02107ef4df2b1d,0xf7b72505df087f61,0xdf112dfbf4dfbb3d,0x6f3dfbe1df202433,0x53dfccd04df304df,0xdf362df20e05df27,0x605df2182dfccce4,0xf4dfdf4dffe1df20,0xdf087171df02070e,0xf1020e1df0272d05,0x20415df2fc205e1d,0x0502504df027b27b,0x05dfb05df02105df,0x625df0c50df0702c,0x2604df8f3df533df,0x8cf0624df2543df0,0x4534df634df571df,0xf0172df450df400d,0x05df202282dfde4d,0x5df28e1df0205df0,0x842e05df45c1df60,0x15df315df2e1df02,0xf1a25df200b08d42,0x102825df0210272d,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 534 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[Qx,Jf,Jd,Je,Jk,Jj,Jc,Jb],[KF,Jf,Jd,Je,Jk,Jj,Jc,Jb],[Ke,Jf,Jd,Je,Jk,Jj,Jc,Jb],[Ke,Jd,Je,Jk,Jj,Jc,Jb],[Jf,Kf,Jd,Je,Jk,Jj,Jc,Jb],[Jf,Jv,Jd,Je,Jk,Jj,Jc,Jb],[Jf,KJ,Jd,Je,Jk,Jj,Jc,Jb],[Jf,Kl,Jd,Je,Jk,Jj,Jc,Jb],[Jf,Jo,Jd,Je,Jk,Jj,Jc],[Jf,Jo,Jd,Je,Jk,Jj,Jc,Jb],[Jf,Jp,Je,Jk,Jj,Jc,Jb],[Jf,K6,Je,Jk,Jj,Jc,Jb],[Jf,JO,Jd,Je,Jk,Jj,Jc,Jb],[Jf,Jx,Jd,Je,Jk,Jj,Jc,Jb],[Jf,Jx,Je,Jk,Jj,Jc,Jb],[Jf,Jt,Jd,Je,Jk,Jj,Jc,Jb],[Jf,Jt,Je,Jk,Jj,Jc,Jb],[Jf,Jd,Jw,Je,Jk,Jj,Jc,Jb],[Jf,Jd,JV,Je,Jk,Jj,Jc,Jb],[Jf,Jd,KP,Je,Jk,Jj,Jc,Jb],[Jf,Jd,Je,K8,Jk,Jj,Jc,Jb],[Jf,Jd,Je,Jk,Jj,Ko,Jc,Jb],[Jf,Jd,Je,Jk,Jj,Kp,Jc,Jb],[Jf,Jd,Je,Jk,Jj,Jc,Jb,JD],[Jf,Jd,Je,Jk,Jj,Jc,JD],[Jf,Jd,Je,Ja,Jc,Jb],[Kf,Jo,Jd,Jk,Jj,Jc,Jb],[Kf,Jd,Je,Ja,Jc,Jb],[Q1,Jd,Je,Jk,Jj,Jc,Jb],[JB,Jd,Je,Ja,Jc,Jb],[Jv,Jo,Jd,Je,Jk,Jj,Jc,Jb],[Jv,Jp,Jd,Je,Jk,Jj,Jb],[Jv,Jt,Jd,Je,Jk,Jj,Jc,Jb],[Jv,Jd,Je,Jk,Jj,Ko,Jb],[Jv,Jd,Je,Jk,Jj,Jc,Jb,JD],[Jv,Jd,Je,Ja,Jc,Jb],[Q2,Jd,Je,Jk,Jj,Jc,Jb],[JH,Jd,Je,Ja,Jc,Jb],[Ji,Jd,Je,Ja,Jc,Jb],[Ji,Jd,Ja,Jc,Jb],[JW,Jd,Je,Ja,Jc,Jb],[Jl,Jd,Je,Ja,Jc,Jb],[KJ,Jd,JV,Jk,Jj,Jc,Jb],[KJ,Jd,Je,Ja,Jc,Jb],[QI,Jd,Je,Jk,Jj,Jc,Jb],[Qi,Jd,Je,Jk,Jj,Jc,Jb],[QJ,Jd,Je,Ja,Jc,Jb],[Kl,Jd,JV,Jk,Jj,Jc,Jb],[Kl,Jd,Je,Ja,Jc,Jb],[QK,Jd,Je,Jk,Jj,Jc,Jb],[Jo,Jp,Jd,Je,Jk,Jj,Jc,Jb],[Jo,JO,Jd,Jk,Jj,Jc,Jb],[Jo,Jx,Jd,Je,Jk,Jj,Jc,Jb],[Jo,Jt,Jd,Je,Jk,Jj,Jc],[Jo,Jd,Jw,Jk,Jj,Jc,Jb],[Jo,Jd,Je,Jk,Jj,Jc,Jb,JU],[Jo,Jd,Je,Ja,Jc,Jb],[Vz,Jd,Jk,Jj,Jc,Jb],[QA,Jd,Je,Jk,Jj,Jc,Jb],[KW,Jd,Je,Ja,Jc,Jb],[Ju,Jd,Je,Ja,Jc,Jb],[Jp,Jd,Jw,Je,Jk,Jj,Jb],[Jp,Jd,Je,Jk,Jj,Jc,Jb,JD],[Jp,Jd,Je,Ja,Jc,Jb],[JI,Jt,Jd,Je,Jk,Jj,Jc,Jb],[JI,Jt,Jd,Je,Jk,Jj,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 534) (nx := stop_x_7) (decHints stop_P 1532 [0xf12ec284f61082df,0x1f366c34ba6d628b,0xd351a3d1e4f35126,0xb608b90f1510d51c,0x130f8b131a8d1ec8,0x8b14d8b18b108b1a,0xf21a6c54b0ba1212,0x2b31a0ec271f31d1,0x131216f1a90f10b1,0xc21212128b126f8b,0x316c3121a16d4f1e,0xc512125121252e2f,0x0dfcd6c251f2f216,0xf6c06c151740dfd5,0x5154f6c740dfd50d,0x740dfd50df03f02f,0xf740dfd50df91f6c,0x5124b8325d50df12,0x23f3102d50df3021,0xc33f740df4b1213f,0xdf98f740dfd1f4b6,0xa8fa56f0b2152d50,0x20bec0b8decbc0b5,0x3fa1fa1e0fecbc0b,0xcbc0b60fbc0b03f1,0x0a8a1dfb8f4b16fe,0x312074f20b263f4b,0x43fe4f350b517327,0x8b142f5154f35121,0x5160b05a08b10610,0xec050df621ec80f0,0x0df2010210b3152f,0xf23ff0f31050df34,0xf62f050df340df02,0x61034ba050df340d,0xb20ba34b70f12ec2,0xf4b0ba4b0b272f30,0x124b01f24b232f22,0xf15176120f902df6,0x5164f2192f3512e0,0xdf651a4f5191f33f,0xb64b6c51254b8112,0xb51256d6121b4f24,0x5182f5166f3516c0,0xba8f615124b573d6,0xf266c310124b6c64,0xa14ba2a2a02126c4,0xec21ec108b1a1a2f,0x32a111fa1a152fa3,0xb84f32a80b28a4b8,0xff4f34b6c2a40df0,0xa40df66f6c2aa40d,0x6ca1ff0f5180b6ca,0xf6c060dfa40df6c0,0x40df76f060dfa40d,0x0df01f72fa060dfa,0x882f61f7c4f80d23,0x40f132dfc8f7dd0f,0x4d30fe22df9bf50f,0xf42f0b352df11f5c,0x0f46f24f53fb1fe2,0x1f72f60f0b5c62f8,0x34f15fd8f94f74f0,0x4ff2f5ca4f88ff1f,0x12f98f71f76ff4fb,0xf05f93f83f81f73f,0xf226fa2f44f36fe1,0xf4b513c4b828181d,0xf1df80b82135f2d1,0xdf82bd22df232df1,0x71f1225f96f17252,0x6fa6f215135fe8f8,0xbc0b201bc70b5158,0x00b00b7d027abf27,0x2df7d2fe6f80f1df,0xf02df8dbf19f70f6,0x02bbbf0760df65f0,0xdfc2fc1f152df02b,0xe1f09fb2f0f8f360,0xfb3f21fa3f85f75f,0x5fc6f86f29fd6f55,0x45fb6f31fc2fc1f6,0x4b1524b815cbff6f,0xdd1295f8b4b14b8b,0x7f2b12b16f1212b1,0x4b12b2128b102b13,0x4b8b2b1c0f269f31,0x0df8a4b8323d3f21,0x40df1a157f2121f4,0x8fe1df10b10b4d1f,0x2df89fbbf1817171,0xbd3fc22dffbfbd33,0x69f37f2b39febf12,0x27f49f77f47f26f1,0xee0df2b79f95f57f,0x08b1d3f59fcbf67f,0xa4b99f8b18b121ec,0x08bf0df460dff3f0,0xb02ba9f00b800cf7,0x2dfe3fb9fb32df02,0xf9fd32df50f00f95,0xf0af01cf0bf3fd9f,0xc9f87ff01df1af24,0x5f2af2cfa5f901df,0xfc01df97f3afe9f2,0x82b875d1df80b839,0xf832dfa52df632df,0x87f1c11dfb7f521d,0xc7fd5fc5f834f8af,0xf151d7f28f5af8fc,0x5154afa3faaf321d,0xfd5fc5fe11dfe7f8,0xdf08f8baffc8860d,0xf6afc9fcaf4cf921,0xf18f9afa11dffc7a,0x1dfa7f621df3cff1,0x9ff7fb5f21f5cf72,0x3d1df10b00ba9f04,0x48f158f2b8071708,0x1432df0bd1b52df0,0xf81f10bfa31df2b0,0xf6cf10a7f041df1b,0xfaff31df02b58ff5,0x851dfb41dfe3f22b,0xf741df0b2f72df0b,0x821d1df0d1df841d,0xdf7cf451df827272,0x2b551dfeb48f2360,0x22df051dff41dfeb,0x60df151df2822df7,0x41df241df2541df7,0xdf341df97f251df6,0xa41df2441dfeb941,0xdfc41df44f36f68f,0xebd41dfb5f4af751,0x51df2fafebe41df2,0xfb6f31f7cf451df1,0x17c02df5159feb45,0x532df782e51df512,0x2df812df72b612df,0xf70ba12dfc52df91,0xf7e2f0b2d9f1d51d,0xf51df2151e51dfb7,0x1210b1252c215b2f,0x1752c54b061df518,0x1df81161df820f12,0xdfdb1df70b752c26,0x2df412df72b78860,0x7f788f020512dfd5,0x515127f02461df0c,0xb1df70b72861df57,0x2df78402df732dfc,0xa5f1761df312dfe5,0x61df72b5af7f2f12,0xb12b55f961df22b8,0x4ba61df518122b58,0x114f1b1df114f28b,0x215114f791df114f,0x12771df671df5181,0x114fc61df503f13f,0xc70787151d61df8b,0x51c71dfe61df8713,0x071df8754ff61df3,0xdf3960df15153187,0x158b1960df851ab1,0x5135960df02f23f5,0x4b6c24b0282271df,0x4b371df24b5f61df,0x850df82c754b8cf2,0x1df850df8161df2c,0x791f33f5371df2c6,0x7571df8d71df2c3c,0x12df1254b1850df8,0x2519cf24b8135121,0x32dfbb1df70b76c1,0xf8a02df72b302df9,0xf971df171df7071d,0xdf5d271dfb61dfe9,0x12f98f9cf8cf2d61,0x71df35f571dfd7f7,0xdc6fb71df2f5f5d8,0x71dfbc0b3c0b95f5,0x3b1df4b02101bc7f,0x81df22c64f4b5152,0xa32df87850df84b2,0xdfef1df0b2bdf1df,0x1df002dfd62dff52,0x781df8581df0b7ff,0x70b0101241dfacf0,0xf0beb1df80b072df,0xfaf1df0b2b0b460d,0xf1dfccfe62df062d,0x6fc81df1cfb81dfb,0x06af091dfd81df14,0x81df0b61dfe81df5,0x5e0f175101341dff,0xc61df12b41fa91df,0x22df3512b1991df5,0xa19f1df14f121211,0xc91df8b114f51a1f,0x32df0b80b70b5151,0xf162df0b2b4d1dfc,0x60f0b2b891df8f1d,0xb0a11df3bfb91df1,0x61dfc91df5991df2,0xdfd91df0a31df2bd,0xb22f121037f2b441,0x4b0a1df214b1c0f8,0x50df32f70f21c0f2,0xdfdd4bdd4b8b1dde,12432830881]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[JI,Jd,Je,Jk,Jj,Jc,Jb],[JI,Jd,Je,Jk,Jj,Jb],[K6,Jd,Je,Ja,Jc,Jb],[XA,Jd,Je,Jk,Jj,Jc,Jb],[KH,Jd,Je,Jk,Jj,Jc,Jb],[Q9,Jd,Je,Jk,Jj,Jc,Jb],[JO,Jt,Jd,Je,Jk,Jj,Jc,Jb],[JO,Jd,Je,Ja,Jc,Jb],[KI,Jd,Je,Jk,Jj,Jc,Jb],[Va,Jd,Je,Jk,Jj,Jc,Jb],[Jn,Jd,Je,Ja,Jc,Jb],[XT,Jd,Je,Jk,Jj,Jc,Jb],[Jx,Jt,Jd,Je,Jk,Jj,Jc,Jb],[Jx,Jd,Je,Jk,Jj,Jc,Jb,JD],[Jx,Jd,Je,Ja,Jc,Jb],[Jx,Je,Jk,Jj,Jc,Jb,JU],[Vg,Jd,Je,Jk,Jj,Jc,Jb],[Jt,Jd,Jw,Je,Jk,Jj,Jc,Jb],[Jt,Jd,Je,Jk,Jj,Jc,JD],[Jt,Jd,Je,Jk,Jj,QY,Jb],[Jt,Jd,Je,Ja,Jc,Jb],[Jt,Je,Jk,Jj,Jc,Jb,JU],[KS,Jd,Je,Jk,Jj,Jc,Jb],[XV,Jd,Je,Jk,Jj,Jc,Jb],[Kt,Jd,Je,Jk,Jj,Jc,Jb],[Jd,QP,Je,Jk,Jj,Jc,Jb],[Jd,X0,Je,Jk,Jj,Jc,Jb],[Jd,Qm,Je,Jk,Jj,Jc],[Jd,Qm,Je,Jk,Jj,Jc,Jb],[Jd,Qs,Je,Ja,Jc,Jb],[Jd,Jw,Je,Ja,Jc,Jb],[Jd,Vi,Je,Jk,Jj,Jc,Jb],[Jd,JV,Je,Ja,Jc,Jb],[Jd,JV,Jk,Jj,Jc,Jb,JD],[Jd,Qt,Jk,Jj,Jc,Jb],[Jd,Je,X8,Jk,Jj,Jc,Jb],[Jd,Je,Kh,Jk,Jj,Jc,Jb],[Jd,Je,Kh,Jk,Jj,Jb],[Jd,Je,Ya,Jk,Jj,Jc,Jb],[Jd,Je,Yd,Jk,Jj,Jc,Jb],[Jd,Je,Vl,Jk,Jj,Jc,Jb],[Jd,Je,K2,Ja,Jc,Jb],[Jd,Je,Jk,Jj,YB,Jc,Jb],[Jd,Je,Jk,Jj,Kp,Jc,Jb],[Jd,Je,Jk,Jj,YD,Jc,Jb],[Jd,Je,Jk,Jj,YE,Jc,Jb],[Jd,Je,Jk,Jj,Jc,Jb,YJ],[Jd,Je,Jk,Jj,Jc,Jb,YK],[Jd,Je,Jk,Jj,Jc,Jb,KA],[Jd,Je,Jk,Jj,Jc,Jb,J1],[Jd,Je,Jk,Jj,Jc,Jb,Km],[Jd,Je,Jk,Jj,Jc,Jb,YM],[Jd,Je,Jk,Jj,Jc,Jb,JU,JD],[Jd,Je,Jk,Jj,Jc,Jb,J2],[Jd,Je,Jk,Jj,Jc,KA],[Jd,Je,Jy,Ja,Jc,Jb],[Jd,Je,Kn,Ja,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 534) (nx := stop_x_7) (decHints stop_P 1051 [0xd22f1c0f8b1082df,0x8be50df2a1dfdd1d,0xdd121c0f8b121c0f,0x0df32f70f4a1df8b,0xa1dfdde50df2dde5,0xf0b80b70b2e50df3,0x1df0b2b2d1dfe32d,0xdf2074f0b230df2e,0x5a1df02103cf16a1,0x024b0c0f022b0102,0x1df812158b19a1df,0x202152c0b1df81e6,0xf22c43f4b51522c7,0xdf250b2173212b1d,0x1f61df26151735e1,0xdff32df8726b1df3,0x262df0b1df82bfa1,0x1df4b1df80b2b1df,0x6b1dfb81dff9f15b,0x51071df9b1df842f,0x41dff8f8b1df78f1,0x5720b31513c75155,0x3c7232791dfab1df,0x572313c7bb1df3c7,0x57cb1df3c7512151,0x5c1df80560dff3f0,0x1df70172df7cc1df,0xdf00b2bf8981df88,0xdf02b02bbc1dffb1,0x1dfca1dfba1dfaa1,0xdf7d362df8c1df0c,0x1df4b1dfea1dfda1,0xdf0b581dfd51df5b,0xf1c1df00bf3f0ec1,0x1ffc1df2c1df891d,0xdfdc1df6c1df53fb,0x761df3c1df4cfc11,0x171df96f9c1dfbcf,0xf7c1df641dfac1df,0x1df8b14b02dd21eb,0xec30102051c0f2ad,0x51bd1df05130b105,0x60dff0f35960df13,0x51ed1df31960df59,0xfb1df0807170812b,0x10b391dfa9f242df,0xf54d1462df0ad1df,0xbc81df1c1df09a1d,0x80f1e1dfbd1df0b2,0xaf0e1dfdd1df162f,0xf2b271dfed1df507,0xb941dffd1df0cd1d,0x08b1ec1e1df05012,0x1212e1df0263f02b,0xdf4b561512d12df6,0xe1df2371df4b16e1,0x24b24b0254b6c214,0xc0f24bec24bae1df,0xbce1df24b24b02dd,0x282d20df01f72f24,0x8e1df0c1df282727,0x1df191dfe3f442df,0x2bce1df8cad1df29,0xa1df1a1df0a1df8c,0x0b26b1df0b3a1df2,0xb8cbd1df0af2c1df,0xe1df01f72fee1df0,0x1df9af8afde1df23,0x1df8cfae1df28c4e,0x1df9e1df20bf8c7e,0x269f8ca41df09fbe,0xb28a1df0b24a1df1,0x8b10b2a0bee1df20,0xb18b190f8b1c0fdd,0xf12b22c8b1fe1df8,0x1f1df5124b12f91d,0x0df3718321513c72,0xf3c784f5f1df31f5,0x13c74f1df3c73f1d,0xbdd22b24b0b20b53,0x12120b8f1df20b20,0x2c0bef1df080108b,0x0ff1df80b80b8b02,0x2df22c4b8b022c0b,0x61df80b821020b00,0x660df894f3e1df03,0xf762df381df82b87,0xf102df0202df481d,0x61df80b80101c41d,0xdf2b901df13c1df2,0x2df8a4f14e1df991,0xdf862df87661dfa4,0x571df87b802df281,0xb3fecf602dfdcf2b,0xc17850df8b1d41df,0x0b8850df21a02df3,0xf1bcfe51df061df8,0x1dfc42df8b4f122c,0xffcf87a61df82b56,0xb02df21514bf861d,0x23f1df4b54b15d6f,0x0b21274bf27181df,0x510180b012df80b8,0x1757312df27573c7,0x812df3c12022df57,0x3c7d4f52512158b7,0x3c72712df57c02df,0xf57573c13c7912df,0x2df010203c12a12d,0x2df271027bc70bc1,0xf521df70b80b27e1,0xf72bc12dfeafb12d,0x102f12df0abfe12d,0xb1282c252df81210,0xc10b8b1352df8b18,0xb10ec02452df051e,0xdf188b7552df3c78,0x6c57c52df2721f40,0x80b257e52df27275,0x1010180bf52df80b,0xdf122df31bc0b010,0x71df1231771df671,0xcbc0b162dfbc0b2e,0xc217e4f5e1df351e,0xf82cc71dfc71df82,0x58505151a82c262d,0x215f1df31462df07,0x816ca1562df24b81,0xdf3a91dff40df812,0x20f302f1df92f6e1,0x2cd71dfd71df82c0,0xb8f40df82c862df8,0x10180bd62df80b80,0xb111df00bfb1df10,0xf07e1df2bcd1df00,0x1972df272df71873,0x22df17038f431df8,0xcf2b0621df372df3,0x8f2b871df422df1d,0x62df522df222df15,0x2bc51dfb51dfbbfa,0x2be41df622df058f,0x00b0c1df0278f79f,0x72883f0200b011df,0xfdaf82b72df472df,0x321df572df2070e5,0x65f020602df721df,0x2b02b222df0160df,0x60df151df2141df0,0x22dfa22df922df02,0xee0df0151df265fb]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[Jd,Je,Ja,J4,Jc,Jb],[Jd,Je,Ja,Jg,Jc,Jb],[Jd,Je,Ja,Ko,Jc,Jb],[Jd,Je,Ja,Jc,Jb,JU],[Jd,Je,Ja,Jc,Jb,JD],[Jd,Je,Ja,Jc,Jb,Jh],[Jd,Ja,Jg,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 534) (nx := stop_x_7) (decHints stop_P 287 [0x2df1ec1df0b082df,0x70b810caf672df54,0x60df0971df642df1,0x0b251df742df00b5,0xdf0b2b142df042df,0x9b1df7010107f342,0xf542df6c1df781df,0xd1df6d1dfd81df1a,0x7bdd1df591df70b8,0xf7d8fd42df2b91df,0xb802dfd5fc5f202d,0x7b322df8e8ffcf77,0x2df775fe42df21bf,0xfb42df72b942df84,0xdf7c1df147f7b2c3,0x0b99f10bad1dfc01,0xf7f1c72df2a2f121,0x222df22b71817182,0xf7f0df852dff42df,0xf052df22b48f8f0d,0xc1df0bd3fd3f2bf6,0x42df1ee1df1e1dff,0x562df1018fd72dfd,0xdf0b7012df0b89cf,0x22df68f662df0f71,0x52df0101951df0bf,0xf70bd20df0b2b0b4,0x81df2af642df9c1d,0xf2c91dfb0fed1dfe,0x776ff4f562dfae1d,0xdf4bf28f70b4f1df,0xf962df26cfb0f422,0x0f2a51df032df729,0x1df82b552df757fb,0xfacff51dff12df8b,0x81df3af742dfac1d,0x1dfd91dfdbfd1dff,0xf93f662dfbe1df9e,0xf1df7f1df5a1df05,0xdf50f10f0bb62df6,0x2dfe42df102df7a1,0xecf461df5cfaafe7,0x62dfb02df961dfdb,0xf8212dfb71dfa6f9,0xdf7081df8ad7c62d,0xf922dff31dfdb622,0xfc2fc1fb22dfa22d,0x60df451df7cf451d,0xdf67fdb052df7cf2,0xfc1fbd2d652df752,0x72dfdc1dfc2f160d,0x7d1df091dff01df6,0x691df491df79d1df,0xfde1df3bf7b0e1df,0xfc5f6a1df15fd72d,0xdf7b372dfd5f660d,0x85fe72df572df041,0xf872df772df751df,0x2df17fa72df79f0d,125795271]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 130 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[Jf,Jd,Je,Jk,Jj,Jc,Jb],[Kf,Jd,Je,Jk,Jj,Jc,Jb],[Jv,Jd,Je,Jk,Jj,Jc,Jb],[KJ,Jd,Je,Jk,Jj,Jc,Jb],[Kl,Jd,Je,Jk,Jj,Jc,Jb],[Jo,Jd,Je,Jk,Jj,Jc,Jb],[KW,Jd,Je,Jk,Jj,Jc,Jb],[Jp,Jd,Je,Jk,Jj,Jc,Jb],[K6,Jd,Je,Jk,Jj,Jc,Jb],[JO,Jd,Je,Jk,Jj,Jc,Jb],[Jx,Jd,Je,Jk,Jj,Jc,Jb],[Jt,Jd,Je,Jk,Jj,Jc,Jb],[Jd,Jw,Je,Jk,Jj,Jc,Jb],[Jd,JV,Je,Jk,Jj,Jc,Jb],[Jd,Je,K2,Jk,Jj,Jc,Jb],[Jd,Je,Jk,Jj,Ko,Jc,Jb],[Jd,Je,Jk,Jj,Jc,Jb,JU],[Jd,Je,Jk,Jj,Jc,Jb,JD],[Jd,Je,Ja,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 130) (nx := stop_x_8) (decHints stop_P 561 [0x00f230df30f8d69f,0x20df871f40f7e1f8,0x6fec10f50f530dfd,0xf530df2d3d0b19f2,0xd30f8dcdbcec7dd0,0xfec4d530dfd20df0,0x20fad34f24fd1f61,0xff1f530dfd20df6d,0xbdec16f530dfd20d,0x7d6f82b825f2c0b8,0xf82c81f82cad5251,0x10b10f1215182c44,0x41f817171886f10b,0x8b03ff2f2b113f2b,0x1f88f54f12b41fbd,0x7813f2b41f02f2b4,0x6f65f55fb2f72b3c,0x46f3c72dbc2570bc,0x0b721513c7e0f3c7,0x2545f75f782b92f7,0xc70f72b3c41f61f5,0x3ce4f70b72b722f3,0xb8f3c774f8a3f72b,0xfb1f43f256f850df,0x3c781f42f3c76d20,0x788f850df23c753f,0x07ff6fa6f0b2b82c,0xf0f80b80b8e8fabf,0x41f80b70b010180b,0x0b2b96f29f0b2bbc,0x0b56f72f163f2bcd,0xb70bf2f2b0b01fbc,0x0df11f0b2bbc0b80,0x4fbc0b21bc0d0b23,0x82b82c70101bc0bb,0x4f52c0bc4fc1f66f,0xc8bf82c74f82c3dd,0x807170812b515182,0x1c2f083f10b2b41f,0xf9bfbc2b182f010f,0xc8f12b41f7dd0fa2,0x2b41fd8f2b41fb8f,0x727282d20df30f8d,0x83f2440df230df82,0x4f90fc0f2b76fc0f,0xf0b2d4f0ba4f94f8,0xd15fbcc0f9bf440d,0x4f440df230df30f8,0x230df43f93f2c0ff,0x0df230df05f440df,0x1f2c0b803fc0f244,0xb41f4d1f4f63f2ba,0x2f2c2b52f85f2c72,0x8f2c0b82b2ccbf84,0x82b82cd1f12546fa,0x2cb6f70f82c3c32f,0x0b80b215182c21f8,0xf09f72bf8fbc7bc7,0xb10101bc7b3fbc36,0x8b210b23f10b83f8,0x718171812b41f16f,0x2b41f59f2b41f22b,0xbc15fa2f0b13f13f,0x0b731f0b8b1fd2f1,0x0101bc0b27fbc80f,0x0bd20df0b2b0bdbf,0xf272ff40dfc8f3c7,0xb35f734f24fd2f93,0x3c795f3c7b6f3c70,0x82be6f754ff40df2,0xf73ff0fe0fb3f8bf,0x01f2bd8f62f91f39,0xfbbfb4ff1f27f05f,0xbf60f12f33febf49,0x53f44f95f21f22fc,0xfe2f37f17f98fc3f,49651556]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 19 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Jd,Je,Jk,Jj,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 19) (nx := stop_x_9) (decHints stop_P 31 [0x0df2d10f7d20f71f,0x0d61f2bcd930dff3,0x0dff30df6d40f30f,0x00f4dd0fad2b3d93,0xfd1f930dff30dfbd,0x50f2b8d930dff30d]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6148257933470247584
def wit : Circuit := ⟨[⟨.not, [0]⟩,⟨.and, [6,4]⟩,⟨.and, [1,4]⟩,⟨.or, [2,3]⟩,⟨.and, [7,9]⟩,⟨.or, [9,5]⟩,⟨.or, [8,11]⟩,⟨.or, [1,9]⟩,⟨.or, [6,5]⟩,⟨.and, [14,13]⟩,⟨.not, [15]⟩,⟨.or, [10,16]⟩,⟨.and, [17,12]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 34) (p2 := 54) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133835__k13

theorem PEqualNP.Outside.V_meta_133835__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148257933470247584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148257933470247584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133835__k13.upper, PEqualNP.Outside.V_meta_133835__k13.lower⟩
