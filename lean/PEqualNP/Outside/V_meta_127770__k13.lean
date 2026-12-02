import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127770__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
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
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xcccccccccccccccccccccccccccccccc
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xf000f000f000f000f000f000f000f000
def w6:=0xcccc0000cccc0000cccc0000cccc0000
def w7:=0xff000000ff000000ff000000ff000000
def w8:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w9:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w10:=0x2222aaaa2222aaaa2222aaaa2222aaaa
def w11:=0xfff00000fff00000fff00000fff0000
def w12:=0x3300ff003300ff003300ff003300ff00
def w13:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w14:=0x3030f0f03030f0f03030f0f03030f0f0
def w15:=0x33003300330033003300330033003300
def w16:=0xf0f00000f0f00000f0f00000f0f0000
def w17:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w18:=0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w19:=0xf000f000f000f000f000f000f000f00
def w20:=0x30303030303030303030303030303030
def w21:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w22:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w23:=0xffccccccffccccccffccccccffcccccc
def w24:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w25:=0xcfcf0000cfcf0000cfcf0000cfcf0000
def w26:=0xf300f300f300f300f300f300f300f300
def w27:=0xfafafafafafafafafafafafafafafafa
def w28:=0x33330000333300003333000033330000
def w29:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w30:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w31:=0xcccccc00cccccc00cccccc00cccccc
def w32:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w33:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w34:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w35:=0xf0f00000f0f00000f0f00000f0f00000
def w36:=0x44444444444444444444444444444444
def w37:=0x50505050505050505050505050505050
def w38:=0xccff0000ccff0000ccff0000ccff0000
def w39:=0xf000ff00f000ff00f000ff00f000ff00
def w40:=0xfcccf000fcccf000fcccf000fcccf000
def w41:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w42:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w43:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w44:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w45:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w46:=0x32323232323232323232323232323232
def w47:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w48:=0x55005500550055005500550055005500
def w49:=0x55550000555500005555000055550000
def w50:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w51:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w52:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w53:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w54:=0xcc000000cc000000cc000000cc000000
def w55:=0xf0000000f0000000f0000000f0000000
def w56:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w57:=0xf000f000f000f000f000f000f000f0
def w58:=0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w59:=0xeee0aaa0eee0aaa0eee0aaa0eee0aaa
def w60:=0xeee0eee0eee0eee0eee0eee0eee0eee
def w61:=0xf0000000f0000000f0000000f000000
def w62:=0x30f030f030f030f030f030f030f030f0
def w63:=0x3222faaa3222faaa3222faaa3222faaa
def w64:=0x33000000330000003300000033000000
def w65:=0xc0c0ccccc0c0ccccc0c0ccccc0c0cccc
def w66:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w67:=0xaf00af00af00af00af00af00af00af00
def w68:=0xbbbb0000bbbb0000bbbb0000bbbb0000
def w69:=0xc000ccccc000ccccc000ccccc000cccc
def w70:=0xc0f000f0c0f000f0c0f000f0c0f000f0
def w71:=0xcdcd0000cdcd0000cdcd0000cdcd0000
def w72:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w73:=0xf100f100f100f100f100f100f100f100
def w74:=0xfc00f000fc00f000fc00f000fc00f000
def w75:=0xfccc0000fccc0000fccc0000fccc0000
def w76:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc
def w77:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w78:=0xcfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc
def w79:=0x22222222222222222222222222222222
def w80:=0x3030fcfc3030fcfc3030fcfc3030fcfc
def w81:=0x3232fafa3232fafa3232fafa3232fafa
def w82:=0xafaf0000afaf0000afaf0000afaf0000
def w83:=0xbb00bb00bb00bb00bb00bb00bb00bb00
def w84:=0xdcdc5050dcdc5050dcdc5050dcdc5050
def w85:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w86:=0xf444f444f444f444f444f444f444f444
def w87:=0xfafa0000fafa0000fafa0000fafa0000
def w88:=0xff0c0c0cff0c0c0cff0c0c0cff0c0c0c
def w89:=0xff303030ff303030ff303030ff303030
def w90:=0xff444444ff444444ff444444ff444444
def w91:=0xff505050ff505050ff505050ff505050
def w92:=0xccc00000ccc00000ccc00000ccc0000
def w93:=0xf00ff000f00ff000f00ff000f00ff00
def w94:=0x3000f0003000f0003000f0003000f000
def w95:=0x33ff000033ff000033ff000033ff0000
def w96:=0xccfcfcfcccfcfcfcccfcfcfcccfcfcfc
def w97:=0xee00aa00ee00aa00ee00aa00ee00aa00
def w98:=0xf0fcfcfcf0fcfcfcf0fcfcfcf0fcfcfc
def w99:=0xfaaa0000faaa0000faaa0000faaa0000
def w100:=0x300ff000300ff000300ff000300ff00
def w101:=0x3ff000003ff000003ff000003ff0000
def w102:=0xcff00000cff00000cff00000cff0000
def w103:=0xe0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a
def w104:=0xfcc0ccc0fcc0ccc0fcc0ccc0fcc0ccc
def w105:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w106:=0x3000ff003000ff003000ff003000ff00
def w107:=0x32223222322232223222322232223222
def w108:=0x3330f0f03330f0f03330f0f03330f0f0
def w109:=0x3f003f003f003f003f003f003f003f00
def w110:=0x3f3f00003f3f00003f3f00003f3f0000
def w111:=0x55000000550000005500000055000000
def w112:=0x88888888888888888888888888888888
def w113:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w114:=0xcddd0000cddd0000cddd0000cddd0000
def w115:=0xceee0aaaceee0aaaceee0aaaceee0aaa
def w116:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w117:=0xcfffcccccfffcccccfffcccccfffcccc
def w118:=0xdddd0000dddd0000dddd0000dddd0000
def w119:=0xeeee0000eeee0000eeee0000eeee0000
def w120:=0xf100f500f100f500f100f500f100f500
def w121:=0xf222faaaf222faaaf222faaaf222faaa
def w122:=0xf3f0fff0f3f0fff0f3f0fff0f3f0fff0
def w123:=0xf500f500f500f500f500f500f500f500
def w124:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w125:=0xffccffccffccffccffccffccffccffcc
def w126:=0xfffcfcfcfffcfcfcfffcfcfcfffcfcfc
def w127:=0xeeeeee00eeeeee00eeeeee00eeeeee
def w128:=0xfafafa00fafafa00fafafa00fafafa
def w129:=0xf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c
def w130:=0x33303030333030303330303033303030
def w131:=0x3f0f33003f0f33003f0f33003f0f3300
def w132:=0xc888c888c888c888c888c888c888c888
def w133:=0xcf000000cf000000cf000000cf000000
def w134:=0xcf000f00cf000f00cf000f00cf000f00
def w135:=0xcfcc0f00cfcc0f00cfcc0f00cfcc0f00
def w136:=0xe0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0
def w137:=0xeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaa
def w138:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w139:=0xf3000000f3000000f3000000f3000000
def w140:=0xf3330000f3330000f3330000f3330000
def w141:=0xf333f000f333f000f333f000f333f000
def w142:=0xf3f30000f3f30000f3f30000f3f30000
def w143:=0xfaaaaaaafaaaaaaafaaaaaaafaaaaaaa
def w144:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w145:=0xfcccffccfcccffccfcccffccfcccffcc
def w146:=0xfcfff0f0fcfff0f0fcfff0f0fcfff0f0
def w147:=0x2220aaa02220aaa02220aaa02220aaa
def w148:=0x3000300030003000300030003000300
def w149:=0x3000f0003000f0003000f0003000f00
def w150:=0x3330000033300000333000003330000
def w151:=0xe0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a
def w152:=0xe0eeeee0e0eeeee0e0eeeee0e0eeeee
def w153:=0xf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a
def w154:=0xff0f0f00ff0f0f00ff0f0f00ff0f0f0
def w155:=0x30003000300030003000300030003000
def w156:=0x32322222323222223232222232322222
def w157:=0x32fa32fa32fa32fa32fa32fa32fa32fa
def w158:=0x33222222332222223322222233222222
def w159:=0x33303330333033303330333033303330
def w160:=0x33cccccc33cccccc33cccccc33cccccc
def w161:=0x3f0033003f0033003f0033003f003300
def w162:=0x3f0f00003f0f00003f0f00003f0f0000
def w163:=0x55505550555055505550555055505550
def w164:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w165:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w166:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w167:=0xbabababababababababababababababa
def w168:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w169:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w170:=0xcececececececececececececececece
def w171:=0xcf00cc00cf00cc00cf00cc00cf00cc00
def w172:=0xcf0fcc00cf0fcc00cf0fcc00cf0fcc00
def w173:=0xcfcc0000cfcc0000cfcc0000cfcc0000
def w174:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w175:=0xcfff0000cfff0000cfff0000cfff0000
def w176:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w177:=0xdc50dc50dc50dc50dc50dc50dc50dc50
def w178:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w179:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w180:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w181:=0xf300f000f300f000f300f000f300f000
def w182:=0xf300ff00f300ff00f300ff00f300ff00
def w183:=0xf3f00000f3f00000f3f00000f3f00000
def w184:=0xf3f03300f3f03300f3f03300f3f03300
def w185:=0xf4f44444f4f44444f4f44444f4f44444
def w186:=0xfc000000fc000000fc000000fc000000
def w187:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w188:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w189:=0xfeeefaaafeeefaaafeeefaaafeeefaaa
def w190:=0xff0e0e0eff0e0e0eff0e0e0eff0e0e0e
def w191:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w192:=0xff323232ff323232ff323232ff323232
def w193:=0xffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0
def w194:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w195:=0x300030003000300030003000300030
def w196:=0xdcdcdc00dcdcdc00dcdcdc00dcdcdc
def w197:=0xf4f4f400f4f4f400f4f4f400f4f4f4
def w198:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w199:=0x3030000030300000303000003030000
def w200:=0x4040404040404040404040404040404
def w201:=0x5000500050005000500050005000500
def w202:=0x5050000050500000505000005050000
def w203:=0x8aa08aa08aa08aa08aa08aa08aa08aa
def w204:=0xc000c000c000c000c000c000c000c00
def w205:=0xc0c00000c0c00000c0c00000c0c0000
def w206:=0xc0f00000c0f00000c0f00000c0f0000
def w207:=0xccc00cc0ccc00cc0ccc00cc0ccc00cc
def w208:=0xeeeeeee0eeeeeee0eeeeeee0eeeeeee
def w209:=0xeff00000eff00000eff00000eff0000
def w210:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w211:=0xfcccccc0fcccccc0fcccccc0fcccccc
def w212:=0xff000f00ff000f00ff000f00ff000f0
def w213:=0x10101010101010101010101010101010
def w214:=0x11001100110011001100110011001100
def w215:=0x11110000111100001111000011110000
def w216:=0x2020aaaa2020aaaa2020aaaa2020aaaa
def w217:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w218:=0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def w219:=0x30003300300033003000330030003300
def w220:=0x3000f0f03000f0f03000f0f03000f0f0
def w221:=0x30300000303000003030000030300000
def w222:=0x3200ff003200ff003200ff003200ff00
def w223:=0x32fafafa32fafafa32fafafa32fafafa
def w224:=0x3300cccc3300cccc3300cccc3300cccc
def w225:=0x33f0f0f033f0f0f033f0f0f033f0f0f0
def w226:=0x3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a
def w227:=0x3c003c003c003c003c003c003c003c00
def w228:=0x3c3c00003c3c00003c3c00003c3c0000
def w229:=0x3f0000003f0000003f0000003f000000
def w230:=0x40404040404040404040404040404040
def w231:=0x44004400440044004400440044004400
def w232:=0x44440000444400004444000044440000
def w233:=0x4444cccc4444cccc4444cccc4444cccc
def w234:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w235:=0x44f4f4f444f4f4f444f4f4f444f4f4f4
def w236:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w237:=0x4fff44444fff44444fff44444fff4444
def w238:=0x50005000500050005000500050005000
def w239:=0x50500000505000005050000050500000
def w240:=0x5050f0f05050f0f05050f0f05050f0f0
def w241:=0x50dcdcdc50dcdcdc50dcdcdc50dcdcdc
def w242:=0x50f050f050f050f050f050f050f050f0
def w243:=0x54545454545454545454545454545454
def w244:=0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w245:=0x66666666666666666666666666666666
def w246:=0x70707070707070707070707070707070
def w247:=0x7350ff507350ff507350ff507350ff50
def w248:=0x8a8a00008a8a00008a8a00008a8a0000
def w249:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w250:=0xa200a200a200a200a200a200a200a200
def w251:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w252:=0xaeaeaaaaaeaeaaaaaeaeaaaaaeaeaaaa
def w253:=0xaf000000af000000af000000af000000
def w254:=0xaf00aa00af00aa00af00aa00af00aa00
def w255:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w256:=0xafafaaaaafafaaaaafafaaaaafafaaaa
def w257:=0xafffaaaaafffaaaaafffaaaaafffaaaa
def w258:=0xbaaabaaabaaabaaabaaabaaabaaabaaa
def w259:=0xbb000000bb000000bb000000bb000000
def w260:=0xbbaa0000bbaa0000bbaa0000bbaa0000
def w261:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w262:=0xbbaaffaabbaaffaabbaaffaabbaaffaa
def w263:=0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
def w264:=0xc000c000c000c000c000c000c000c000
def w265:=0xc0c00000c0c00000c0c00000c0c00000
def w266:=0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
def w267:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w268:=0xc300c300c300c300c300c300c300c300
def w269:=0xc3c30000c3c30000c3c30000c3c30000
def w270:=0xc8fa00fac8fa00fac8fa00fac8fa00fa
def w271:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w272:=0xccf0f0f0ccf0f0f0ccf0f0f0ccf0f0f0
def w273:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w274:=0xcd00cd00cd00cd00cd00cd00cd00cd00
def w275:=0xcf0f0000cf0f0000cf0f0000cf0f0000
def w276:=0xcfcccccccfcccccccfcccccccfcccccc
def w277:=0xdc00dc00dc00dc00dc00dc00dc00dc00
def w278:=0xdc505050dc505050dc505050dc505050
def w279:=0xdcdc0000dcdc0000dcdc0000dcdc0000
def w280:=0xddccccccddccccccddccccccddcccccc
def w281:=0xe000eeeee000eeeee000eeeee000eeee
def w282:=0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaa
def w283:=0xeaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaa
def w284:=0xecececececececececececececececec
def w285:=0xee000000ee000000ee000000ee000000
def w286:=0xee0e0e0eee0e0e0eee0e0e0eee0e0e0e
def w287:=0xeecceecceecceecceecceecceecceecc
def w288:=0xeee0eee0eee0eee0eee0eee0eee0eee0
def w289:=0xeeeecccceeeecccceeeecccceeeecccc
def w290:=0xef00ef00ef00ef00ef00ef00ef00ef00
def w291:=0xefcfaa00efcfaa00efcfaa00efcfaa00
def w292:=0xefef0000efef0000efef0000efef0000
def w293:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w294:=0xf0ccccccf0ccccccf0ccccccf0cccccc
def w295:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w296:=0xf1f10000f1f10000f1f10000f1f10000
def w297:=0xf3003300f3003300f3003300f3003300
def w298:=0xf3f0f0f0f3f0f0f0f3f0f0f0f3f0f0f0
def w299:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w300:=0xf400f400f400f400f400f400f400f400
def w301:=0xf4444444f4444444f4444444f4444444
def w302:=0xf4f40000f4f40000f4f40000f4f40000
def w303:=0xf5f0f0f0f5f0f0f0f5f0f0f0f5f0f0f0
def w304:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w305:=0xfa000000fa000000fa000000fa000000
def w306:=0xfa323232fa323232fa323232fa323232
def w307:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w308:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w309:=0xfb00fb00fb00fb00fb00fb00fb00fb00
def w310:=0xfbaaf300fbaaf300fbaaf300fbaaf300
def w311:=0xfbfb0000fbfb0000fbfb0000fbfb0000
def w312:=0xfc00cc00fc00cc00fc00cc00fc00cc00
def w313:=0xfc00ff00fc00ff00fc00ff00fc00ff00
def w314:=0xfcccccccfcccccccfcccccccfccccccc
def w315:=0xfcccff00fcccff00fcccff00fcccff00
def w316:=0xfcf00000fcf00000fcf00000fcf00000
def w317:=0xfcf0cc00fcf0cc00fcf0cc00fcf0cc00
def w318:=0xfcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0
def w319:=0xfcff0000fcff0000fcff0000fcff0000
def w320:=0xfcfff000fcfff000fcfff000fcfff000
def w321:=0xfefefefefefefefefefefefefefefefe
def w322:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w323:=0xffff3030ffff3030ffff3030ffff3030
def w324:=0xffffffff00000000ffffffff00000000
def s1_T : Nat := 0x7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,9,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (1,0)) (RL (6,0))) (RL (4,0))) (RN (RL (6,7)) (RL (3,0)))) (RN (RN (RL (2,0)) (RL (3,7))) (RN (RL (5,7)) (RL (5,0))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w2,w170,w1],[2,3,5,6,1]),([w249,w0,w1],[1,3,2,6,5]),([w2,w0,w180],[2,4,3,5,1]),([w2,w0,w176],[1,3,2,6,4])]
noncomputable def s1_G2x1:=[([w164,w2,w1],[1,4,2,6,5]),([w165,w0,w1],[1,3,5,6]),([w2,w166,w0],[1,6,4,2,3]),([w113,w0,w27],[2,4,8]),([w251,w0,w1],[1,3,2,4]),([w2,w0,w42],[1,3,5,4,2]),([w2,w41,w1],[1,3,2,4]),([w2,w29,w8],[1,3,9]),([w2,w168,w1],[1,3,2,4]),([w167,w0,w1],[1,3,2,4]),([w112,w21,w1],[5,6,7])]
noncomputable def s1_D2:=(BN (BL s1_G2x0) (BL s1_G2x1))
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x1 : K true s1_T s1_t 1 s1_D1 s1_G2x1 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LN (LL s1_B s1_W s1_I1 s1_C2x0) (LL s1_B s1_W s1_I1 s1_C2x1))
noncomputable def s1_G3x0:=[([w113,w2,w0,w1],[2,4,3,6,5,1,0]),([w77,w2,w0,w1],[2,4,1,6,3,5,8,0]),([w37,w2,w0,w1],[2,4,3,5,1,6,8,0]),([w2,w0,w1,w27],[2,4,3,6,1,5,0]),([w20,w2,w0,w1],[1,3,4,5,2,6,9,0]),([w2,w0,w1,w8],[1,3,4,6,2,5,0]),([w2,w29,w0,w1],[1,3,4,6,5,2,0]),([w22,w2,w0,w1],[1,3,2,6,5,4,9,0]),([w112,w2,w0,w1],[5,6,3,4,2,1,0]),([w2,w0,w21,w1],[5,6,3,4,1,2,0]),([w79,w2,w0,w1],[5,6,1,4,2,3,7,0]),([w36,w2,w0,w1],[5,6,3,2,1,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
noncomputable def s1_G4x0:=[([w2,w0,w1],[1,3,2,4,5,6,0])]
noncomputable def s1_D4:=(BL s1_G4x0)
theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_C4x0)
theorem s1_L : LowN true s1_R s1_T 5 := lowSearchT s1_B s1_I4 63 (rfl)
def s2_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w2,w29],[1,3,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w2,w29,w1],[1,6,3,2,5]),([w22,w2,w0],[1,4,0]),([w20,w2,w1],[1,6,0]),([w2,w29],[1,8,2,3]),([w2,w29,w0],[1,4,7,5,2])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w2,w0,w1],[1,2,5,4,6,3,7,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,6,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (7,6))) (RN (RN (RL (2,0)) (RL (1,5))) (RL (7,5)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0:=[([w2,w0,w1],[1,3,2,4,5,6])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x3ddc3ddc3ddc3ddc3ddc3ddc3ddc3ddc
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x33333333333333333333333333333333,4,[2,3,0])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=1) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,1,2)]))) (RN (RL (0,[(0,1,2),(1,1,2)])) (RL (0,[(3,1,2),(1,3,0)])))) (RN (RN (RL (0,[])) (RL (1,[(2,1,2)]))) (RL (0,[(2,1,2)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(3,1,2)]))) (RL (0,[(0,1,2)]))) (RN (RN (RL (1,[(0,1,2)])) (RL (0,[(2,1,2),(1,3,0)]))) (RL (0,[(3,1,2)])))))
def s4_t : Tabs := (13,23,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (4,5)) (RL (11,9))) (RL (12,14))) (RN (RN (RL (13,9)) (RL (7,15))) (RL (7,5)))) (RN (RN (RN (RL (2,0)) (RL (6,5))) (RL (12,0))) (RN (RN (RL (13,5)) (RL (13,1))) (RL (3,9))))) (RN (RN (RN (RN (RL (4,0)) (RL (13,14))) (RL (10,14))) (RN (RN (RL (8,0)) (RL (12,1))) (RL (6,14)))) (RN (RN (RN (RL (8,9)) (RL (11,15))) (RL (3,5))) (RN (RL (2,1)) (RL (10,9)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0:=[([w60,w0,w43],[1,8,2,3,12,27])]
noncomputable def s4_D2:=(BL s4_G2x0)
theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w105,w2,w0,w1],[3,13,6,1,4,5,2,25]),([w0,w288,w1,w3],[8,1,4,19,16,2,5]),([w105,w2,w0,w43],[1,3,13,10,5,2,11,23])]
noncomputable def s4_G3x1:=[([w2,w0,w5,w194],[1,12,9,5,10,2,3,11,27]),([w60,w0,w1,w3],[2,4,8,1,16,12,6,26,0]),([w105,w2,w0,w3],[3,2,5,1,4,9,12,8]),([w0,w21,w5,w43],[8,18,1,3,5,2,11,27,0]),([w0,w5,w17,w43],[3,18,2,10,22,1,27]),([w159,w2,w0,w5],[1,5,10,2,12,8,3,27]),([w2,w0,w5,w191],[3,1,5,10,2,8,12,11,27]),([w2,w0,w5,w56],[3,1,5,14,2,8,12,11,27]),([w163,w0,w5,w43],[8,9,1,10,5,2,23]),([w105,w2,w0,w5],[1,3,2,11,12,5,8,22,9,27])]
noncomputable def s4_D3:=(BN (BL s4_G3x0) (BL s4_G3x1))
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x1 : K true s4_T s4_t 2 s4_D2 s4_G3x1 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LN (LL s4_B s4_W s4_I2 s4_C3x0) (LL s4_B s4_W s4_I2 s4_C3x1))
noncomputable def s4_G4x0:=[([w0,w21,w1,w3,w43],[8,4,19,1,16,3,5,7,2,6,25,0]),([w198,w2,w0,w1,w3],[13,5,1,9,4,2,7,10,6,11,24]),([w159,w2,w0,w1,w3],[5,7,1,10,14,13,8,3,26,25,0]),([w57,w15,w2,w0,w1],[4,1,13,3,6,7,2,15,5,11]),([w2,w53,w0,w1,w3],[3,1,4,13,6,2,7,15,5,11,24]),([w2,w0,w273,w1,w3],[1,5,6,10,14,4,19,3,35]),([w195,w2,w0,w1,w3],[1,4,3,10,6,13,2,7,8,5,15,11]),([w57,w19,w2,w0,w1],[4,3,1,13,2,15,6,5,0])]
noncomputable def s4_G4x1:=[([w2,w0,w1,w3,w194],[1,9,4,10,13,12,3,7,2,6,26,25,0]),([w57,w2,w0,w1,w125],[4,1,15,6,9,14,2,3,5,11,24]),([w2,w0,w1,w3,w191],[3,1,10,9,4,8,7,2,6,26,25,24,0]),([w57,w0,w21,w1,w3],[19,4,1,16,2,7,3,6,5,11]),([w2,w0,w1,w56,w3],[3,1,9,7,4,8,2,5,6,26,25,24,0]),([w2,w0,w5,w1,w43],[3,1,13,7,14,4,6,5,2,27,0]),([w163,w0,w1,w3,w43],[8,9,4,1,5,7,26,33,34,0])]
noncomputable def s4_G4x2:=[([w0,w21,w5,w1,w3],[18,8,1,4,3,2,5,7,6,25,0]),([w155,w2,w0,w1,w3],[1,3,2,4,10,9,5,7,8,15,6,26,25]),([w57,w2,w0,w1,w43],[4,3,13,1,6,11,28,34]),([w20,w2,w0,w5,w3],[1,2,3,4,20,6,12,8,10,15,7,24,0]),([w148,w2,w0,w1,w3],[1,4,3,9,2,17,5,6,8,7,11]),([w2,w0,w174,w1,w3],[1,2,10,4,7,14,16,3,36]),([w2,w0,w5,w1,w125],[1,15,9,4,2,21,14,3,5,7,6,0]),([w20,w2,w1,w8,w3],[4,1,6,7,24]),([w19,w0,w21,w1,w3],[16,1,4,8,2,5,6,3,12,7,11]),([w2,w0,w116,w1,w3],[3,1,2,4,17,12,5,6,7,11,24])]
noncomputable def s4_G4x3:=[([w19,w20,w2,w0,w3],[1,4,3,17,2,5,6,12,7,11]),([w19,w2,w0,w8,w3],[1,4,12,2,9,10,6,3,7,11,24]),([w2,w0,w5,w8,w3],[1,12,9,4,2,20,10,3,5,7,6,0])]
noncomputable def s4_G4x4:=[([w19,w2,w0,w5,w1],[1,3,4,7,14,15,6,8,12,2,11,28]),([w2,w0,w5,w43],[1,3,9,28,5,10,2,8,11,27,0]),([w57,w2,w0,w5,w3],[1,3,4,5,10,2,12,8,15,6,11,28]),([w210,w2,w0,w1,w3],[17,7,1,9,4,5,6,2,13,11,24]),([w15,w2,w0,w5,w1],[1,6,3,4,21,2,15,8,14,12,5,24,0]),([w19,w2,w0,w3,w43],[1,3,4,9,10,5,8,2,11,28,33])]
noncomputable def s4_G4x5:=[([w0,w5,w1,w17,w3],[3,18,1,4,5,7,2,6,26,0]),([w2,w0,w1,w30,w3],[1,2,10,6,14,4,18,9,3,25,26]),([w2,w0,w293,w1,w3],[3,1,9,6,14,4,8,5,25,26]),([w2,w0,w1,w44,w3],[3,1,2,9,10,4,8,7,25,26]),([w2,w0,w5,w3,w43],[3,1,9,4,8,5,10,2,7,6,27,0]),([w15,w2,w1,w3,w125],[1,4,2,5,24]),([w57,w19,w2,w0,w3],[1,3,4,9,2,12,7,10,5,6,8,0])]
noncomputable def s4_D4:=(BN (BN (BL s4_G4x0) (BL s4_G4x1)) (BN (BL s4_G4x2) (BN (BL s4_G4x3) (BN (BL s4_G4x4) (BL s4_G4x5)))))
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x1 : K true s4_T s4_t 3 s4_D3 s4_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x2 : K true s4_T s4_t 3 s4_D3 s4_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x3 : K true s4_T s4_t 3 s4_D3 s4_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x4 : K true s4_T s4_t 3 s4_D3 s4_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x5 : K true s4_T s4_t 3 s4_D3 s4_G4x5 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LN (LN (LL s4_B s4_W s4_I3 s4_C4x0) (LL s4_B s4_W s4_I3 s4_C4x1)) (LN (LL s4_B s4_W s4_I3 s4_C4x2) (LN (LL s4_B s4_W s4_I3 s4_C4x3) (LN (LL s4_B s4_W s4_I3 s4_C4x4) (LL s4_B s4_W s4_I3 s4_C4x5)))))
noncomputable def s4_G5x0:=[([w0,w21,w1,w3],[2,6,25,8,24,5,19,16,4,1,7,26,0]),([w2,w0,w5,w1,w3],[1,3,9,4,2,6,29,8,5,7,24,25,30,31,0]),([w2,w0,w1,w3,w43],[1,3,9,4,5,7,32,10,14,8,2,6,24,25,31,30,0]),([w2,w0,w1,w8,w3],[4,6,1,7,13,9,10,24,20,3,26,25,0]),([w2,w0,w1,w3,w125],[2,4,1,5,17,9,14,24,21,3,26,25,0]),([w15,w2,w0,w1,w3],[1,2,4,5,13,3,14,24,21,9,26,25,0]),([w20,w2,w0,w1,w3],[4,6,1,7,17,3,10,24,20,13,26,25,0]),([w57,w2,w0,w1,w3],[4,3,1,13,6,5,10,9,30,2,7,11,24,29,32,0]),([w19,w2,w0,w1,w3],[1,3,4,17,2,7,14,13,31,5,6,11,24,32,29,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
noncomputable def s4_G6x0:=[([w2,w0,w1,w3],[1,3,10,14,26,9,2,4,6,24,8,0])]
noncomputable def s4_D6:=(BL s4_G6x0)
theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_C6x0)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 5 (rfl)
def s5_T : Nat := 0x7eee7eee7eee7eee7eee7eee7eee7eee
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s5_B s1_B s1_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s5_t : Tabs := (1,0,s5_C.map (mkCut true s5_Z),RE,RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D4 : BTree StP := BL []
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := levelEmpty
noncomputable def s5_G5x0:=[([w2,w0,w1,w3],[1])]
noncomputable def s5_D5:=(BL s5_G5x0)
theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
theorem s5_L : LowN true s5_R s5_T 6 := lowSearchT s5_B s5_I5 5 (rfl)
def s6_T : Nat := 0x6ac06ac06ac06ac06ac06ac06ac06ac0
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[3,1,2])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s6_B s2_B s2_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s6_t : Tabs := (1,0,s6_C.map (mkCut true s6_Z),RE,RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D3 : BTree StP := BL []
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := levelEmpty
noncomputable def s6_G4x0:=[([w2,w0,w1,w3],[1])]
noncomputable def s6_D4:=(BL s6_G4x0)
theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
theorem s6_L : LowN true s6_R s6_T 5 := lowSearchT s6_B s6_I4 5 (rfl)
def s7_T : Nat := 0x88ea88ea88ea88ea88ea88ea88ea88ea
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s7_B s3_B s3_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s7_t : Tabs := (1,0,s7_C.map (mkCut true s7_Z),RE,RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w2,w0,w1,w3],[1])]
noncomputable def s7_D4:=(BL s7_G4x0)
theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0x88fa88fa88fa88fa88fa88fa88fa88fa
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,7,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (4,0)) (RL (6,14)))) (RN (RN (RL (11,14)) (RL (1,9))) (RL (11,10)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w2,w0,w1,w3],[1,3,4,6,7,5,2])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 5 (rfl)
def s9_T : Nat := 0x3ddcf4543ddcf4543ddcf4543ddcf454
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,5,13),(4,3,19)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0,2,1,4]),(0x55550000555500005555000055550000,5,[1,2,3]),(0x55005500550055005500550055005500,5,[1,2,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[3,1,4]),(0x88888888888888888888888888888888,4,[4,2,3]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[2,1,4]),(0x55555555555555555555555555555555,6,[1,2,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,3,4]),(0x33333333333333333333333333333333,5,[2,3,4,0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[1,4,3,0]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,4,2,0]),(0x33330000333300003333000033330000,4,[2,3,0]),(0xf000f000f000f000f000f000f000f00,4,[1,4,0]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,4,[1,2,3]),(0xffff0000ffff0000ffff0000ffff,4,[2,3,1,0])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s9_B s4_B s4_L rfl,mkSlice (w:=8) s9_B s4_B s4_L rfl,mkSlice (w:=16) s9_B s1_B s1_L rfl,mkSlice (w:=8) s9_B s1_B s1_L rfl,mkSlice (w:=5) s9_B s2_B s2_L rfl,mkSlice (w:=3) s9_B s2_B s2_L rfl,mkSlice (w:=9) s9_B s2_B s2_L rfl,mkSlice (w:=0) s9_B s5_B s5_L rfl,mkSlice (w:=1) s9_B s6_B s6_L rfl,mkSlice (w:=0) s9_B s7_B s7_L rfl,mkSlice (w:=0) s9_B s7_B s7_L rfl,mkSlice (w:=0) s9_B s8_B s8_L rfl,mkSlice (w:=16) s9_B s3_B s3_L rfl,mkSlice (w:=8) s9_B s3_B s3_L rfl,mkSlice (w:=17) s9_B s2_B s2_L rfl,mkSlice (w:=0) s9_B s8_B s8_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,0,1),(0,2,3),(2,4,5)]))) (RL (0,[(2,2,3)]))) (RN (RL (2,[(2,0,1),(3,3,2)])) (RL (0,[(1,0,2),(0,2,3)])))) (RN (RN (RL (1,[])) (RL (0,[(3,1,2),(3,4,3)]))) (RN (RL (1,[(3,1,3)])) (RL (3,[(2,0,2)]))))) (RN (RN (RN (RL (6,[])) (RL (0,[(3,1,3),(1,4,2)]))) (RN (RL (1,[(0,2,3)])) (RL (0,[(1,1,2),(3,2,3)])))) (RN (RN (RL (3,[(1,0,1)])) (RL (3,[(0,1,2)]))) (RN (RL (2,[(2,0,2)])) (RL (1,[(3,1,2),(1,4,3)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (1,[(0,2,3),(1,0,1)]))) (RL (1,[(0,2,3),(1,2,3)]))) (RN (RL (0,[(3,2,3)])) (RL (4,[(2,1,2)])))) (RN (RN (RL (3,[(2,0,1)])) (RL (1,[(3,2,3),(3,1,2)]))) (RN (RL (0,[(3,1,3),(3,4,2)])) (RL (0,[(3,1,2),(1,1,2)]))))) (RN (RN (RN (RL (4,[(0,1,2)])) (RL (3,[(3,0,1),(1,3,2)]))) (RN (RL (3,[(0,0,2)])) (RL (3,[(3,0,2)])))) (RN (RN (RL (2,[(0,1,2)])) (RL (0,[(0,2,3),(3,4,0),(1,2,3)]))) (RN (RL (0,[(0,2,3),(3,1,2)])) (RL (1,[(3,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (13,[])) (RL (1,[(0,2,3),(3,2,3)]))) (RL (0,[(1,1,3)]))) (RN (RL (3,[(3,0,1),(3,3,2)])) (RL (0,[(2,2,3),(1,4,1)])))) (RN (RN (RL (1,[(1,0,2),(0,2,3)])) (RL (6,[(3,1,2)]))) (RN (RL (2,[(1,0,2)])) (RL (0,[(3,0,2),(3,2,3)]))))) (RN (RN (RN (RL (3,[])) (RL (1,[(3,1,3),(1,4,2)]))) (RN (RL (0,[(0,2,3),(1,2,3)])) (RL (2,[(2,1,2)])))) (RN (RN (RL (1,[(3,1,2)])) (RL (0,[(3,1,3),(2,2,3)]))) (RN (RL (3,[(2,1,2)])) (RL (2,[(3,0,1),(1,3,2)])))))) (RN (RN (RN (RN (RL (15,[])) (RL (0,[(0,2,3),(1,0,4)]))) (RN (RL (4,[(3,1,2)])) (RL (3,[(2,1,2),(1,3,0)])))) (RN (RN (RL (2,[(3,0,1)])) (RL (2,[(3,1,2)]))) (RN (RL (1,[(1,1,2),(0,4,3)])) (RL (1,[(0,2,3),(3,1,2),(1,5,3)]))))) (RN (RN (RN (RL (7,[])) (RL (2,[(2,0,1),(1,3,2)]))) (RN (RL (0,[(0,2,3),(1,4,1)])) (RL (0,[(0,2,3),(3,2,3)])))) (RN (RN (RL (2,[(2,0,1)])) (RL (1,[(0,1,2)]))) (RN (RL (0,[(1,0,1)])) (RL (0,[(0,2,3),(3,0,2),(1,5,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(1,0,1),(0,2,3)]))) (RL (1,[(0,2,3),(3,1,2)]))) (RN (RL (1,[(0,2,3),(1,4,1)])) (RL (0,[(1,1,3),(0,4,2)])))) (RN (RN (RL (0,[(0,2,3)])) (RL (0,[(3,1,3),(0,4,2)]))) (RN (RL (3,[(1,1,2)])) (RL (1,[(2,2,3),(3,1,3)]))))) (RN (RN (RN (RL (2,[])) (RL (1,[(0,2,3),(3,4,0),(1,2,3)]))) (RN (RL (6,[(0,1,2)])) (RL (1,[(1,1,2),(3,2,3)])))) (RN (RN (RL (0,[(3,1,2)])) (RL (2,[(0,0,2)]))) (RN (RL (0,[(0,2,3),(3,1,3)])) (RL (0,[(0,2,3),(3,1,2),(1,5,3)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(3,0,1)]))) (RL (1,[(0,2,3),(3,1,3)]))) (RN (RL (1,[(3,2,3)])) (RL (1,[(1,2,3)])))) (RN (RN (RL (1,[(1,1,2)])) (RL (1,[(3,1,2),(3,4,3)]))) (RN (RL (5,[(2,1,2)])) (RL (1,[(1,1,2),(2,4,3)]))))) (RN (RN (RN (RL (5,[(0,1,2)])) (RL (1,[(0,2,3),(1,1,3)]))) (RN (RL (2,[(0,0,1)])) (RL (1,[(0,2,3),(2,2,3)])))) (RN (RN (RL (1,[(1,1,2),(0,2,3)])) (RL (2,[(2,0,2),(1,3,1)]))) (RN (RL (1,[(1,0,1)])) (RL (0,[(3,1,3),(1,4,2),(0,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (1,[(0,2,3),(1,0,1),(3,4,5)]))) (RL (0,[(0,2,3),(1,1,3)]))) (RN (RL (0,[(3,1,3)])) (RL (2,[(1,1,2)])))) (RN (RN (RL (8,[])) (RL (1,[(3,1,3),(0,4,2)]))) (RN (RL (0,[(1,1,2),(0,2,3)])) (RL (1,[(3,1,2),(1,1,2)]))))) (RN (RN (RN (RL (14,[])) (RL (1,[(3,1,3),(3,4,2)]))) (RN (RL (2,[(3,0,2)])) (RL (1,[(0,2,3),(3,1,3),(1,5,2)])))) (RN (RN (RL (2,[(1,0,1)])) (RL (7,[(0,0,1)]))) (RN (RL (0,[(1,1,2),(0,4,3)])) (RL (0,[(3,1,2),(1,4,3)])))))) (RN (RN (RN (RN (RL (9,[])) (RL (1,[(0,2,3),(1,4,0)]))) (RN (RL (5,[(3,1,2)])) (RL (0,[(1,2,3)])))) (RN (RN (RL (0,[(1,1,2)])) (RL (0,[(3,2,3),(3,1,2)]))) (RN (RL (0,[(1,1,2),(2,4,3)])) (RL (3,[(2,0,1),(1,3,2)]))))) (RN (RN (RN (RL (0,[])) (RL (1,[(1,1,3)]))) (RN (RL (3,[(0,0,1)])) (RL (0,[(0,2,3),(2,2,3)])))) (RN (RN (RL (3,[(3,0,1)])) (RL (3,[(1,0,2)]))) (RN (RL (1,[(2,2,3)])) (RL (0,[(1,0,2),(3,2,3)])))))))))
def s9_t : Tabs := (134,69,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RN (RN (RL (4,5)) (RL (10,16))) (RL (13,11))) (RN (RL (13,9)) (RL (20,30)))) (RN (RN (RL (24,16)) (RL (27,11))) (RN (RL (29,25)) (RL (26,16))))) (RN (RN (RN (RN (RL (13,5)) (RL (20,7))) (RL (19,11))) (RN (RL (23,21)) (RL (4,1)))) (RN (RN (RL (28,30)) (RL (18,0))) (RN (RL (4,8)) (RL (13,21)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (20,5))) (RL (22,16))) (RN (RL (2,1)) (RL (4,7)))) (RN (RN (RL (22,30)) (RL (15,5))) (RN (RL (20,21)) (RL (24,17))))) (RN (RN (RN (RL (2,3)) (RL (23,31))) (RN (RL (18,3)) (RL (13,7)))) (RN (RN (RL (15,11)) (RL (12,0))) (RN (RL (27,25)) (RL (24,0))))))) (RN (RN (RN (RN (RN (RN (RL (2,0)) (RL (26,8))) (RL (12,8))) (RN (RL (23,7)) (RL (10,30)))) (RN (RN (RL (14,30)) (RL (23,3))) (RN (RL (10,11)) (RL (24,30))))) (RN (RN (RN (RL (26,30)) (RL (15,31))) (RN (RL (20,16)) (RL (2,7)))) (RN (RN (RL (19,3)) (RL (23,30))) (RN (RL (18,16)) (RL (19,21)))))) (RN (RN (RN (RN (RN (RL (24,8)) (RL (28,16))) (RL (27,31))) (RN (RL (15,7)) (RL (14,8)))) (RN (RN (RL (19,17)) (RL (6,16))) (RN (RL (2,16)) (RL (24,9))))) (RN (RN (RN (RL (24,25)) (RL (29,21))) (RN (RL (29,31)) (RL (28,8)))) (RN (RN (RL (10,8)) (RL (15,30))) (RN (RL (6,7)) (RL (6,30)))))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0:=[([w10,w14,w5,w23],[7,5,6,1,2,10,3]),([w63,w5,w8,w7],[8,4,1,5,6,17,2,82]),([w10,w108,w0,w5],[1,2,5,6,10,19,3,78]),([w59,w6,w8,w7],[6,4,8,1,12,13,10,82]),([w9,w13,w6,w24],[2,1,10,14,7,6]),([w9,w104,w6,w1],[1,10,14,7,2,11])]
noncomputable def s9_D3:=(BL s9_G3x0)
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
noncomputable def s9_G4x0:=[([w10,w12,w1,w8,w7],[1,8,5,11,4,6,15,2,16,73]),([w2,w6,w0,w5,w91],[7,6,5,3,8,10,14,12,2,83]),([w10,w14,w1,w3,w23],[7,5,1,11,2,6,82,76,0]),([w9,w11,w6,w8,w3],[1,4,9,8,21,10,2,11,12,16,79]),([w10,w12,w5,w8,w4],[1,9,4,8,15,6,2,16,10,17,30]),([w11,w0,w115,w1,w3],[2,23,1,3,21,16,34,79,72,73])]
noncomputable def s9_G4x1:=[([w80,w2,w5,w8,w7],[1,8,5,6,13,30,31,2,58,72]),([w59,w12,w0,w1,w4],[2,7,3,9,4,18,1,16,21,72,70]),([w81,w2,w0,w5,w7],[2,3,32,6,5,4,78,1,83]),([w78,w2,w6,w8,w7],[1,4,8,13,6,5,2,23,58,10,25,17]),([w14,w0,w18,w120,w4],[2,3,1,6,23,4,9,70,19,78]),([w13,w63,w1,w3,w4],[2,1,3,5,9,22,19,81,71,73,75]),([w10,w70,w0,w1,w7],[1,2,8,11,4,19,6,15,17,80,73]),([w12,w0,w1,w121,w4],[2,5,3,15,30,22,80,19,73,76,74,72]),([w115,w1,w30,w3,w4],[1,2,6,3,13,11,23,4,16]),([w0,w121,w33,w3,w4],[2,15,10,3,4,5,9,16,6,77])]
noncomputable def s9_G4x2:=[([w11,w63,w0,w1,w3],[2,4,9,1,15,3,11,19,16,73,71,81,72]),([w9,w104,w0,w1,w4],[1,10,7,3,13,14,52,75,70,0]),([w63,w5,w8,w3,w4],[8,4,1,2,15,6,16,17,11,30,9,0]),([w14,w0,w121,w3,w4],[2,15,4,3,1,5,9,10,19,16,30,73]),([w2,w6,w1,w3,w190],[19,12,5,3,6,1,13,4,8,10,85]),([w9,w13,w0,w24,w4],[1,10,7,3,14,13,83,74,0]),([w11,w2,w6,w42,w3],[1,6,9,12,10,5,4,19,15,81]),([w2,w6,w41,w5,w7],[7,6,5,4,8,13,12,10,2,78,83]),([w9,w11,w0,w8,w7],[1,6,10,9,8,7,3,13,21,22,72]),([w59,w14,w0,w3,w4],[1,2,3,23,4,16,19,72,70,78])]
noncomputable def s9_G4x3:=[([w2,w0,w84,w5,w7],[2,8,6,5,10,4,7,12,78,80]),([w10,w108,w0,w1,w3],[2,1,5,7,11,6,35,71,77,0]),([w14,w2,w0,w73,w4],[7,2,3,5,6,4,1,23,12,70]),([w14,w2,w0,w120,w4],[7,2,3,5,6,4,1,23,12,70]),([w59,w6,w8,w3,w4],[6,9,1,16,4,8,12,13,21,10,2,44,0]),([w13,w115,w1,w3,w4],[2,3,1,18,4,16,34,6,72,79])]
noncomputable def s9_G4x4:=[([w10,w94,w0,w1,w7],[2,1,11,8,4,79,19,13,15,6,3,81,76]),([w63,w0,w5,w1,w7],[1,2,4,20,3,19,5,6,82,78,80,72,83,0]),([w32,w2,w6,w5,w23],[7,3,6,5,1,13,10,2,23,12,82]),([w10,w6,w5,w8,w7],[4,1,5,6,8,23,30,13,10,17,82]),([w13,w2,w6,w5,w24],[1,10,14,7,2,6,5,3,17,82,0]),([w104,w2,w6,w5,w1],[1,10,14,7,2,5,3,17,73,82,0]),([w10,w0,w5,w33,w7],[2,1,13,10,4,7,5,6,8,15]),([w0,w1,w40,w189,w7],[2,13,6,3,11,4,79]),([w31,w2,w6,w5,w24],[1,2,13,14,7,6,11,5,3,15,82])]
noncomputable def s9_G4x5:=[([w2,w6,w5,w42,w7],[1,13,12,4,8,6,5,2,15,82]),([w6,w5,w17,w8,w7],[4,13,1,8,36,5,12,10,6,17,82,0]),([w10,w6,w0,w5,w24],[2,1,5,6,3,7,30,10,15,82,0]),([w9,w0,w1,w40,w7],[2,1,6,3,11,4,7,8,79,78,74]),([w9,w0,w1,w75,w7],[2,1,6,3,11,4,7,8,79,81,74])]
noncomputable def s9_G4x6:=[([w2,w6,w5,w1,w88],[1,13,2,14,7,5,12,6,82,148]),([w59,w6,w0,w1,w7],[7,3,4,18,2,12,23,81,83,79,73,82,0]),([w9,w6,w0,w5,w24],[1,10,2,14,7,5,12,3,6,34,82,0]),([w2,w6,w5,w30,w24],[1,10,14,7,2,20,6,12,3,5,15,82]),([w9,w6,w5,w8,w7],[4,1,13,8,6,23,5,12,10,34,11,82,72]),([w13,w114,w1,w17,w3],[2,10,7,3,5,9,4,1,71,81]),([w2,w6,w5,w98,w7],[1,13,4,14,8,5,2,12,6,163,82]),([w2,w0,w5,w75,w24],[2,1,10,13,14,7,5,6,15])]
noncomputable def s9_G4x7:=[([w2,w6,w1,w86,w7],[1,13,12,6,2,8,3,81]),([w2,w6,w1,w74,w23],[1,11,3,6,5,7,23,10,12]),([w9,w6,w1,w30,w7],[1,6,3,11,4,7,23,13,8,12]),([w10,w0,w1,w40,w7],[2,1,6,3,13,8,19,76,73,78,79]),([w147,w0,w1,w40,w7],[2,6,4,3,1,13,7,11,8,78]),([w2,w6,w5,w23,w24],[1,10,2,14,7,5,6,12,3,15,82])]
noncomputable def s9_G4x8:=[([w2,w6,w5,w33,w23],[1,5,6,7,2,18,10,14,21,15,82]),([w9,w92,w0,w1,w7],[7,3,10,2,1,13,78,8,12,6,4,79,74]),([w9,w69,w0,w1,w7],[7,10,1,4,12,21,8,2,72,79]),([w2,w6,w5,w7,w126],[1,13,14,5,6,8,19,12,17,4,111]),([w0,w1,w17,w40,w7],[2,13,7,5,3,10,4,1,80]),([w2,w6,w5,w1,w90],[1,10,12,2,8,11,5,3,6,82]),([w6,w18,w5,w8,w7],[4,6,1,8,24,23,13,12,17,11,82,0]),([w2,w6,w0,w5,w89],[1,5,3,6,7,23,2,12,11,146,82]),([w10,w12,w0,w39,w1],[8,2,10,3,15,26,16,1,76]),([w9,w6,w5,w1,w23],[1,10,14,2,7,3,12,6,11,71,82,0]),([w10,w0,w1,w74,w7],[2,1,6,3,13,8,19,79,76,78]),([w2,w6,w96,w5,w7],[1,5,4,6,8,2,23,12,10,17,172,82])]
noncomputable def s9_G4x9:=[([w14,w2,w6,w5,w23],[7,6,5,1,2,10,23,12,82,0]),([w108,w2,w6,w0,w5],[7,6,5,1,2,82,12,0]),([w10,w6,w5,w1,w23],[1,5,11,3,7,23,10,30,6,2,82,0]),([w13,w2,w71,w1,w3],[2,1,5,9,10,7,71,23,77,81]),([w76,w2,w6,w5,w7],[8,6,5,13,14,1,82]),([w13,w2,w114,w1,w3],[2,1,5,9,10,7,71,23,75,81])]
noncomputable def s9_G4x10:=[([w9,w11,w0,w38,w1],[8,2,21,11,27,4,10,75,76]),([w60,w2,w6,w1,w7],[2,19,13,12,4,32,81,82]),([w2,w0,w5,w192,w4],[1,5,2,9,6,7,8,30,78,11]),([w9,w13,w6,w1,w7],[13,7,2,3,4,1,23,8,6,11,74,72,0]),([w12,w2,w41,w5,w4],[7,9,4,12,15,6,2,10,23,17,78]),([w10,w14,w0,w5,w7],[1,2,5,6,8,3,4,19,13,10,0]),([w0,w18,w1,w40,w7],[1,2,6,3,23,11,4,19,79])]
noncomputable def s9_D4:=(BN (BN (BN (BL s9_G4x0) (BL s9_G4x1)) (BN (BL s9_G4x2) (BL s9_G4x3))) (BN (BN (BN (BL s9_G4x4) (BL s9_G4x5)) (BN (BL s9_G4x6) (BL s9_G4x7))) (BN (BL s9_G4x8) (BN (BL s9_G4x9) (BL s9_G4x10)))))
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x1 : K true s9_T s9_t 3 s9_D3 s9_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x2 : K true s9_T s9_t 3 s9_D3 s9_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x3 : K true s9_T s9_t 3 s9_D3 s9_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x4 : K true s9_T s9_t 3 s9_D3 s9_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x5 : K true s9_T s9_t 3 s9_D3 s9_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x6 : K true s9_T s9_t 3 s9_D3 s9_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x7 : K true s9_T s9_t 3 s9_D3 s9_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x8 : K true s9_T s9_t 3 s9_D3 s9_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x9 : K true s9_T s9_t 3 s9_D3 s9_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x10 : K true s9_T s9_t 3 s9_D3 s9_G4x10 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x0) (LL s9_B s9_W s9_I3 s9_C4x1)) (LN (LL s9_B s9_W s9_I3 s9_C4x2) (LL s9_B s9_W s9_I3 s9_C4x3))) (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x4) (LL s9_B s9_W s9_I3 s9_C4x5)) (LN (LL s9_B s9_W s9_I3 s9_C4x6) (LL s9_B s9_W s9_I3 s9_C4x7))) (LN (LL s9_B s9_W s9_I3 s9_C4x8) (LN (LL s9_B s9_W s9_I3 s9_C4x9) (LL s9_B s9_W s9_I3 s9_C4x10)))))
noncomputable def s9_G5x0:=[([w2,w6,w0,w5,w27,w7],[4,1,36,5,3,2,111,7,12,10,6,80,79,83,0]),([w12,w2,w41,w1,w3,w4],[7,12,15,8,16,6,14,4,5,11,77,0]),([w9,w6,w5,w8,w3,w4],[1,4,9,21,13,8,2,12,10,34,11,6,16,44,71,0]),([w2,w0,w5,w1,w99,w7],[2,1,13,4,98,78,70,72]),([w9,w0,w1,w73,w4],[102,2,3,1,90,7,4,70,23,74,83]),([w13,w2,w0,w1,w73,w4],[1,10,3,14,7,5,13,52,4,74,75,78,70,80]),([w12,w0,w18,w5,w1,w4],[2,9,23,1,11,21,4,7,18,70,16,6,77,76,0]),([w9,w11,w0,w1,w7],[98,12,13,14,10,8,1,3,9,7,72,74,0])]
noncomputable def s9_G5x1:=[([w2,w0,w5,w1,w90,w4],[1,13,10,12,14,11,3,5,78,80,75,70,0]),([w14,w2,w0,w71,w1,w3],[7,11,30,5,1,6,76,23,35,9,81,71,79,77]),([w9,w0,w1,w26,w4],[102,72,10,7,70,14,4,12,77]),([w9,w0,w5,w33,w3,w4],[2,4,13,1,8,10,18,70,19,34,80,74]),([w108,w2,w6,w0,w1,w3],[5,1,6,11,25,7,2,23,12,79,72,71,0]),([w0,w5,w1,w99,w17,w7],[2,13,4,3,5,78,98,80,70,72]),([w9,w13,w0,w1,w26,w4],[7,10,34,14,1,9,13,72,5,4,70,74]),([w9,w0,w5,w1,w23,w4],[10,1,7,11,3,13,14,31,6,4,74,71,70,75,80,0]),([w2,w0,w294,w1,w3,w4],[1,5,10,3,11,15,4,7,76,23])]
noncomputable def s9_G5x2:=[([w60,w2,w0,w1,w7,w4],[7,3,13,12,14,9,78,18,79,76,81,90,70,0]),([w208,w2,w0,w1,w3,w4],[7,12,15,5,9,4,13,18,3,84,89]),([w19,w10,w6,w8,w3,w4],[1,8,15,5,6,11,2,16,9,30,10,44,4,70]),([w59,w6,w0,w1,w3,w4],[7,3,9,2,4,79,12,10,16,28,34,22,81,77,70,78,0]),([w6,w0,w1,w121,w3,w4],[3,5,1,15,4,16,9,81,30,10,2,28,22,80,0]),([w13,w107,w2,w1,w3,w4],[10,7,5,3,9,2,13,12,32,23,4,70,75,78,81,0]),([w9,w13,w0,w1,w7,w4],[7,3,8,9,14,13,72,1,6,11,18,74,79,0]),([w154,w2,w0,w3,w4],[7,8,2,14,72,21,56,74,71,84,77])]
noncomputable def s9_G5x3:=[([w2,w0,w119,w5,w1,w7],[2,24,7,4,18,20,1,70,72,78,80,79,81]),([w31,w46,w2,w1,w3,w4],[1,5,4,6,7,9,2,13,15,12,23,78,81,77,76]),([w227,w66,w2,w0,w3,w4],[1,10,26,41,72,3,9,4,20,5,8]),([w2,w6,w1,w3,w23,w24],[7,5,10,1,14,2,11,6,12,82,76,73,123,0]),([w31,w158,w2,w1,w3,w4],[6,7,5,8,14,17,2,13,12,3,37,70,78,81,74,76])]
noncomputable def s9_G5x4:=[([w2,w68,w0,w5,w1,w7],[2,24,7,10,18,9,1,20,3,78,80,79,73,72]),([w13,w46,w2,w1,w3,w4],[1,10,5,7,9,2,13,4,12,23,70,77,78,81,0]),([w2,w0,w1,w44,w47,w7],[2,1,5,4,6,3,13,26,27,70,73]),([w2,w6,w0,w1,w3,w89],[1,5,6,2,15,14,7,146,8,12,44,16,71,77,85,0]),([w0,w135,w18,w1,w3,w4],[1,2,6,3,11,5,8,4,19,28,70,77,76]),([w19,w10,w14,w0,w3,w4],[1,2,4,3,11,5,6,15,9,19,23,13,10,30,72,77,76]),([w10,w0,w1,w40,w3,w4],[2,1,6,3,11,10,8,4,9,19,71,84,77,0]),([w2,w6,w1,w33,w3,w23],[7,5,1,11,6,2,18,10,14,21,82,76,143,0]),([w147,w0,w1,w40,w3,w4],[2,6,9,4,3,1,13,8,11,10,19,89,0]),([w211,w2,w0,w1,w3,w4],[1,5,3,13,8,18,15,74,7,14,37,76,86,85])]
noncomputable def s9_G5x5:=[([w2,w6,w1,w86,w3,w4],[1,6,2,3,11,8,13,12,4,81,10,0]),([w52,w2,w0,w1,w139,w26],[12,13,3,18,1,10,5,14,61,7,4,15,73,70,102]),([w13,w6,w1,w17,w3,w4],[2,7,3,5,13,9,1,22,81,10,71,73,75,74,0]),([w9,w6,w1,w30,w3,w4],[1,6,3,11,8,2,13,4,7,12,10,16,74,79,0]),([w2,w69,w1,w30,w3,w4],[1,20,9,15,10,7,4,8,6,2,12,75,77]),([w2,w54,w41,w1,w3,w4],[7,15,12,6,5,9,16,13,23,4,24,11,10,89,77]),([w196,w2,w0,w1,w3,w4],[13,7,15,8,5,6,4,14,20,17,9,89,77]),([w241,w2,w0,w1,w3,w4],[13,7,15,8,5,11,4,10,17,32,9,89,77]),([w11,w2,w6,w5,w8,w3],[1,10,21,8,2,4,9,44,15,12,17,5,16,73,82,0]),([w16,w2,w0,w38,w5,w1],[1,2,10,8,12,5,11,21,75,22,160,70]),([w160,w2,w1,w3,w4],[1,8,6,5,15,57,73,76,70,84,75,74])]
noncomputable def s9_G5x6:=[([w45,w2,w6,w1,w7,w3],[19,13,12,2,3,4,5,1,81,16,26,34,82,0]),([w6,w5,w17,w8,w3,w4],[1,9,4,13,8,21,16,12,10,6,17,5,36,15,2,44,0]),([w2,w0,w5,w7,w126,w4],[1,5,6,21,8,13,14,22,2,17,9,10,78,0]),([w63,w0,w1,w3,w4],[6,11,2,4,5,3,81,15,201,82,71,9,75]),([w9,w0,w1,w40,w3,w4],[2,1,6,3,11,10,8,4,19,16,79,74,89,80,0]),([w9,w0,w1,w75,w3,w4],[1,2,6,3,11,13,8,19,10,4,80,81,74,0]),([w130,w2,w0,w5,w7,w4],[5,6,1,3,2,8,12,72,13,57,10,78,83]),([w32,w129,w2,w0,w3,w4],[7,5,13,56,1,14,3,6,15,8,20,70,71,75,74]),([w2,w0,w5,w7,w89,w4],[2,1,5,13,6,8,72,19,15,80,78]),([w19,w14,w0,w18,w3,w4],[1,2,23,4,3,11,6,5,15,72,9,19,70,77]),([w92,w0,w1,w17,w3,w4],[15,1,5,2,10,3,4,9,12,70,80,14,19,16]),([w69,w0,w1,w17,w3,w4],[7,15,20,9,4,10,3,77,2])]
noncomputable def s9_G5x7:=[([w6,w18,w1,w8,w7,w3],[6,7,4,5,8,24,23,2,13,12,1,15,16,73,71,0]),([w10,w80,w1,w8,w3,w4],[7,11,4,8,15,5,9,73,1,71]),([w10,w0,w134,w1,w3,w4],[2,1,4,6,3,16,5,72,19,23,30,11,40,76,79]),([w11,w6,w0,w1,w17,w3],[4,5,15,1,10,2,9,3,71,12,19,16,75,81,74,0]),([w11,w2,w6,w1,w30,w3],[1,4,3,9,20,24,7,15,71,6,10,12,75,74]),([w2,w6,w5,w42,w3,w4],[1,13,12,4,8,2,6,16,10,15,11,44,9,81,0]),([w2,w0,w96,w5,w7,w4],[1,5,6,8,21,3,9,14,7,17,22,72,83,0])]
noncomputable def s9_G5x8:=[([w37,w2,w6,w0,w5,w7],[4,36,3,8,5,2,7,1,78,12,10,79,80,83,0]),([w10,w6,w5,w8,w3,w4],[1,9,4,15,6,8,16,30,13,10,17,11,2,44,70,0]),([w32,w2,w6,w1,w3,w23],[7,5,1,13,2,6,76,10,11,23,8,12,56,4,123,73,74,0]),([w228,w66,w2,w1,w3,w4],[1,11,8,73,40,27,9,4,14,10,5,76]),([w76,w2,w0,w5,w7,w4],[6,5,1,13,8,21,14,22,4,80,70,0]),([w12,w0,w97,w18,w1,w4],[9,2,6,3,23,4,11,1,78,19,8,77,70,76]),([w10,w6,w1,w30,w3,w4],[20,3,6,7,11,2,1,71,30,77,79])]
noncomputable def s9_G5x9:=[([w2,w6,w1,w44,w8,w7],[1,4,13,14,8,5,6,26,12,3,15,71,99]),([w2,w0,w5,w89,w4],[1,2,5,14,13,6,7,72,8,12,15,146,70,74,191,0]),([w6,w0,w18,w1,w120,w4],[3,11,9,4,2,1,7,82,12,23,28,102,76,0]),([w10,w0,w5,w33,w3,w4],[1,2,13,10,8,4,9,19,6,15,11,3,80,0]),([w14,w12,w2,w0,w5,w4],[7,2,3,6,4,8,14,16,77,29,1,21,18,46,75,76]),([w2,w70,w6,w0,w1,w7],[1,11,4,7,18,2,20,15,8,6,12,17,72,73,0]),([w9,w11,w6,w0,w1,w3],[8,4,9,3,10,2,1,19,28,11,12,16,34,75,79,74,0]),([w0,w1,w40,w189,w3,w4],[2,6,3,11,10,4,9,19,1,71,81,84,0]),([w13,w11,w2,w6,w1,w3],[1,2,3,10,4,5,8,9,28,19,75,15,16,24,73,74])]
noncomputable def s9_G5x10:=[([w12,w2,w0,w5,w8,w4],[1,9,4,14,15,6,8,7,72,2,17,77]),([w100,w2,w0,w5,w8,w4],[1,9,4,14,15,6,8,13,72,7,33,2,17]),([w2,w0,w5,w47,w8,w7],[1,4,5,6,13,8,27,21,70,2,17,22,99,72]),([w20,w12,w2,w0,w5,w4],[7,6,9,4,1,3,15,12,29,21,22,10,23,2,77,70,72]),([w19,w10,w0,w33,w3,w4],[8,2,1,3,10,13,6,4,5,9,11,77,70,80]),([w149,w10,w0,w1,w3,w4],[1,2,10,5,4,7,11,6,3,15,9,81,84,71,70]),([w10,w94,w0,w1,w3,w4],[2,1,4,6,3,11,81,19,23,15,5,16,30,72,71,84,0]),([w63,w0,w5,w1,w3,w4],[1,2,4,3,9,19,80,16,30,6,11,29,22,78,75,71,81,0])]
noncomputable def s9_G5x11:=[([w0,w18,w1,w40,w3,w4],[1,2,24,6,3,11,4,9,8,71,79,0]),([w60,w2,w6,w1,w3,w4],[2,19,3,9,13,4,12,82,32,10,79,0]),([w66,w2,w268,w0,w3,w4],[1,14,4,35,8,72,3,7,11]),([w59,w0,w1,w3,w4],[2,10,3,9,23,78,12,70,198,83,4,77]),([w10,w14,w0,w1,w7,w3],[1,2,8,4,5,6,73,19,13,10,16,76,80,0]),([w10,w6,w0,w1,w3,w24],[5,2,1,7,10,11,6,4,25,30,70,76,71,79,0]),([w0,w115,w5,w1,w3,w4],[1,2,4,18,21,9,3,16,78,6,11,29,75,79,0]),([w9,w13,w6,w1,w3,w4],[7,9,2,3,13,4,1,5,6,11,10,34,22,79,73,75,74,0]),([w160,w2,w1,w3,w23,w4],[1,8,6,5,3,73,15,76])]
noncomputable def s9_G5x12:=[([w2,w0,w1,w86,w7,w4],[1,13,6,3,8,12,14,11,78,79,76,73,0]),([w2,w0,w1,w301,w3,w4],[1,12,6,5,11,3,14,13,10,15,4,89,84]),([w13,w132,w1,w17,w3,w4],[2,4,3,5,10,9,13,1,78,7,8,75,70,81,74]),([w13,w107,w1,w17,w3,w4],[10,3,5,9,2,7,13,4,12,32,78,70,81,75,77,0]),([w9,w0,w1,w30,w7,w4],[1,6,3,7,11,14,9,8,13,72,79,0]),([w2,w0,w5,w23,w24,w4],[1,10,7,5,6,3,13,14,83,15,74,72,112,0])]
noncomputable def s9_G5x13:=[([w2,w0,w55,w42,w3,w4],[1,12,13,14,15,4,5,9,6,25,11,10,18,89,75]),([w2,w0,w5,w42,w7,w4],[1,13,12,8,6,5,14,9,18,78,70,0]),([w2,w0,w1,w3,w192,w4],[1,5,2,6,13,15,14,7,8,37,85,86,0]),([w10,w14,w0,w5,w3,w4],[1,2,4,3,6,9,19,23,13,10,16,30,11,72,77,80,76,0]),([w13,w0,w1,w26,w17,w4],[7,10,14,1,13,5,72,4,9,70]),([w2,w65,w1,w30,w3,w4],[1,20,15,10,3,4,7,11,8,2,12,74,72,77]),([w58,w156,w2,w1,w3,w4],[11,7,15,4,35,13,2,5,12,23,78,75,81,76]),([w2,w65,w1,w145,w3,w4],[1,20,15,10,3,7,11,16,12,8,2,42,71,74,73,76]),([w31,w0,w1,w143,w3,w4],[7,3,18,4,15,5,13,74,77,9,78])]
noncomputable def s9_G5x14:=[([w11,w2,w6,w21,w1,w3],[4,9,15,5,12,10,3,81,1,30]),([w93,w2,w0,w42,w3,w4],[1,12,15,8,4,18,13,6,74,5,77]),([w2,w270,w0,w1,w3,w4],[1,12,8,15,16,11,18,4,9,17,84,75]),([w2,w0,w1,w306,w3,w4],[1,5,4,2,9,13,7,15,18,84,75,85,76]),([w31,w2,w67,w0,w1,w4],[5,1,4,18,7,3,15,20,9,74]),([w76,w2,w6,w1,w7,w3],[1,13,14,8,15,6,5,16,9,79,71,0]),([w9,w13,w15,w0,w1,w4],[7,10,34,1,4,14,9,72,5,6,49,74]),([w104,w2,w0,w5,w1,w4],[1,10,13,31,14,7,9,5,3,17,73,70,0]),([w31,w2,w0,w5,w24,w4],[1,14,7,6,3,5,13,11,72,8,57,15,9,70,74,112,0])]
noncomputable def s9_G5x15:=[([w58,w46,w2,w1,w3,w4],[1,11,4,35,7,5,15,2,13,12,23,78,81,77,76]),([w22,w11,w2,w6,w1,w3],[1,4,9,24,2,5,7,21,28,75,15,16,10,73,71]),([w15,w2,w0,w5,w33,w4],[1,10,4,9,2,8,20,70,16,19,6,12,15,77,72]),([w12,w2,w0,w5,w33,w4],[1,9,16,4,21,6,8,18,70,46,15,77,76]),([w14,w2,w6,w1,w3,w23],[7,11,5,1,2,6,10,76,82,23,12,0]),([w9,w0,w5,w24,w4],[2,10,13,1,3,7,6,162,70,12,74,34,119,83,0]),([w2,w0,w5,w30,w24,w4],[1,10,7,3,20,13,6,23,83,5,15,74,112,75,0]),([w13,w2,w0,w5,w24,w4],[1,10,14,7,3,13,5,6,83,17,74,0]),([w32,w2,w0,w5,w50,w4],[2,5,21,6,14,8,80,70,60,68,4,74,72])]
noncomputable def s9_G5x16:=[([w11,w36,w2,w6,w1,w3],[4,9,10,12,3,5,2,1,28,6,19,16,15,81,0]),([w10,w6,w1,w8,w7,w3],[7,6,8,13,4,5,15,2,23,30,16,73,71,0]),([w12,w2,w6,w5,w8,w4],[1,6,15,8,2,4,16,9,21,12,14,17,44,72,83,0]),([w11,w2,w0,w5,w8,w7],[1,10,9,8,13,21,14,3,22,5,17,73,72,0]),([w63,w6,w0,w1,w3,w4],[3,5,11,6,7,81,71,79]),([w32,w2,w0,w5,w23,w4],[7,3,6,5,14,1,13,83,10,8,4,74,72,0]),([w2,w6,w1,w42,w7,w3],[13,12,1,8,6,2,4,5,16,73,82,0]),([w12,w2,w6,w1,w8,w7],[1,11,4,8,5,6,15,2,16,23,12,72,73,0]),([w10,w14,w0,w25,w1,w3],[1,2,11,5,6,4,73,75,19,23,30,9,71]),([w31,w2,w6,w1,w3,w24],[1,2,5,13,14,7,6,4,11,8,82,76,73,0])]
noncomputable def s9_G5x17:=[([w2,w0,w5,w1,w87,w7],[2,7,4,13,1,70,80,72,78,79]),([w247,w2,w0,w1,w3,w4],[2,7,15,8,11,10,14,16,34,12,29,74,84,89]),([w10,w14,w1,w8,w3,w4],[1,8,11,4,9,5,73,50,71,76]),([w2,w0,w5,w98,w7,w4],[1,13,5,8,22,21,14,9,163,6,10,72,70,0]),([w2,w6,w0,w1,w73,w4],[1,3,11,5,2,4,7,82,12,10,65,6,90,0]),([w0,w5,w17,w8,w7,w4],[1,9,14,13,8,15,21,36,3,7,6,17,22,72,70,0]),([w9,w13,w0,w8,w3,w4],[7,8,10,9,4,14,72,3,49,70]),([w9,w0,w5,w8,w7,w4],[1,13,8,6,9,14,21,3,5,34,22,72,70,0]),([w94,w0,w18,w1,w3,w4],[1,2,23,6,3,4,11,71,79,15,5,19,16,72]),([w2,w6,w0,w1,w120,w4],[1,3,4,2,82,102,7,77,10,6,80,74,71,76,0])]
noncomputable def s9_G5x18:=[([w31,w2,w82,w0,w1,w3],[1,5,14,3,15,7,20,73,9,76]),([w6,w18,w5,w8,w3,w4],[9,1,4,6,8,15,16,13,12,24,21,23,17,11,2,44,0]),([w10,w12,w0,w5,w1,w4],[8,2,9,4,11,1,3,19,16,29,10,30,6,22,77,76,0]),([w2,w0,w5,w1,w47,w7],[2,1,4,13,18,5,7,70,6,97,72,80]),([w2,w0,w5,w1,w88,w4],[1,13,14,7,5,3,18,148,8,20,35,6,75,74,70,0]),([w59,w0,w5,w1,w3,w4],[2,4,13,1,10,23,78,19,70]),([w14,w0,w18,w5,w3,w4],[2,3,1,23,6,4,16,78,19,11,70,72,77,76,0]),([w16,w10,w14,w0,w1,w3],[30,9,1,5,4,10,50,73,23,19,11,75,76]),([w9,w92,w0,w1,w3,w4],[7,9,34,2,13,10,1,78,5,12,14,3,4,70,84,73,0]),([w9,w69,w0,w1,w3,w4],[7,9,4,34,1,10,12,5,2,21,31,3,79,73,75,74,0])]
noncomputable def s9_G5x19:=[([w10,w0,w1,w33,w7,w3],[2,7,13,1,5,10,4,8,6,73,80,0]),([w12,w2,w260,w0,w1,w3],[1,6,2,8,18,4,16,3,15,19,76]),([w93,w2,w68,w0,w1,w3],[14,2,1,8,15,4,3,16,19,18,76]),([w12,w2,w82,w0,w1,w3],[2,1,8,4,15,3,16,12,74,76,73]),([w2,w0,w278,w1,w3,w4],[2,7,15,5,11,6,13,10,12,23,9,89,76]),([w2,w6,w1,w7,w3,w126],[1,13,14,8,15,5,6,16,12,3,11,4,81,0]),([w0,w134,w18,w1,w3,w4],[1,2,6,3,23,4,16,72,19,11])]
noncomputable def s9_G5x20:=[([w223,w2,w0,w1,w3,w4],[1,12,6,5,9,17,16,14,4,84,89]),([w2,w6,w5,w1,w8,w7],[1,4,13,8,5,82,23,72,12,10,6,135,97]),([w14,w0,w25,w18,w1,w3],[1,11,12,5,6,2,73,9,75,23,4,71]),([w0,w1,w17,w40,w3,w4],[2,13,7,3,46,10,9,4,1,70,75,84,0]),([w2,w6,w1,w98,w7,w3],[13,7,14,8,15,2,4,5,1,12,16,73,82,0]),([w10,w0,w1,w74,w3,w4],[1,2,6,3,10,8,4,16,19,11,9,78,84,71,77,0]),([w10,w0,w135,w1,w3,w4],[2,1,8,6,3,11,5,4,19,28,71,79]),([w2,w6,w96,w1,w7,w3],[1,6,8,14,16,4,5,15,172,12,11,73,71,0])]
noncomputable def s9_G5x21:=[([w2,w0,w5,w7,w91,w4],[2,6,5,7,8,13,78]),([w2,w6,w1,w7,w3,w88],[13,7,6,3,14,8,1,73,12]),([w103,w14,w2,w0,w3,w4],[12,11,1,4,5,2,3,15,70,23,72,76,73,0]),([w2,w6,w5,w1,w7,w23],[1,13,14,8,5,3,2,120,12,6,4,0]),([w0,w114,w5,w1,w17,w3],[2,10,4,1,9,7,82,16,15,71,74,104,0]),([w31,w130,w2,w1,w3,w4],[7,5,15,8,57,6,2,21,71,76,73]),([w19,w2,w0,w84,w3,w4],[7,2,10,8,4,16,5,11,6,9,12,80,78,77]),([w2,w0,w25,w291,w1,w3],[2,1,8,6,3,12,11,16,37,78,84,71,76]),([w2,w0,w5,w1,w320,w4],[2,1,13,10,4,7,3,46,11,8,6,78,80,76,70]),([w10,w0,w1,w122,w3,w4],[1,5,2,13,10,7,11,15,6,29,4,80,76,70]),([w16,w10,w12,w0,w1,w3],[30,8,1,4,3,15,10,11,73,19,76,104,0])]
noncomputable def s9_G5x22:=[([w2,w0,w5,w91,w4],[8,2,6,5,3,10,7,13,78,72,83,196,0]),([w80,w2,w1,w8,w7,w3],[1,8,13,14,30,6,31,15,5,73,0]),([w10,w64,w12,w0,w1,w3],[8,25,1,2,3,73,19,6,11,143,71]),([w2,w6,w5,w1,w30,w7],[1,4,13,3,20,7,2,23,8,12,6,74,72,73,116,99,83,0])]
noncomputable def s9_G5x23:=[([w12,w2,w0,w5,w27,w4],[2,9,4,14,15,12,11,78,7,17,6]),([w2,w6,w41,w5,w3,w4],[7,6,9,17,8,2,13,4,12,10,16,44,11,78,0]),([w2,w0,w1,w26,w310,w4],[2,1,8,13,3,10,17,19,4,61,81,84,70,74]),([w2,w6,w0,w5,w8,w7],[1,4,5,6,8,7,83,23,13,17,130,94]),([w2,w6,w0,w1,w44,w7],[1,4,6,3,20,2,7,71,23,12,94,79,74,73]),([w9,w11,w0,w8,w3,w4],[1,9,8,13,3,21,22,10,72,70,0]),([w9,w11,w15,w0,w1,w4],[8,34,1,2,21,9,11,10,72,74,102,0]),([w10,w6,w1,w3,w23],[6,11,5,3,7,1,2,10,71,15,8,143,30,76,120,82,0]),([w2,w6,w0,w1,w74,w7],[1,3,6,20,4,2,7,23,8,12,79,74,103,73,0]),([w2,w0,w1,w40,w7],[1,2,24,6,11,3,4,8,7,36,38,73,78,74,79,0]),([w2,w0,w5,w1,w40,w7],[2,1,13,4,10,7,18,80,8,6,76,0]),([w2,w6,w0,w5,w7,w24],[1,2,14,5,6,7,8,3,119,12,15,4,0]),([w2,w0,w5,w1,w75,w7],[2,1,13,4,5,3,7,8,6,103,116,78,80,72,74,0]),([w2,w0,w39,w1,w75,w3],[2,1,10,15,3,16,4,8,19,12,74,71,70,76,72])]
noncomputable def s9_G5x24:=[([w60,w28,w2,w1,w3,w4],[2,19,3,13,12,10,14,26,34,81,4,32]),([w128,w2,w0,w5,w7,w4],[2,1,6,5,8,12,78,13]),([w2,w6,w41,w1,w7,w3],[7,6,13,8,14,16,15,5,4,2,81,71,73,0]),([w10,w12,w0,w1,w7],[113,15,4,8,6,16,1,11,5,73,19,76,0]),([w28,w2,w5,w42,w3,w4],[1,8,13,12,14,10,2,16,4,6,15,11,71]),([w2,w6,w0,w1,w124,w7],[7,4,15,20,2,18,3,81,25,80,78,79,72,73,71]),([w6,w0,w18,w5,w1,w7],[4,1,2,23,20,3,7,12,18,83,6,73,80,82,0]),([w6,w0,w18,w39,w1,w3],[15,3,1,48,23,2,16,8,12,10,19,4,71,76])]
noncomputable def s9_G5x25:=[([w2,w6,w1,w3,w90],[111,3,6,8,12,1,11,10,2,73,82,0]),([w20,w2,w6,w0,w5,w7],[7,6,5,4,1,83,3,23,12,121,101,0]),([w2,w0,w38,w1,w74,w4],[2,1,11,6,3,12,8,9,76,70,71,73,74]),([w2,w6,w0,w5,w24],[82,6,5,1,2,3,10,14,7,12,15,112,83,139,0]),([w209,w2,w0,w1,w73,w4],[1,2,3,12,27,5,102,13,7,15,78,70,74]),([w95,w2,w41,w1,w3,w4],[7,12,15,5,9,16,8,6,13,4,75,77]),([w14,w2,w6,w0,w5,w7],[7,4,5,6,1,2,3,14,18,8,12,99,147,72,0]),([w14,w2,w6,w0,w39,w3],[7,2,15,3,50,14,26,16,1,12,70,76]),([w225,w2,w0,w1,w3,w4],[2,1,5,6,7,8,25,12,75,76,74,16,37,70]),([w2,w0,w272,w1,w3,w4],[2,1,5,10,6,7,11,25,23,75,12,74,76,77])]
noncomputable def s9_G5x26:=[([w127,w2,w6,w1,w7,w3],[15,19,13,12,8,6,2,3,81]),([w19,w2,w6,w41,w3,w4],[7,8,6,5,11,15,16,9,13,12,10,44,4,70,77]),([w2,w6,w5,w8,w7],[1,4,13,14,6,5,8,2,82,12,17,111,83,130,135,0]),([w22,w2,w6,w5,w1,w7],[1,4,13,7,5,2,72,82,23,10,17,99,100,0]),([w6,w0,w97,w18,w1,w7],[3,6,4,71,114,19,73,81,79]),([w31,w2,w6,w1,w3,w50],[2,15,14,5,3,13,4,8,71,59,66,76,73]),([w15,w2,w6,w0,w39,w1],[1,3,11,17,10,2,8,77,23,19,12,15,137,71,72]),([w12,w2,w6,w0,w39,w1],[1,3,11,15,26,2,16,18,76,12,14,72,0]),([w16,w2,w6,w1,w30,w3],[1,11,9,4,18,7,2,71,6,10,20,12,75,73])]
noncomputable def s9_G5x27:=[([w51,w2,w0,w133,w25,w1],[2,6,20,1,3,11,12,72,5,37,23,9,71,104]),([w11,w0,w1,w99,w17,w3],[2,4,15,5,12,3,10,9,81,16,8,75,74]),([w45,w62,w2,w0,w3,w4],[12,10,7,5,1,18,6,9,17,15,55,4,75,74,70,78]),([w2,w0,w84,w5,w3,w4],[2,8,13,3,10,7,6,15,9,78,11,0]),([w2,w0,w84,w1,w7,w3],[2,7,6,13,8,10,4,5,81,79,76,78,74,0]),([w11,w2,w0,w38,w5,w1],[1,2,10,21,8,3,22,5,74,27,20,15,73,0])]
noncomputable def s9_G5x28:=[([w45,w14,w2,w6,w3,w4],[1,11,5,6,2,19,4,15,12,44,35,69,14,70,71]),([w32,w45,w2,w0,w3,w4],[7,12,5,4,1,14,3,13,9,15,6,71,81,74]),([w2,w0,w281,w1,w3,w4],[7,12,15,5,9,8,3,4,10,20,84,77]),([w2,w0,w286,w1,w3,w4],[7,5,4,12,6,3,14,1,9,20,75,84,86,74]),([w28,w2,w1,w86,w3,w4],[1,6,2,8,11,3,13,12,14,10,4,81]),([w6,w0,w5,w1,w17,w7],[4,18,2,1,3,5,7,12,20,83,15,82,72,79,0]),([w12,w37,w2,w0,w5,w4],[2,4,11,17,3,7,16,12,29,78,10,1,22,23,80,0]),([w78,w2,w0,w8,w7,w4],[1,8,13,6,5,17,25,21,72,14,0]),([w11,w2,w0,w1,w26,w4],[1,12,8,13,5,10,72,70,2,85,74]),([w32,w0,w137,w1,w3,w4],[1,2,4,24,6,74,72,78,23,73,71,76])]
noncomputable def s9_G5x29:=[([w36,w2,w6,w5,w1,w7],[4,24,2,1,12,3,8,19,81,6,11,80,79,82,0]),([w81,w2,w0,w5,w3,w4],[2,3,32,4,6,9,17,83,1,11,80,0]),([w19,w81,w2,w0,w3,w4],[1,2,3,4,6,5,11,15,16,9,78,32,67,30]),([w81,w2,w0,w1,w7,w3],[1,2,6,17,5,4,81,16,78,76,74,92,71,0]),([w106,w2,w6,w0,w1,w3],[6,1,2,3,11,4,7,16,10,76,23,8,12,81,104]),([w94,w2,w6,w0,w1,w7],[1,11,2,6,3,20,4,7,79,15,23,8,12,103,0]),([w14,w2,w0,w122,w3,w4],[7,2,5,4,1,11,17,3,23,72,12,70,77,76]),([w13,w2,w6,w5,w1,w7],[1,4,13,2,3,5,7,74,20,23,8,17,99,137,72,73,0]),([w9,w0,w1,w141,w3,w4],[2,7,13,8,3,9,10,14,1,29,70,80]),([w9,w0,w1,w140,w3,w4],[2,7,9,13,34,18,1,41,73,5,3,10,75,70,74,80])]
noncomputable def s9_G5x30:=[([w66,w2,w269,w1,w3,w4],[8,1,5,9,33,73,2,10]),([w2,w6,w1,w3,w88],[14,7,6,5,17,13,188,1,73,18,71,148,3,76,0]),([w2,w6,w5,w1,w23],[83,10,14,1,3,5,11,7,2,12,6,143,127,82,0]),([w31,w2,w6,w5,w1,w7],[1,13,14,2,4,20,3,7,126,8,6,83,0]),([w2,w65,w6,w39,w1,w3],[2,1,10,12,26,15,3,16,76])]
noncomputable def s9_G5x31:=[([w103,w14,w0,w18,w3,w4],[12,11,23,4,3,2,9,70,15,6,5,75,0]),([w10,w70,w0,w1,w3,w4],[2,1,4,11,9,15,25,72,19,23,6,30,80,77,76,0]),([w92,w2,w0,w5,w1,w7],[1,10,3,2,13,4,7,103,12,5,8,15,80,78,74,0]),([w224,w2,w1,w7,w3,w23],[1,8,6,3,13,20,73,15,10,12,74]),([w9,w13,w28,w1,w3,w4],[1,9,3,2,10,14,13,7,5,12,6,11,4,34,73,75,74]),([w9,w0,w117,w1,w3,w4],[1,10,6,3,11,7,12,14,2,9,28,74,79,71]),([w13,w2,w117,w1,w3,w4],[1,5,10,3,7,9,14,12,2,71,75,73]),([w32,w2,w6,w0,w5,w7],[7,6,5,18,2,1,4,3,128,8,12,82,0]),([w31,w2,w96,w1,w3,w4],[1,15,20,9,6,13,8,7,2,76,71,72])]
noncomputable def s9_G5x32:=[([w12,w2,w6,w21,w1,w7],[6,11,15,4,19,5,2,113,12,46,3,80,73]),([w10,w6,w0,w5,w1,w7],[4,2,1,5,3,7,8,30,10,20,6,79,78,80,0]),([w10,w6,w0,w39,w1,w3],[15,3,2,1,26,10,16,30,76,50,70,104,0]),([w0,w1,w141,w17,w3,w4],[2,13,7,3,25,8,14,10,70,80]),([w0,w1,w140,w17,w3,w4],[2,13,15,1,5,9,18,3,14,10,73,75,70]),([w78,w2,w6,w8,w3,w4],[1,9,8,6,4,15,13,21,17,2,58,10,47,25,77,0]),([w10,w0,w25,w1,w3],[104,73,11,1,71,5,9,15,75])]
noncomputable def s9_G5x33:=[([w45,w14,w2,w0,w3,w4],[12,11,4,7,14,1,5,3,15,2,72,70,0]),([w10,w0,w71,w1,w3],[104,3,5,71,9,92,1,7,2,82,77]),([w2,w0,w71,w5,w1,w3],[2,1,10,26,9,82,75,12,16,6,92,71,74,0]),([w2,w6,w0,w1,w3,w91],[7,6,11,5,17,10,2,81,77,71,79,0]),([w80,w2,w5,w8,w3,w4],[1,4,8,13,9,21,6,30,15,2,58,11,31,45,75,0]),([w2,w0,w114,w5,w1,w3],[2,1,26,82,104,75,12,74,71,79,76,0]),([w2,w67,w6,w0,w1,w7],[7,11,3,4,15,18,2,16,81,72,79,80]),([w150,w9,w0,w1,w3,w4],[1,6,11,10,2,3,7,13,14,78,12,4,70,84,71]),([w13,w28,w1,w17,w3,w4],[1,3,5,9,2,10,13,7,14,12,4,71,73,75]),([w9,w28,w1,w30,w3,w4],[8,2,1,6,11,3,13,14,4,16,10,75,71,74,79]),([w32,w2,w0,w98,w3,w4],[7,5,13,4,8,15,14,6,1,3,73,20,74])]
noncomputable def s9_G5x34:=[([w2,w0,w118,w1,w26],[82,90,2,10,3,22,73,74,1,7,76,79]),([w237,w2,w0,w1,w3,w4],[1,12,6,5,11,3,8,10,30,28,76,84,89]),([w235,w2,w0,w1,w3,w4],[1,12,6,8,4,9,10,11,32,24,5,75,84,89]),([w102,w2,w0,w5,w1,w4],[2,7,13,3,10,12,4,11,5,1,8,15,80,70,74,102]),([w197,w2,w0,w1,w3,w4],[1,12,6,8,4,18,13,9,5,77,75]),([w2,w0,w25,w1,w123],[82,11,1,12,72,16,92,76,73,74,80]),([w10,w12,w1,w8,w3,w4],[1,8,4,6,2,16,15,11,73,71,0]),([w212,w2,w0,w7,w24,w4],[7,8,2,13,6,5,15,72,18]),([w154,w2,w0,w3,w24,w4],[7,8,2,13,6,72,74,25])]
noncomputable def s9_G5x35:=[([w222,w2,w0,w71,w1,w3],[1,6,30,26,3,15,104,76,23,81,71]),([w2,w0,w25,w1,w26],[82,11,17,12,1,10,72,8,2,74,73,76]),([w70,w0,w18,w1,w3,w4],[1,2,11,23,9,18,4,15,75,6,19,17,77,78]),([w11,w2,w254,w0,w1,w4],[1,2,8,20,9,12,15,22,74]),([w32,w153,w2,w0,w3,w4],[2,1,5,8,14,12,3,6,15,16,37,71,78,81,74,72])]
noncomputable def s9_G5x36:=[([w11,w2,w83,w0,w1,w4],[5,2,1,8,9,15,12,22,74,72]),([w32,w2,w83,w0,w1,w4],[5,2,1,4,18,7,24,72,74,77,71]),([w32,w2,w68,w0,w1,w3],[14,2,1,5,9,7,18,24,4,73,76,71]),([w2,w6,w1,w7,w3,w90],[13,12,6,1,8,3,73]),([w11,w2,w0,w5,w27,w7],[2,10,9,12,1,5,98,48,15,34,80,78,72]),([w95,w2,w67,w0,w1,w4],[5,2,9,1,8,15,12,22,16,74]),([w151,w62,w2,w0,w3,w4],[12,10,1,5,2,3,14,15,9,17,55,70,75,74,81]),([w14,w0,w136,w18,w3,w4],[3,12,11,23,9,4,6,2,70,5,1,77,76])]
noncomputable def s9_G5x37:=[([w2,w6,w21,w5,w1,w7],[4,19,24,12,2,3,111,1,82,30,80,79,0]),([w11,w2,w0,w42,w3,w4],[1,12,15,22,5,9,13,8,4,10,0]),([w11,w2,w6,w1,w8,w3],[1,4,9,8,24,5,21,73,10,12,3,75]),([w9,w28,w5,w8,w3,w4],[1,8,13,14,21,10,2,16,4,34,11,45,71,75]),([w9,w78,w0,w8,w3,w4],[1,10,9,8,21,6,4,14,72,7,70]),([w9,w6,w0,w5,w1,w7],[4,1,2,18,3,7,8,12,6,11,80,81,72,79,0]),([w2,w69,w0,w5,w1,w7],[1,10,4,7,5,20,18,12,21,8,2,15,72,0])]
noncomputable def s9_G5x38:=[([w2,w0,w1,w3,w190,w4],[7,5,12,6,3,14,1,8,13,37,86,85,75,71,0]),([w46,w2,w0,w5,w7,w4],[1,6,5,9,3,2,78,22,30,27,83,0]),([w2,w0,w41,w5,w7,w4],[6,5,7,8,13,3,9,14,22,78,83,0]),([w101,w2,w6,w1,w8,w3],[1,4,5,8,24,9,15,21,73,10,6,12,3]),([w12,w2,w0,w25,w1,w3],[1,15,2,8,3,12,11,6,76,73,71,86,74]),([w2,w53,w0,w38,w5,w4],[7,11,17,27,2,21,22,3,74]),([w2,w6,w0,w5,w33,w7],[1,4,2,5,6,7,18,3,8,13,15,72,103,99,82,0]),([w2,w6,w0,w39,w33,w3],[1,26,2,10,18,15,3,16,13,76,72]),([w2,w6,w0,w1,w40,w7],[1,3,6,4,11,2,7,20,8,13,79,74,0]),([w2,w6,w0,w1,w315,w3],[1,6,11,3,2,16,10,7,76,48,8,13,81,79,74]),([w9,w61,w11,w0,w1,w4],[8,2,1,31,72,13,10,70,162])]
noncomputable def s9_G5x39:=[([w2,w6,w0,w85,w1,w7],[7,4,3,6,2,81,80,79,74,73,71]),([w13,w46,w2,w5,w3,w4],[1,10,14,13,3,26,2,12,17,52,5,78,71]),([w0,w38,w5,w1,w17,w4],[2,21,1,5,46,3,22,8,9,15,11,70,74]),([w9,w0,w38,w5,w1,w4],[2,21,1,11,3,27,22,7,49,74,6,71,102,0]),([w2,w38,w5,w1,w30,w4],[1,24,9,2,21,8,11,20,3,22,6,74,73]),([w13,w2,w38,w5,w1,w4],[1,2,21,24,9,8,5,49,3,22,17,71,74]),([w2,w6,w0,w97,w1,w7],[1,3,6,4,114,81,71,73]),([w129,w2,w6,w1,w7,w3],[14,13,1,8,2,3,5,6,73,56,17,11,82]),([w2,w53,w0,w33,w3,w4],[7,20,2,10,1,4,11,6,8,3,12,16,77,72,74]),([w2,w53,w0,w146,w3,w4],[7,20,2,1,6,12,11,8,3,5,72,16,74,76,70]),([w2,w70,w0,w33,w3,w4],[7,2,11,18,4,1,6,8,3,12,16,77,72,74])]
noncomputable def s9_D5:=(BN (BN (BN (BN (BN (BL s9_G5x0) (BN (BL s9_G5x1) (BL s9_G5x2))) (BN (BN (BL s9_G5x3) (BL s9_G5x4)) (BL s9_G5x5))) (BN (BN (BL s9_G5x6) (BL s9_G5x7)) (BN (BL s9_G5x8) (BN (BL s9_G5x9) (BL s9_G5x10))))) (BN (BN (BN (BL s9_G5x11) (BN (BL s9_G5x12) (BL s9_G5x13))) (BN (BN (BL s9_G5x14) (BL s9_G5x15)) (BL s9_G5x16))) (BN (BN (BL s9_G5x17) (BL s9_G5x18)) (BN (BL s9_G5x19) (BL s9_G5x20))))) (BN (BN (BN (BL s9_G5x21) (BN (BN (BL s9_G5x22) (BL s9_G5x23)) (BL s9_G5x24))) (BN (BN (BL s9_G5x25) (BL s9_G5x26)) (BN (BL s9_G5x27) (BL s9_G5x28)))) (BN (BN (BN (BN (BL s9_G5x29) (BL s9_G5x30)) (BL s9_G5x31)) (BN (BL s9_G5x32) (BL s9_G5x33))) (BN (BN (BL s9_G5x34) (BN (BL s9_G5x35) (BL s9_G5x36))) (BN (BN (BL s9_G5x37) (BL s9_G5x38)) (BL s9_G5x39))))))
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x1 : K true s9_T s9_t 4 s9_D4 s9_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x2 : K true s9_T s9_t 4 s9_D4 s9_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x3 : K true s9_T s9_t 4 s9_D4 s9_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x4 : K true s9_T s9_t 4 s9_D4 s9_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x5 : K true s9_T s9_t 4 s9_D4 s9_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x6 : K true s9_T s9_t 4 s9_D4 s9_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x7 : K true s9_T s9_t 4 s9_D4 s9_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x8 : K true s9_T s9_t 4 s9_D4 s9_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x9 : K true s9_T s9_t 4 s9_D4 s9_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x10 : K true s9_T s9_t 4 s9_D4 s9_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x11 : K true s9_T s9_t 4 s9_D4 s9_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x12 : K true s9_T s9_t 4 s9_D4 s9_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x13 : K true s9_T s9_t 4 s9_D4 s9_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x14 : K true s9_T s9_t 4 s9_D4 s9_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x15 : K true s9_T s9_t 4 s9_D4 s9_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x16 : K true s9_T s9_t 4 s9_D4 s9_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x17 : K true s9_T s9_t 4 s9_D4 s9_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x18 : K true s9_T s9_t 4 s9_D4 s9_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x19 : K true s9_T s9_t 4 s9_D4 s9_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x20 : K true s9_T s9_t 4 s9_D4 s9_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x21 : K true s9_T s9_t 4 s9_D4 s9_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x22 : K true s9_T s9_t 4 s9_D4 s9_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x23 : K true s9_T s9_t 4 s9_D4 s9_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x24 : K true s9_T s9_t 4 s9_D4 s9_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x25 : K true s9_T s9_t 4 s9_D4 s9_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x26 : K true s9_T s9_t 4 s9_D4 s9_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x27 : K true s9_T s9_t 4 s9_D4 s9_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x28 : K true s9_T s9_t 4 s9_D4 s9_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x29 : K true s9_T s9_t 4 s9_D4 s9_G5x29 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x30 : K true s9_T s9_t 4 s9_D4 s9_G5x30 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x31 : K true s9_T s9_t 4 s9_D4 s9_G5x31 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x32 : K true s9_T s9_t 4 s9_D4 s9_G5x32 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x33 : K true s9_T s9_t 4 s9_D4 s9_G5x33 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x34 : K true s9_T s9_t 4 s9_D4 s9_G5x34 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x35 : K true s9_T s9_t 4 s9_D4 s9_G5x35 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x36 : K true s9_T s9_t 4 s9_D4 s9_G5x36 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x37 : K true s9_T s9_t 4 s9_D4 s9_G5x37 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x38 : K true s9_T s9_t 4 s9_D4 s9_G5x38 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x39 : K true s9_T s9_t 4 s9_D4 s9_G5x39 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x0) (LN (LL s9_B s9_W s9_I4 s9_C5x1) (LL s9_B s9_W s9_I4 s9_C5x2))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x3) (LL s9_B s9_W s9_I4 s9_C5x4)) (LL s9_B s9_W s9_I4 s9_C5x5))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x6) (LL s9_B s9_W s9_I4 s9_C5x7)) (LN (LL s9_B s9_W s9_I4 s9_C5x8) (LN (LL s9_B s9_W s9_I4 s9_C5x9) (LL s9_B s9_W s9_I4 s9_C5x10))))) (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x11) (LN (LL s9_B s9_W s9_I4 s9_C5x12) (LL s9_B s9_W s9_I4 s9_C5x13))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x14) (LL s9_B s9_W s9_I4 s9_C5x15)) (LL s9_B s9_W s9_I4 s9_C5x16))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x17) (LL s9_B s9_W s9_I4 s9_C5x18)) (LN (LL s9_B s9_W s9_I4 s9_C5x19) (LL s9_B s9_W s9_I4 s9_C5x20))))) (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x21) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x22) (LL s9_B s9_W s9_I4 s9_C5x23)) (LL s9_B s9_W s9_I4 s9_C5x24))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x25) (LL s9_B s9_W s9_I4 s9_C5x26)) (LN (LL s9_B s9_W s9_I4 s9_C5x27) (LL s9_B s9_W s9_I4 s9_C5x28)))) (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x29) (LL s9_B s9_W s9_I4 s9_C5x30)) (LL s9_B s9_W s9_I4 s9_C5x31)) (LN (LL s9_B s9_W s9_I4 s9_C5x32) (LL s9_B s9_W s9_I4 s9_C5x33))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x34) (LN (LL s9_B s9_W s9_I4 s9_C5x35) (LL s9_B s9_W s9_I4 s9_C5x36))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x37) (LL s9_B s9_W s9_I4 s9_C5x38)) (LL s9_B s9_W s9_I4 s9_C5x39))))))
noncomputable def s9_G6x0:=[([w12,w2,w0,w1,w27,w3,w4],[12,14,4,16,15,1,11,70,5,53,7,46,17,6,18,74,84,75,88,0]),([w2,w6,w5,w8,w3,w4],[1,9,4,13,8,21,6,2,15,82,121,99,12,10,17,111,130,83,135,0]),([w22,w2,w6,w5,w1,w3,w4],[1,4,13,9,2,21,7,82,75,99,28,10,17,100,0]),([w16,w20,w2,w6,w0,w1,w3],[1,11,9,7,4,10,5,73,71,12,15,93,70,75]),([w16,w2,w0,w172,w1,w3,w4],[1,12,8,5,9,2,15,73,41,55,75]),([w2,w53,w0,w38,w1,w3,w4],[7,11,27,2,17,20,12,73,25,71,76,16,75,88,0]),([w16,w131,w2,w0,w1,w3,w4],[1,2,8,11,12,9,15,10,25,4,3,42,20,75,85,74]),([w6,w0,w97,w18,w1,w3,w4],[3,6,9,4,71,19,114,81,77,78,76,0]),([w19,w28,w2,w6,w0,w1,w3],[1,8,41,2,4,10,11,3,40,6,9,28,22,19,45,109,47,73,86]),([w19,w2,w6,w0,w5,w1,w4],[1,2,4,8,11,5,82,16,72,29,12,10,28,47,85,80]),([w16,w2,w0,w171,w1,w3,w4],[1,2,8,5,12,15,3,10,18,144,6,14,11,42,74]),([w16,w161,w2,w0,w1,w3,w4],[1,12,8,20,2,15,73,145,4,3,74,76,122,70]),([w0,w1,w143,w7,w3,w4],[72,81,2,3,7,13,15,74,73,76,71,70,84,0]),([w2,w0,w1,w314,w7,w3,w4],[1,6,3,8,13,74,7,72,76,11,85,71,77])]
noncomputable def s9_G6x1:=[([w2,w0,w1,w73,w4],[70,2,4,13,1,3,5,83,7,102,74,27,75,78,85,0]),([w2,w0,w285,w1,w3,w4],[78,2,3,6,24,1,9,4,76,7,81,84,74,77,70,75]),([w2,w0,w85,w1,w7,w4],[81,2,3,6,24,80,14,9,74,78,18,71,70,0]),([w127,w2,w0,w1,w3,w4],[78,3,13,12,8,32,14,15,5,9,6,4,18,20,84,77,75,70,81]),([w51,w2,w0,w1,w26,w4],[102,17,70,10,24,2,9,38,74,83,4,72,77]),([w250,w2,w0,w1,w26,w4],[102,17,24,38,2,70,4,9,74,8,83,77]),([w203,w2,w0,w1,w26,w4],[102,12,14,70,4,17,9,90,83,74,77,96]),([w22,w15,w2,w0,w5,w1,w4],[7,10,4,1,9,11,14,72,70,21,17,91,71,77]),([w15,w162,w2,w0,w1,w3,w4],[1,17,8,2,20,122,3,72,76,5,19,15,74,77,71]),([w15,w2,w6,w0,w5,w1,w4],[1,3,11,4,8,2,20,9,83,16,29,19,6,22,133,77,80,72,0]),([w15,w131,w2,w0,w1,w3,w4],[1,3,10,8,4,17,2,11,31,9,19,15,43,20,77,86,76]),([w16,w14,w2,w6,w0,w1,w3],[8,9,2,1,11,82,73,5,28,12,75,0]),([w12,w2,w262,w0,w1,w3,w4],[15,12,4,3,14,16,39,11,2,74,8,5,6,84,73,0]),([w12,w2,w6,w0,w5,w1,w4],[1,11,3,9,2,4,8,77,16,29,19,46,12,14,28,6,22,86,83,76,0])]
noncomputable def s9_G6x2:=[([w79,w2,w0,w1,w26,w4],[90,73,5,17,70,10,2,14,77,74,96,0]),([w2,w0,w1,w309,w4],[78,73,2,3,7,5,70,81,86]),([w2,w0,w277,w1,w3,w4],[78,3,10,6,2,74,8,12,72,71,1,84,85,76]),([w2,w0,w1,w26,w4],[70,73,2,7,17,10,8,1,12,5,86,74,72]),([w2,w0,w5,w1,w26,w4],[72,10,1,70,13,9,2,8,4,74,7,17,73,83,0]),([w252,w0,w1,w3,w4],[70,73,1,3,78,71,5,77,84,86]),([w2,w0,w1,w182,w4],[70,73,2,7,15,10,8,16,1,12,5,74,86]),([w20,w2,w6,w0,w1,w7,w3],[1,20,4,7,6,5,14,8,15,73,71,12,93,101,76,0]),([w0,w137,w1,w3,w4],[70,73,1,3,78,71,5,77,84]),([w15,w0,w5,w1,w17,w4],[83,4,72,1,10,8,3,2,12,9,43,46,20,22,80,70,0]),([w15,w2,w5,w1,w30,w4],[83,4,72,1,24,10,8,11,3,2,12,6,20,22,77,0]),([w2,w0,w5,w33,w3,w4],[70,2,4,13,9,1,6,10,8,3,18,121,7,15,77,103,75,153,0]),([w14,w2,w6,w0,w5,w3,w4],[7,3,36,9,2,4,8,77,1,22,6,12,14,16,28,11,99,70,72,76,0]),([w2,w0,w1,w181,w4],[73,70,2,7,13,3,25,8,5,10,74]),([w13,w2,w0,w5,w1,w26,w4],[1,10,14,7,13,72,8,83,4,17,29,70,0]),([w2,w65,w0,w5,w1,w3,w4],[1,10,4,9,7,12,70,75,31,15,18,77,80,115,167,74,0]),([w2,w0,w5,w1,w23,w4],[83,1,10,3,5,14,13,7,137,31,11,6,138,74,75,70,86,0]),([w31,w2,w0,w5,w1,w7,w4],[7,20,3,8,14,13,9,31,126,1,6,18,4,74,72,83,87,0]),([w2,w65,w0,w39,w1,w3,w4],[1,10,26,3,15,12,18,31,72,74,42,70,77,87,0]),([w31,w2,w0,w55,w1,w3,w4],[1,15,14,3,4,5,7,13,74,9,6,40,18,72,126,183,0])]
noncomputable def s9_G6x3:=[([w245,w0,w1,w3,w4],[71,5,79,3,80,1,4,9,75,77,70]),([w60,w2,w0,w1,w3,w4],[90,14,12,70,4,9,3,7,22,76,85,83,78,75,0]),([w60,w2,w0,w5,w1,w3,w4],[10,7,12,14,13,78,9,70,90,4]),([w2,w0,w21,w55,w1,w3,w4],[15,5,4,18,3,7,12,9,71,19,1,2,20,6,11,10,84,77,75,0]),([w2,w0,w21,w5,w1,w7,w4],[20,3,14,9,12,78,24,80,1,18,73,74,87,70,0]),([w36,w2,w0,w55,w1,w3,w4],[3,5,14,1,12,15,4,72,7,2,51,9,71,20,6,11,10,18,74,76,87,84,77,0]),([w36,w2,w0,w5,w1,w7,w4],[20,3,14,9,12,80,24,78,7,18,74,73,72,87,70,0]),([w48,w2,w6,w0,w5,w1,w4],[3,39,9,1,5,2,4,82,8,16,29,7,12,10,28,6,80,79,72]),([w14,w49,w2,w6,w0,w1,w3],[11,5,1,6,7,73,92,14,76,9,70,71]),([w0,w282,w1,w3,w4],[70,73,1,78,75,71,5,77,84]),([w258,w0,w1,w3,w4],[71,70,2,78,1,81,75,5,84,85]),([w106,w2,w0,w1,w3,w4],[72,1,2,151,15,3,74,7,12,14,71,84,76,104,0]),([w20,w2,w6,w0,w5,w3,w4],[7,9,6,4,1,15,3,83,121,77,29,12,11,101,0]),([w14,w2,w6,w0,w1,w7,w3],[1,2,4,5,8,6,14,73,7,18,12,16,76,147,72,93,0]),([w2,w132,w0,w5,w1,w3,w4],[1,4,2,10,9,117,70,14,75,78,74,71,77]),([w107,w2,w0,w5,w1,w3,w4],[10,7,2,14,101,70,9,4,75,78,74,87,71,0]),([w9,w13,w0,w1,w3,w4],[90,14,7,9,10,1,72,13,4,3,6,49,22,79,73,0]),([w9,w0,w5,w1,w7,w4],[98,2,13,7,72,8,3,9,1,74,14,80,81,70,0]),([w13,w2,w0,w5,w1,w7,w4],[7,3,9,14,8,5,13,72,1,20,17,18,74,137,73,91,0]),([w207,w2,w0,w39,w1,w3,w4],[1,10,15,14,26,3,16,74,7,72,13,5,70,71])]
noncomputable def s9_G6x4:=[([w2,w0,w1,w7,w3,w90,w4],[13,6,1,8,3,12,14,73,78,0]),([w13,w2,w0,w1,w27,w3,w4],[10,5,13,14,9,1,32,72,4,70,43,3,77,80,0]),([w2,w0,w5,w1,w27,w7,w4],[13,2,18,9,5,80,78,72,70,79,87,0]),([w229,w2,w0,w1,w3,w4],[73,15,1,72,12,2,74,71,3,84,76,70]),([w19,w2,w6,w0,w8,w3,w4],[1,6,5,11,15,3,8,7,4,109,77,9,13,47,157,94]),([w11,w2,w0,w1,w8,w3,w4],[1,5,8,9,13,10,75,73,7,20,3,76,87,71,0]),([w15,w2,w0,w1,w26,w4],[73,17,1,8,74,4,12,2,90,21,14,10,70,71,72]),([w2,w0,w133,w1,w3,w4],[72,1,2,15,14,8,12,74,6,7,3,104,70,11,77,76,150]),([w2,w0,w275,w1,w3,w4],[73,72,1,12,2,5,9,15,76,6,84,89]),([w2,w0,w172,w1,w3,w4],[73,1,5,8,12,9,15,2,10,18,3,31,21,41,84,89,74,86]),([w206,w15,w2,w0,w1,w3,w4],[1,3,4,8,2,11,10,17,80,6,14,16,5,19,15,43,20,77,122,78]),([w162,w2,w0,w1,w3,w4],[72,1,2,12,15,8,11,18,3,76,7,5,73,10,71,84,122]),([w131,w2,w0,w1,w3,w4],[1,2,3,11,10,8,31,25,9,4,20,18,15,7,21,77,86,75,85,84,89]),([w11,w2,w0,w5,w1,w7],[72,13,1,12,38,8,3,14,5,9,98,7,20,15,74,0]),([w2,w0,w171,w1,w3,w4],[71,3,10,6,14,2,1,8,5,21,74,72,144,70,85]),([w161,w2,w0,w1,w3,w4],[73,7,15,74,20,12,2,3,1,11,10,14,70,72,21,84,145])]
noncomputable def s9_G6x5:=[([w46,w2,w0,w5,w1,w3,w4],[10,1,2,14,7,9,70,75,80,4,78,74,87,92,71,0]),([w2,w54,w0,w1,w27,w3,w4],[12,5,9,14,16,15,1,4,70,53,7,13,11,10,17,6,18,84,75,77,0]),([w31,w2,w0,w1,w27,w3,w4],[5,14,4,15,1,13,9,32,17,20,2,77,53,7,6,18,89,0]),([w2,w6,w0,w84,w1,w3,w4],[7,15,5,11,6,2,4,81,71,17,9,97]),([w2,w0,w1,w3,w91,w4],[78,2,6,13,17,5,8,7,11,10,72,77,71,81,0]),([w66,w2,w0,w3,w4],[71,73,3,7,5,11,8,10,14,72,77,0]),([w101,w2,w0,w1,w8,w3,w4],[1,5,8,9,13,6,10,72,70,4,7,33,2,20,3,15,71,76,129,0]),([w100,w2,w0,w1,w3,w4],[74,15,8,4,13,18,12,1,6,39,2,7,3,124,72,85,70,84,76]),([w6,w0,w5,w1,w17,w3,w4],[1,2,4,3,9,8,12,75,10,19,16,28,15,5,29,22,70,74,80,71,79,81,0]),([w31,w61,w2,w0,w1,w3,w4],[1,31,8,15,18,3,7,74,72,6,9,4,14,37,76,106,0])]
noncomputable def s9_G6x6:=[([w12,w2,w0,w21,w1,w3,w4],[6,14,4,11,3,7,12,15,26,88,77,2,74]),([w2,w259,w0,w1,w3,w4],[73,7,6,78,2,24,74,76,1,11,70,75,84,81]),([w2,w83,w0,w1,w7,w4],[81,2,3,24,74,73,78,6,80,14,18,70,0]),([w2,w6,w1,w30,w3,w4],[71,3,9,6,4,1,13,11,2,8,20,99,7,12,75,151,77,116,0]),([w2,w0,w72,w5,w1,w3,w4],[1,10,12,14,7,9,70,75,31,28,4,6,73,71,92,74,86]),([w2,w0,w72,w39,w1,w3,w4],[1,10,26,3,15,14,12,31,72,74,28,70,73,71,87]),([w31,w111,w2,w0,w1,w3,w4],[6,13,15,5,7,27,74,120,76,8,9,4,26,3,37]),([w129,w2,w0,w1,w7,w3,w4],[1,13,8,3,21,14,5,18,73,74,6,35,17,11,10,37,70,0])]
noncomputable def s9_G6x7:=[([w109,w2,w0,w21,w1,w3,w4],[10,17,20,4,3,7,12,11,77,90,23,2,33,164,89,74]),([w93,w2,w0,w21,w1,w3,w4],[15,4,18,3,11,7,12,26,71,5,19,1,2,24,74,72,77]),([w28,w2,w1,w42,w3,w4],[108,9,73,1,8,14,71,10,6,2,16,77,0]),([w93,w36,w2,w0,w1,w3,w4],[3,4,18,15,11,1,12,8,72,74,5,7,2,51,24,77,71,106,0]),([w2,w0,w274,w1,w3,w4],[78,3,10,6,2,74,26,21,4,27,71,80,75,85,76]),([w2,w34,w41,w1,w3,w4],[78,6,10,17,4,7,2,9,13,5,71,72,26,8,73,0]),([w2,w253,w0,w1,w3,w4],[78,2,3,76,72,10,1,15,81,7,74,71,77,84,70]),([w2,w67,w0,w1,w7,w4],[81,3,2,72,13,14,80,74,15,71,70,0]),([w14,w2,w6,w1,w8,w3,w4],[7,11,4,5,1,9,82,8,77,12,14,0]),([w22,w2,w25,w1,w3,w4],[82,72,1,2,12,8,11,5,3,71,75]),([w16,w219,w2,w0,w1,w3,w4],[1,2,8,9,20,12,15,10,122,6,14,16,5,3,42,81,79,75]),([w2,w6,w0,w135,w1,w3,w4],[1,5,6,11,3,8,2,4,19,31,41,28,81,71,74,0]),([w31,w64,w2,w1,w3,w4],[73,15,1,8,74,2,21,24,5,31,6,57,76,13,4,71,0])]
noncomputable def s9_G6x8:=[([w81,w2,w0,w1,w3,w4],[92,5,17,71,9,4,2,1,16,74,86,82,81,75,0]),([w128,w2,w0,w1,w7,w3,w4],[12,6,1,8,13,15,5,78,2,81,0]),([w2,w6,w0,w5,w8,w3,w4],[1,9,6,4,83,15,7,8,13,17,11,94,77,130,0]),([w2,w6,w0,w1,w44,w3,w4],[1,3,6,9,2,4,71,94,19,12,74,79,77,76,0]),([w2,w6,w0,w1,w74,w3,w4],[1,3,6,9,2,4,8,103,19,12,10,28,11,81,74,70,79,77,71,76,0]),([w2,w6,w0,w1,w33,w7,w3],[7,2,5,4,1,18,6,8,73,103,13,82,72,93,0]),([w2,w0,w1,w40,w3,w4],[1,2,24,6,11,10,3,8,9,4,116,103,7,36,84,89,39,38,75,77,0]),([w2,w0,w5,w1,w40,w3,w4],[2,1,13,4,10,8,9,3,19,78,6,11,29,70,80,77,0]),([w2,w0,w1,w75,w3,w4],[71,3,9,6,76,13,11,8,2,1,116,19,77,84,75,74]),([w2,w0,w5,w1,w75,w3,w4],[2,1,13,4,8,9,3,116,19,6,11,29,10,78,76,71,80,75,103,74,0])]
noncomputable def s9_G6x9:=[([w2,w0,w35,w1,w185,w3,w4],[13,1,11,12,5,27,3,4,81,14,15,70]),([w226,w2,w0,w1,w3,w4],[70,72,10,11,5,1,14,2,12,71,27,75,76,85]),([w20,w2,w0,w26,w3,w4],[83,73,1,3,17,8,14,10,2,19,70,77]),([w6,w0,w1,w17,w3,w4],[81,3,5,36,7,46,2,202,71,4,82,9,75,79,0]),([w2,w6,w5,w1,w30,w3,w4],[1,4,24,2,8,3,99,74,116,13,7,12,10,11,71,75,77,0]),([w11,w2,w6,w0,w5,w1,w3],[1,10,2,4,8,22,9,75,28,3,48,19,12,16,15,5,29,85,82,74,0])]
noncomputable def s9_G6x10:=[([w2,w6,w0,w1,w124,w3,w4],[7,3,9,2,4,15,81,71,77,80,74,79,72,70,78,76,0]),([w77,w2,w0,w25,w1,w3],[82,72,12,1,14,71,2,11,5,75,92,76,95,0]),([w52,w2,w0,w25,w1,w3],[104,12,71,11,36,3,4,39,76,82,9,73,75]),([w6,w0,w18,w5,w1,w3,w4],[1,3,9,2,4,8,12,77,23,19,16,28,6,11,29,22,71,80,70,78,79,76,0]),([w19,w6,w0,w18,w1,w3,w4],[1,8,2,4,3,5,11,82,6,9,12,23,28,47,77,71,80,0]),([w14,w2,w0,w1,w33,w3,w4],[7,11,2,4,1,5,82,9,77,28]),([w2,w6,w0,w1,w7,w3,w24],[1,2,14,5,7,6,8,119,25,76,12,16,11,4,73,88,0]),([w10,w12,w0,w1,w3,w4],[114,15,3,8,113,1,16,77,19,4,11,71,0]),([w11,w2,w0,w117,w1,w3,w4],[8,22,9,1,15,20,12,10,3,5,76,14,7,77,87])]
noncomputable def s9_G6x11:=[([w45,w28,w2,w1,w3,w4],[108,9,1,5,2,3,12,14,13,26,10,16,81,71,4,34]),([w110,w2,w1,w8,w3,w4],[108,73,1,72,12,5,19,75,76]),([w2,w0,w1,w3,w193,w4],[73,72,1,12,17,13,8,6,5,2,11,10,14,3,84,89]),([w2,w0,w26,w8,w4],[70,73,7,8,13,10,17,21,14,2,9,77,74]),([w20,w2,w0,w5,w7,w4],[72,1,2,31,5,6,8,22,9,14,3,7,83,13,101,78,91,130,0]),([w19,w2,w6,w8,w3,w4],[82,1,4,11,5,6,8,2,99,15,9,13,12,10,157,109,0]),([w2,w0,w1,w3,w88,w4],[73,7,6,20,17,24,1,14,190,21,148,70,31,3,18,75,189,0]),([w14,w2,w6,w0,w25,w1,w3],[7,11,5,1,6,73,8,82,12,28,9,71,0])]
noncomputable def s9_G6x12:=[([w2,w0,w1,w305,w3,w4],[78,2,3,13,1,4,74,81,7,15,84,9,76,75,71,77]),([w2,w0,w1,w124,w7,w4],[81,2,3,13,80,14,9,74,15,78,18,70,71,0]),([w76,w2,w0,w1,w8,w3,w4],[8,5,4,1,14,9,13,6,15,7,33,31,20,25,77,75,74]),([w15,w2,w0,w5,w56,w4],[8,4,7,11,14,17,2,21,29,3,74,72,195,6,78,70,80,123]),([w32,w61,w2,w0,w3,w4],[72,1,2,8,3,12,14,15,25,6,56,74,7,9,70,0])]
noncomputable def s9_G6x13:=[([w2,w29,w0,w85,w1,w3,w4],[1,10,14,2,9,70,7,80,8,75,71,4,74,77]),([w2,w6,w0,w85,w1,w3,w4],[7,3,6,9,2,4,71,80,81,74,79,77,76,0]),([w46,w2,w0,w1,w7,w3,w4],[1,6,17,2,5,81,27,76,78,7,71,92,74,0]),([w2,w0,w279,w1,w3,w4],[81,3,11,9,6,2,7,76,8,13,1,77,71,75,86,74]),([w2,w0,w41,w1,w7,w3,w4],[6,7,8,13,5,14,15,20,72,71,73,76,81,0]),([w2,w6,w0,w1,w8,w7,w3],[7,20,4,8,6,14,15,73,71,13,94,95,88,0]),([w28,w2,w5,w1,w8,w3,w4],[1,8,13,14,10,21,2,9,108,75,4,6,45,154,97]),([w15,w2,w53,w0,w5,w4],[83,4,8,17,10,72,1,2,11,3,12,9,22,70,0]),([w0,w18,w5,w1,w3,w4],[78,2,4,24,48,1,3,9,199,70,83,23,77,80,0]),([w2,w6,w0,w97,w1,w3,w4],[1,3,6,9,114,71,81,74,77,76,0]),([w19,w10,w6,w0,w1,w3,w4],[8,1,16,4,3,5,11,2,6,9,76,19,30,10,28,47,22,79,78,0]),([w158,w2,w0,w1,w7,w3,w4],[17,7,8,6,2,78,81,3,74,79,76,71,0]),([w2,w0,w280,w1,w7,w3,w4],[1,3,6,13,120,78,76,27,74,81,77])]
noncomputable def s9_G6x14:=[([w218,w2,w0,w1,w3,w4],[90,14,70,11,5,100,3,10,71,77]),([w2,w6,w21,w5,w1,w3,w4],[19,4,24,2,12,3,9,82,1,32,30,10,79,111,80,0]),([w2,w0,w1,w86,w3,w4],[94,14,12,70,9,10,4,3,6,1,11,76,85,78,75,0]),([w2,w0,w5,w1,w86,w3,w4],[1,13,4,12,10,9,78,70,94,14]),([w58,w2,w0,w1,w27,w3,w4],[11,14,4,15,1,13,25,9,20,32,75,77,3,89,79,0]),([w80,w2,w6,w1,w8,w3,w4],[8,11,1,6,5,15,4,9,71,77,0]),([w16,w15,w2,w0,w5,w1,w4],[8,9,2,1,12,20,10,11,21,70,72,22,160,73,0]),([w16,w15,w2,w0,w39,w1,w4],[1,9,2,8,20,12,15,11,3,10,76,22,72,42,70,73]),([w19,w14,w2,w6,w0,w3,w4],[1,5,11,6,8,2,4,3,15,77,9,82,19,12,14,28,76,0]),([w9,w6,w0,w5,w1,w3,w4],[1,2,4,3,9,8,19,12,75,10,16,28,6,11,29,22,80,81,74,79,0]),([w13,w0,w1,w17,w3,w4],[72,1,10,5,7,3,4,14,13,9,83,43,22,80,81,73,70,0]),([w132,w0,w5,w1,w17,w3,w4],[4,10,9,3,2,78,70,75,7,14,80,74,71,117,0]),([w107,w0,w5,w1,w17,w3,w4],[10,2,4,9,70,7,78,75,1,101,14,80,74,140,71,0]),([w0,w5,w1,w17,w7,w4],[72,13,1,2,3,20,9,14,140,7,74,5,80,70,83,78,0]),([w13,w2,w0,w1,w17,w3,w4],[10,17,9,13,14,3,5,4,80,70,24,75,43,77,0]),([w2,w0,w5,w1,w17,w7,w4],[13,2,18,9,80,78,5,72,70,81,87,0]),([w9,w0,w1,w30,w3,w4],[94,14,3,1,4,9,75,11,13,8,6,71,79,0]),([w13,w2,w0,w1,w30,w3,w4],[1,10,3,9,7,14,83,4,75,29]),([w2,w0,w5,w1,w30,w7,w4],[1,14,9,3,7,20,13,8,72,116,6,83,73,91,0]),([w0,w1,w143,w3,w4],[70,2,78,81,1,71,75,5,84]),([w2,w69,w0,w5,w1,w3,w4],[1,4,12,10,9,7,3,8,87,2,75,21,31,15,5,29,74,77,0]),([w2,w0,w39,w1,w145,w3,w4],[1,10,26,15,3,14,16,74,13,11,72,77,0])]
noncomputable def s9_G6x15:=[([w2,w0,w5,w42,w3,w4],[94,14,12,1,10,9,70,6,4,13,78,3,22,77,83,0]),([w2,w0,w1,w300,w3,w4],[78,2,10,4,3,1,74,6,8,12,7,70,75,77,85,76]),([w2,w0,w1,w186,w3,w4],[1,2,6,3,13,5,14,9,4,7,74,12,15,18,76,20,11,10,84,89,75,77]),([w2,w0,w1,w44,w7,w4],[74,6,13,8,14,20,1,2,15,9,7,94,12,3,18,79,70,71,129,0]),([w2,w0,w1,w313,w3,w4],[71,3,10,6,74,2,9,12,70,7,8,86,76,84]),([w19,w20,w2,w6,w0,w3,w4],[1,11,5,6,15,7,4,2,17,9,174,3,8,12,10,44,77,70,101]),([w2,w0,w1,w74,w3,w4],[70,2,4,74,6,10,9,1,7,3,12,8,75,16,77,103,84,76]),([w2,w6,w0,w5,w33,w3,w4],[1,9,2,4,36,8,3,19,6,13,77,103,10,28,15,11,22,70,75,99,76,0]),([w2,w6,w0,w1,w40,w3,w4],[1,3,6,9,11,4,2,8,19,81,13,10,28,71,79,75,0]),([w2,w0,w5,w7,w24,w4],[1,2,13,5,6,14,3,8,7,74,112,12,119,15,78,72,70,0]),([w2,w0,w1,w312,w3,w4],[72,1,10,71,3,6,2,74,12,8,84,77,76]),([w61,w2,w0,w1,w3,w23,w4],[8,1,13,3,11,5,15,10,6,41,7,76,14,71,73,137,106,0]),([w2,w0,w55,w3,w24,w4],[72,1,2,13,7,14,3,15,112,6,25,12,74,11,10,76,0]),([w2,w0,w276,w1,w7,w3,w4],[1,3,6,8,31,74,76,7,11,10,37,86,85,71,77])]
noncomputable def s9_G6x16:=[([w2,w0,w1,w73,w3,w4],[78,2,10,3,74,4,26,27,70,12,80,22,75,83,85,76]),([w127,w2,w0,w1,w7,w3,w4],[15,7,8,12,6,13,14,78,3,81,0]),([w2,w0,w71,w1,w3,w4],[81,3,11,6,5,2,7,76,27,16,9,26,82,71,84,75,86,74]),([w2,w82,w6,w0,w1,w3],[71,3,9,11,79,2,76,15,81,16,70,75,78,82,0]),([w51,w2,w0,w116,w1,w4],[71,3,10,72,2,5,12,74,6,40,1,27]),([w2,w6,w0,w116,w1,w3,w4],[1,6,3,8,2,5,4,71,101,19,12,74,40,79,77,76]),([w64,w2,w0,w5,w1,w4],[83,1,10,14,2,21,127,7,74,70,13,75,4,11,6,80,73,107]),([w13,w15,w2,w0,w5,w1,w4],[7,10,4,8,3,83,72,14,29,17,77,0]),([w15,w2,w0,w39,w1,w4],[74,15,10,8,2,21,9,1,14,3,127,7,70,71,72,63,80,77,0]),([w2,w6,w0,w134,w1,w3,w4],[1,6,3,5,8,2,4,16,19,12,72,74,14,28,11,40,81,76,0]),([w12,w2,w0,w5,w1,w4],[74,16,4,21,18,9,1,39,3,7,127,11,70,6,64,77,88,0]),([w11,w2,w6,w0,w1,w3],[76,9,8,20,2,4,3,15,38,7,10,1,16,87,71,64,75,74,0]),([w2,w0,w5,w1,w7,w50,w4],[13,2,3,18,78,80,156,14,74,76,70,0]),([w2,w0,w55,w1,w3,w50,w4],[2,13,8,3,5,18,15,12,74,6,39,38,14,37,4,76,156,89,72])]
noncomputable def s9_G6x17:=[([w157,w2,w34,w0,w1,w3,w4],[10,1,26,14,17,6,2,9,12,5,78,71]),([w2,w0,w1,w87,w7,w3],[78,2,3,13,79,5,4,76,15,81,20,70,71,0]),([w37,w2,w54,w0,w1,w3,w4],[2,5,4,7,15,18,9,73,1,6,12,54,13,70,11,10,17,16,74,88,76,84,75,0]),([w2,w0,w84,w1,w3,w4],[97,5,71,15,4,11,2,13,9,19,10,74,86,81,77,0]),([w2,w0,w5,w24,w4],[70,2,112,1,5,6,7,10,13,3,74,15,83,118,0]),([w58,w2,w0,w1,w144,w3,w4],[11,15,4,3,14,13,20,9,24,79,89,25,75,77,0]),([w2,w54,w0,w1,w3,w50,w4],[6,3,8,2,5,12,76,15,74,13,39,38,16,9,37,113,73,89]),([w31,w2,w0,w1,w3,w50,w4],[6,5,14,13,8,3,15,20,73,79,24,59,60,9,37,89,74,80,133,0])]
noncomputable def s9_G6x18:=[([w2,w0,w119,w1,w7,w3],[78,2,3,6,24,79,20,4,76,81,73,71,70,0]),([w2,w83,w0,w5,w1,w4],[70,2,4,10,80,3,74,12,78,73,22,71,83,0]),([w81,w2,w6,w0,w1,w3,w4],[11,1,15,5,6,2,4,81,71,17,9,92]),([w11,w2,w0,w5,w27,w3,w4],[2,1,13,3,98,12,27,72,15,34,5,70,0]),([w2,w67,w34,w0,w1,w4],[71,3,10,72,2,74,12,80,22,70,81,0]),([w2,w82,w0,w1,w7,w3],[78,3,2,76,72,13,81,79,15,5,20,71,70,0]),([w2,w0,w1,w7,w3,w91,w4],[2,6,7,8,13,15,5,78,81,0]),([w2,w0,w1,w47,w7,w3],[76,24,6,8,2,5,18,1,3,4,97,7,15,20,124,70,79,71,0]),([w2,w0,w1,w139,w26,w4],[73,7,3,25,12,8,13,5,14,74,1,2,18,10,70,102,72,155,0]),([w106,w2,w0,w25,w1,w3,w4],[1,12,6,8,3,72,26,76,11,73,71]),([w9,w15,w0,w5,w1,w4],[72,10,1,4,8,21,11,3,2,9,80,74,7,29,49,22,83,0]),([w13,w15,w2,w5,w1,w4],[72,10,1,24,14,3,2,12,8,43,4,49,7,9,83,74,17,22,0]),([w16,w2,w0,w1,w30,w3,w4],[1,11,13,8,9,10,7,72,73,6,20,71,167,76,0]),([w2,w0,w173,w1,w3,w4],[71,72,1,3,2,6,31,8,11,76]),([w16,w2,w0,w1,w145,w3,w4],[1,11,16,8,9,10,15,7,3,71,6,14,2,13,42,20,72,76,0]),([w2,w54,w1,w3,w23,w4],[73,7,6,3,1,5,2,21,138,13,31,15,76,11,10,74,0])]
noncomputable def s9_G6x19:=[([w2,w0,w290,w1,w4],[71,78,2,75,1,10,5,81,86,70]),([w2,w68,w0,w1,w7,w3],[78,2,3,73,24,6,5,79,76,70,0]),([w2,w0,w1,w3,w90,w4],[73,78,3,13,1,6,8,12,14,10,11,75,70,0]),([w13,w48,w2,w0,w5,w1,w4],[10,14,13,7,1,72,90,5,74,4,71,70]),([w2,w25,w1,w8,w3],[71,72,1,8,6,12,5,15,11,3,75,85,76]),([w2,w0,w1,w139,w3,w4],[73,7,15,74,13,5,2,3,8,1,76,12,70,10,102,75,155]),([w2,w0,w1,w26,w7,w4],[73,7,3,25,12,8,13,5,14,74,1,90,2,18,70,72]),([w2,w0,w1,w182,w3,w4],[70,73,2,7,15,10,74,8,16,1,12]),([w2,w0,w1,w181,w3,w4],[73,70,2,7,3,25,10,8,74,16,12,71]),([w2,w0,w5,w1,w7,w23,w4],[1,5,3,8,13,14,31,120,74,6,18,9,10,72,87,0]),([w32,w2,w0,w5,w7,w4],[72,1,21,5,6,18,8,13,9,3,2,7,74,22,128,78,70,181,0]),([w2,w0,w1,w297,w3,w4],[72,1,73,15,14,4,74,12,2,3,70,84]),([w0,w137,w1,w7,w3,w4],[73,78,2,1,24,74,6,72,76,79,70,0]),([w2,w0,w55,w1,w3,w23,w4],[1,5,3,13,8,18,15,74,7,6,11,10,14,37,4,76,71,120,72,0])]
noncomputable def s9_G6x20:=[([w2,w29,w0,w1,w123,w4],[115,5,72,10,70,2,16,71,1,6,4,14,80,74]),([w0,w283,w1,w3,w4],[70,73,1,78,75,71,5,77,84,86]),([w22,w2,w0,w5,w1,w7,w4],[7,18,9,1,5,14,13,8,21,72,70,17,91,100,74,0]),([w2,w0,w38,w1,w56,w3,w4],[2,1,11,17,5,12,27,7,73,25,71,76,29,70,72,88]),([w92,w2,w0,w5,w1,w3,w4],[1,2,13,10,8,9,3,4,103,12,14,19,15,5,29,70,80,0]),([w0,w5,w17,w8,w3,w4],[83,4,9,72,1,13,8,10,7,6,17,36,15,3,22,14,70,0]),([w9,w0,w5,w8,w3,w4],[94,14,21,4,1,8,75,9,3,10,22,83,13,34,6,70,0]),([w13,w2,w0,w5,w8,w3,w4],[1,10,9,14,7,4,83,8,75,17,5,0]),([w2,w0,w5,w8,w7,w4],[1,13,6,5,8,9,14,21,3,121,83,7,72,17,78,70,94,96,0]),([w32,w2,w6,w0,w1,w7,w3],[1,18,2,8,5,6,4,25,128,7,12,16,9,73,76,82,88,0])]
noncomputable def s9_G6x21:=[([w109,w49,w2,w0,w1,w3,w4],[30,22,17,20,11,2,1,73,71,79,10,19,33,76]),([w36,w2,w6,w5,w1,w3,w4],[2,1,4,24,12,8,3,9,19,16,28,81,10,6,11,29,22,80,79,0]),([w2,w169,w0,w5,w1,w3,w4],[1,10,2,4,9,3,78,80,75,70,14,161,74,71,77]),([w12,w37,w2,w0,w1,w3,w4],[2,4,18,11,7,15,39,16,70,5,1,6,12,54,17,73,74,84,75,0]),([w9,w22,w0,w1,w3,w4],[90,14,70,7,100,9,75,11,4,6,77,0]),([w16,w15,w2,w0,w38,w1,w3],[1,4,3,18,8,2,17,10,12,11,74,73,16,15,43,72]),([w94,w2,w6,w0,w1,w3,w4],[1,6,3,11,2,4,8,79,71,15,5,19,12,14,16,28,103,74,72,0]),([w13,w2,w6,w5,w1,w3,w4],[1,2,4,24,3,9,8,75,19,99,28,13,10,17,5,29,22,74,73,0])]
noncomputable def s9_G6x22:=[([w2,w67,w6,w0,w1,w3,w4],[7,3,11,2,4,15,81,16,78,74,71,79,80,76,70,75,0]),([w2,w34,w0,w177,w1,w3,w4],[7,6,10,17,26,4,9,78,5,19,71]),([w2,w0,w1,w7,w3,w193,w4],[2,1,8,13,6,3,73,72,19]),([w80,w2,w1,w8,w3,w4],[82,9,4,8,1,5,6,15,13,21,12,186,31,77,0]),([w20,w2,w0,w26,w4],[83,73,7,3,5,17,8,14,10,77,70]),([w2,w0,w38,w1,w146,w3,w4],[2,1,5,12,11,6,27,7,76,22,10,73,75,0]),([w16,w2,w0,w38,w1,w3],[76,12,11,8,3,15,18,7,4,5,16,1,21,73,71,63,79,72,139,0]),([w12,w2,w0,w18,w1,w3,w4],[6,12,4,14,11,15,2,3,39,79,78,77,74,88]),([w2,w6,w0,w1,w3,w24],[82,1,2,11,5,6,14,7,147,25,10,12,112,76,77,71,85,0])]
noncomputable def s9_G6x23:=[([w128,w2,w0,w1,w3,w4],[78,2,6,17,5,12,9,8,32,4,18,13,20,84,77,71,75]),([w2,w0,w177,w1,w3,w4],[71,72,10,7,6,4,17,9,8,5,26,2,13,76,85]),([w58,w48,w2,w0,w1,w3,w4],[34,14,4,13,1,5,22,24,20,72,70,80,11]),([w2,w0,w1,w7,w3,w88,w4],[7,6,13,3,8,21,14,1,5,73,41,86,0])]
noncomputable def s9_G6x24:=[([w12,w2,w6,w21,w1,w3,w4],[6,26,3,4,11,2,15,19,16,73,12,14,113,71,80,0]),([w152,w2,w0,w35,w1,w3,w4],[11,7,27,5,12,13,4,3,14,15,81,70]),([w2,w0,w1,w311,w3],[73,78,2,3,7,5,70,11,77,85]),([w157,w2,w0,w1,w3,w4],[78,6,10,17,9,2,5,14,26,27,21,71,84,75,76,85]),([w2,w6,w41,w1,w3,w4],[97,5,15,71,4,13,11,9,6,81,2,16,75,77,82,0]),([w2,w0,w26,w8,w3,w4],[70,73,7,8,21,10,17,13,14,74,77,72]),([w12,w0,w18,w1,w3,w4],[73,15,1,8,3,16,21,23,4,11,141,18,70,79,0]),([w10,w6,w0,w5,w1,w3,w4],[1,2,4,3,9,8,19,30,77,10,16,28,6,11,29,22,79,78,80,76,0]),([w19,w2,w6,w0,w33,w3,w4],[1,6,5,11,3,8,2,4,82,77,9,13,10,28,47,75,0]),([w149,w2,w6,w0,w1,w3,w4],[1,5,3,11,6,8,2,4,15,9,19,12,10,28,79,71,72,70,0])]
noncomputable def s9_G6x25:=[([w2,w0,w292,w1,w3],[71,72,1,5,81,2,85,75,70]),([w31,w37,w2,w0,w1,w3,w4],[5,4,18,13,7,15,24,17,20,9,89,2,1,6,54,73,84,133,0]),([w109,w2,w0,w8,w3,w4],[109,72,1,73,3,7,10,8,20,77]),([w2,w6,w1,w8,w7,w3],[1,8,13,14,6,4,5,2,15,99,82,73,12,81,71,97,95,0]),([w2,w0,w175,w1,w3],[71,72,1,3,2,6,12,8,5,11]),([w28,w2,w6,w0,w5,w1,w3],[1,3,9,4,10,2,14,8,83,28,22,19,45,6,11,29,73,86,79])]
noncomputable def s9_G6x26:=[([w2,w0,w1,w303,w7,w3,w4],[2,7,13,6,119,1,74,26,81,76,78,75]),([w11,w15,w2,w0,w5,w1,w4],[8,9,2,1,21,22,3,20,10,74,29,43,15,73,72,0]),([w11,w2,w69,w0,w1,w3,w4],[8,22,15,7,9,20,10,12,76,4,71,87]),([w32,w2,w0,w1,w3,w50,w4],[2,5,21,14,6,8,18,72,79,25,59,60,16,37,89,74,134,80,0])]
noncomputable def s9_G6x27:=[([w28,w2,w21,w5,w1,w3,w4],[12,10,19,2,14,3,152,26,16,4,1,45,11,80,71,73,70,79,0]),([w28,w36,w2,w5,w1,w3,w4],[10,14,12,1,2,8,3,9,30,71,4,19,16,6,11,29,80,73,70,79,0]),([w2,w25,w1,w8,w3,w4],[71,72,1,8,15,12,5,11,6,76,75,73]),([w12,w2,w6,w1,w8,w3,w4],[1,8,6,4,15,2,16,11,73,21,12,14,71,72,0]),([w14,w0,w18,w1,w3,w4],[73,1,11,2,4,6,9,5,12,72,82,16,42,23,79,78,71,0]),([w103,w6,w0,w18,w1,w3,w4],[11,3,9,4,71,1,77,81,7,100,5,79,141,76,70,0]),([w150,w2,w0,w5,w1,w3,w4],[1,2,8,13,10,14,9,3,12,4,19,6,11,29,80,70,73,71,0]),([w32,w2,w0,w1,w3,w23,w4],[7,18,5,1,25,13,20,14,8,73,123,6,37,4,74,72,0])]
noncomputable def s9_G6x28:=[([w2,w6,w21,w1,w7,w3],[81,3,6,12,4,88,79,2,18,5,82,73,71,0]),([w14,w2,w0,w21,w1,w3,w4],[11,14,6,5,4,7,12,32,9,73,71,2,42,75,79,0]),([w11,w48,w2,w0,w5,w1,w4],[2,1,13,98,12,5,10,72,27,74,29,15]),([w11,w2,w0,w5,w8,w3,w4],[1,13,8,21,3,10,9,22,72,15,17,5,70,73,0]),([w22,w28,w2,w5,w1,w3,w4],[1,14,10,13,21,7,9,3,12,2,175,4,8,17,11,29,75,71,100]),([w2,w0,w1,w298,w7,w3,w4],[2,1,13,8,25,74,7,76,11,10,37,86,85,70,75])]
noncomputable def s9_G6x29:=[([w22,w2,w0,w118,w1,w3],[90,14,73,7,11,3,71,22,2,5,9,70,79,76,0]),([w101,w2,w0,w1,w44,w3,w4],[1,2,6,8,3,13,26,10,74,72,5,70,71,85]),([w2,w0,w1,w186,w8,w3,w4],[1,5,4,8,13,6,14,9,15,7,33,2,20,3,11,10,70,94,77,75,125]),([w2,w0,w1,w44,w8,w7,w4],[1,5,8,13,6,9,14,26,15,72,71,33,3,129,91,0]),([w15,w2,w0,w5,w1,w56,w4],[8,4,2,10,7,11,21,1,14,72,43,17,74,70,71,91]),([w10,w0,w1,w33,w3,w4],[97,5,2,7,9,4,77,10,6,8,16,70,80,0]),([w11,w2,w0,w1,w17,w3,w4],[2,15,9,5,12,3,10,38,80,81,72,76,87]),([w11,w2,w0,w1,w30,w3,w4],[1,3,9,20,13,8,10,7,15,75,71,6,87,76,0]),([w45,w2,w6,w0,w1,w3,w4],[11,1,3,5,4,7,71,77,79,9,81,88,76,90,70,0]),([w45,w2,w0,w1,w7,w3,w4],[7,12,13,14,3,78,26,74,1,81,70,90,76,0]),([w37,w2,w0,w5,w7,w4],[98,2,13,78,15,3,5,9,14,1,80,72,83,0]),([w110,w48,w2,w0,w1,w3,w4],[16,34,12,18,10,15,1,72,3,70,80,11,74])]
noncomputable def s9_G6x30:=[([w110,w2,w0,w1,w27,w3,w4],[11,12,2,9,18,1,15,72,70,10,17,3,76,73,84]),([w2,w6,w0,w1,w27,w7,w3],[18,2,4,5,15,81,79,25,7,72,16,76,71,88,0]),([w12,w49,w2,w6,w0,w1,w3],[6,26,3,1,11,73,113,15,14,76,80,71]),([w49,w2,w6,w0,w5,w1,w3],[2,38,4,1,14,22,9,82,8,28,3,7,12,16,6,80,79,71,73]),([w22,w2,w0,w25,w1,w3],[73,7,11,71,72,14,8,1,5,75,95,76,0]),([w14,w12,w2,w0,w1,w3,w4],[7,2,4,6,8,14,11,1,73,72,21,42,88,74,0]),([w2,w0,w117,w5,w1,w3,w4],[1,10,12,8,14,9,3,87,75,7,2,21,31,28,6,11,29,71,74,0]),([w2,w0,w1,w318,w7,w3,w4],[2,7,13,8,6,74,1,72,76,10,73]),([w102,w2,w0,w1,w26,w3,w4],[1,2,17,8,13,73,74,27,19,10,72,70]),([w20,w12,w2,w0,w1,w3,w4],[7,4,11,1,14,6,12,8,15,73,88,74,21,72,0]),([w16,w6,w0,w18,w1,w3],[82,9,73,7,11,8,15,3,4,42,48,18,2,16,71,79,0]),([w2,w0,w1,w3,w23,w24,w4],[1,5,10,7,11,25,13,14,73,123,6,74,72,70,112,0])]
noncomputable def s9_G6x31:=[([w152,w2,w0,w1,w3,w4],[81,13,11,12,4,3,14,5,27,26,15,70,84,75,74,86]),([w100,w2,w0,w1,w47,w3,w4],[1,2,6,8,3,13,11,76,27,73,19,14,70,71,86]),([w102,w2,w0,w1,w26,w4],[73,7,3,12,27,5,13,17,22,8,10,4,70,102,74,38,72,153,0]),([w2,w0,w175,w1,w3,w4],[71,72,1,3,2,6,12,8,11,76]),([w10,w20,w0,w1,w3,w4],[92,5,71,1,101,4,73,9,10,13,75,0]),([w12,w2,w0,w1,w122,w3,w4],[8,16,4,7,12,15,14,11,74,5,1,17,18,75,88]),([w2,w6,w1,w3,w23],[71,3,138,1,14,10,7,11,6,2,76,12,105,82,0]),([w31,w2,w6,w1,w7,w3],[73,15,7,14,13,8,6,5,2,4,3,16,1,76,126,81,71,179,0]),([w19,w28,w2,w0,w5,w1,w4],[1,8,2,10,41,40,11,9,108,72,16,29,12,4,45,47,85])]
noncomputable def s9_G6x32:=[([w2,w83,w0,w35,w1,w3,w4],[2,7,11,3,14,15,4,81,72,73,80,74,78,70,71]),([w36,w2,w6,w1,w7,w3],[111,6,3,2,18,79,5,12,4,19,16,73,82,0]),([w46,w2,w0,w35,w1,w3,w4],[11,1,5,2,7,27,81,70,9,75,79,76,71,0]),([w2,w6,w5,w1,w8,w3,w4],[1,4,13,8,9,21,82,12,10,6,97,75,135,0]),([w102,w2,w0,w1,w3,w4],[73,7,15,153,12,3,76,1,5,13,70,84,74,102,0]),([w2,w0,w5,w1,w142,w3,w4],[2,1,13,8,14,9,3,70,100,15,76,41,80,75,74]),([w2,w0,w1,w183,w3,w4],[70,2,11,5,3,1,8,14,76,15,16,75,7,12,71,142,74]),([w2,w0,w1,w184,w3,w4],[72,1,14,4,15,2,8,11,25,12,20,7,3,70,40,84,85]),([w10,w14,w0,w1,w3,w4],[92,5,1,11,4,73,6,9,16,72,19,13,2,50,80,0])]
noncomputable def s9_G6x33:=[([w2,w6,w0,w21,w1,w7,w3],[6,3,20,4,14,79,81,88,73,71,0]),([w62,w49,w2,w0,w1,w3,w4],[30,5,9,6,15,16,1,73,70,79,10,19,76]),([w220,w2,w0,w38,w1,w3,w4],[7,11,12,5,27,6,76,1,22,73,14,71,70]),([w2,w0,w1,w296,w3,w4],[81,2,11,3,5,1,15,76,26,27,16,70,79,75,86,74]),([w95,w37,w2,w0,w1,w3,w4],[2,5,9,10,12,15,7,25,8,73,76,4,1,6,54,16,107,0]),([w2,w0,w1,w3,w89,w4],[72,1,2,13,15,7,5,14,6,8,20,12,192,70,25,146,77,193,0])]
noncomputable def s9_G6x34:=[([w2,w34,w0,w1,w87,w3,w4],[7,3,4,15,2,9,71,25,73,78,5,79,76,81,74]),([w2,w0,w35,w1,w26,w4],[72,27,70,4,14,13,11,73,8,96,74]),([w13,w2,w0,w5,w27,w3,w4],[10,1,9,14,13,3,83,32,4,75,90,5,0]),([w2,w0,w5,w27,w7,w4],[78,2,13,5,9,166,80,3,15,14,83,72,70,0]),([w2,w0,w5,w1,w87,w3,w4],[2,7,13,4,9,70,1,79,80,75,78,76,74,0]),([w52,w2,w0,w1,w142,w3],[70,2,11,73,3,14,4,15,41,76,7,26,16,85]),([w22,w2,w25,w1,w3],[82,72,1,2,12,8,5,11,75,71]),([w2,w6,w0,w25,w1,w3],[73,11,71,7,6,4,3,8,9,76,1,12,72,82,0]),([w156,w2,w0,w35,w1,w3,w4],[11,7,27,5,2,3,81,15,76,79,75,71,70,0])]
noncomputable def s9_G6x35:=[([w2,w0,w1,w302,w3,w4],[73,7,11,70,2,76,3,6,81,8,16,75,86,74]),([w66,w2,w0,w1,w3,w4],[70,73,11,10,7,5,72,8,1,14,75,77]),([w10,w6,w1,w8,w3,w4],[97,5,15,9,7,8,77,4,2,11,16,82,6,30,13,71,0]),([w2,w0,w5,w1,w47,w3,w4],[2,1,13,4,9,70,7,97,75,6,80,76,74,0]),([w2,w0,w1,w319,w3,w4],[71,3,11,6,5,2,7,4,12,70,8,76,16,74,84,85]),([w2,w0,w25,w1,w7,w3],[72,1,2,31,15,8,14,6,5,3,76,7,92,20,71,73]),([w151,w2,w34,w0,w1,w3,w4],[10,1,26,14,3,2,12,78,74,80,71,70,0]),([w2,w0,w1,w316,w3,w4],[73,7,11,70,2,76,3,12,6,1,8,16,75,84,74]),([w2,w0,w1,w317,w3,w4],[73,72,1,26,11,10,5,15,14,12,2,3,84,89]),([w10,w6,w0,w1,w7,w3],[114,3,6,73,7,8,2,1,4,76,5,78,79,71,0]),([w13,w11,w2,w0,w1,w3,w4],[1,3,5,13,8,9,10,7,72,73,15,43,87,76,0])]
noncomputable def s9_G6x36:=[([w2,w0,w85,w35,w1,w3,w4],[2,24,7,9,4,70,1,75,14,81,80,74,79,78,76]),([w2,w29,w0,w118,w1,w3],[117,73,11,71,3,22,5,70,19,13,9,75,79,76]),([w2,w6,w1,w42,w3,w4],[82,9,8,4,12,1,13,77,5,6,2,81,16,71,0]),([w28,w2,w5,w8,w3,w4],[83,1,10,14,13,8,2,21,121,154,4,6,11,108,0]),([w78,w2,w0,w8,w3,w4],[83,4,9,8,7,14,13,21,6,15,185,17,25,75,0]),([w101,w2,w0,w1,w3,w4],[76,12,9,8,6,13,20,1,38,3,7,15,129,86,71,73,84,74]),([w15,w2,w0,w1,w183,w3,w4],[1,3,8,2,11,142,20,17,16,5,76,19,15,43,10,72,71]),([w15,w2,w0,w1,w146,w3,w4],[1,10,8,4,6,2,11,22,73,16,5,19,72,43,3,20,70,74,0]),([w15,w2,w0,w1,w33,w3,w4],[1,10,8,4,6,2,11,77,72,16,19,20,70,168,74,0]),([w15,w2,w0,w1,w184,w3,w4],[1,17,14,4,8,3,2,72,40,19,15,25,77]),([w12,w2,w0,w1,w33,w3,w4],[1,16,21,8,4,18,6,11,70,77,88,74,0]),([w11,w2,w257,w0,w1,w3,w4],[12,15,9,16,22,5,38,10,3,76,8,14,84,72,0]),([w31,w32,w2,w0,w1,w3,w4],[1,5,14,7,6,4,20,9,13,18,75,25,77,74,125,0])]
noncomputable def s9_G6x37:=[([w45,w2,w6,w1,w3,w4],[82,9,1,12,2,4,100,11,19,16,13,3,5,71,34,0]),([w19,w2,w6,w0,w27,w3,w4],[15,5,32,3,11,2,4,82,16,9,7,12,10,28,47,79,72,80,0]),([w11,w2,w0,w1,w27,w3,w4],[2,5,9,12,15,1,27,10,72,79,13,3,80,76,87]),([w9,w0,w1,w8,w3,w4],[94,14,70,21,4,8,9,75,97,11,3,71]),([w2,w0,w5,w1,w8,w7,w4],[1,9,14,8,13,5,21,18,70,72,6,97,96,87,0]),([w2,w0,w5,w1,w141,w3,w4],[2,1,13,14,10,8,9,3,19,25,40,29,78,70,76,0]),([w2,w0,w5,w1,w140,w3,w4],[2,1,13,8,18,9,3,41,19,15,75,5,29,10,73,76,78,70,74,0]),([w2,w0,w96,w1,w7,w3,w4],[1,6,8,21,14,5,25,15,72,7,71,11,125,74,76,0]),([w95,w2,w0,w1,w27,w3,w4],[12,5,9,16,15,1,25,27,10,76,73,4,53,7,6])]
noncomputable def s9_G6x38:=[([w2,w68,w0,w35,w1,w3],[70,2,11,73,3,76,15,79,16,71,78,0]),([w6,w18,w1,w8,w3,w4],[82,9,4,73,7,6,8,11,13,12,24,21,1,2,16,5,71,0]),([w2,w0,w1,w7,w3,w126,w4],[1,13,8,6,21,14,5,15,125,33,2,3,11,10,37,78,79,0]),([w16,w15,w2,w6,w0,w1,w3],[8,4,3,11,1,18,2,17,10,71,73,19,12,15,136,72,0]),([w16,w12,w2,w6,w0,w1,w3],[8,4,3,16,1,15,2,18,11,76,28,19,12,42,73,72,0]),([w16,w2,w6,w72,w1,w3],[8,9,1,10,5,12,3,15,28,2,76,73,177,13,81,71,79,170]),([w2,w0,w1,w98,w7,w3,w4],[7,13,8,15,14,5,21,73,72,1,10,70,125,74,0])]
noncomputable def s9_G6x39:=[([w248,w2,w0,w25,w1,w3],[104,12,36,39,3,71,9,4,76,8,82,75]),([w216,w2,w0,w25,w1,w3],[104,71,9,3,5,12,4,92,95,75,76,82]),([w2,w0,w1,w7,w3,w89,w4],[2,1,6,13,8,15,5,14,72,19,40,79,78,0]),([w64,w12,w2,w6,w0,w1,w3],[8,25,6,1,2,11,73,10,23,19,12,3,138,71,0]),([w28,w0,w5,w1,w17,w3,w4],[1,8,2,14,10,3,9,83,12,4,19,45,15,5,29,75,70,79,0]),([w28,w2,w5,w1,w30,w3,w4],[1,13,14,2,10,8,3,9,83,75,4,19,6,11,29,45,77,0]),([w130,w2,w0,w1,w7,w3,w4],[1,6,2,8,5,14,7,15,73,13,72,35,16,12,11,10,37,76,71,0])]
noncomputable def s9_G6x40:=[([w2,w29,w0,w1,w87,w3,w4],[7,11,5,4,3,2,70,73,71,79,9,76]),([w20,w2,w0,w1,w123,w4],[92,5,72,1,10,2,70,16,3,4,14,71,80,74,0]),([w2,w0,w5,w47,w8,w3,w4],[1,13,9,6,8,15,21,4,83,27,2,17,22,99,70,0]),([w6,w0,w18,w1,w7,w3],[73,6,7,3,8,2,18,4,5,141,1,81,23,79,76,71,82,0]),([w103,w2,w6,w0,w1,w3,w4],[11,1,3,5,100,71,4,9,77,81,88,76,70,0]),([w2,w6,w0,w18,w1,w7,w3],[6,3,16,4,81,14,2,79,78,76,71,88,0]),([w16,w2,w6,w0,w33,w3],[82,9,73,8,1,2,36,10,11,13,18,16,3,15,75,0]),([w12,w2,w6,w0,w1,w7],[73,6,15,1,8,39,2,5,14,4,88,113,19,18,76,0]),([w2,w6,w0,w1,w7,w3,w23],[7,6,3,20,1,73,8,23,165,13,76,74,105]),([w58,w16,w2,w0,w1,w3],[170,73,7,72,14,20,1,4,75])]
noncomputable def s9_G6x41:=[([w37,w2,w6,w0,w1,w7,w3],[18,2,4,5,15,79,25,81,1,72,16,76,73,88,71,0]),([w2,w6,w1,w44,w8,w3,w4],[1,4,13,8,21,9,82,26,12,99,3,72,71,73,0]),([w76,w2,w0,w1,w7,w3,w4],[1,13,8,6,21,15,14,5,33,9,4,37,79,78,70,0]),([w2,w53,w6,w0,w1,w3,w4],[1,11,17,9,4,2,7,71,75,12,25,20,168,77,117,76,0]),([w2,w70,w6,w0,w1,w3,w4],[1,9,15,11,8,2,4,25,88,19,77,6,12,14,28,75,76,0]),([w61,w2,w6,w0,w1,w3],[82,1,11,5,3,15,10,2,8,76,16,71,77,6,9,7,12,87,106,72,74]),([w16,w2,w0,w25,w72,w1,w3],[8,9,1,5,12,15,3,76,73,7,11,42])]
noncomputable def s9_G6x42:=[([w37,w2,w6,w0,w5,w3,w4],[3,8,9,36,17,7,2,4,1,29,22,78,12,10,16,28,11,79,80,0]),([w12,w2,w0,w1,w8,w3,w4],[1,14,8,4,6,11,15,77,7,72,2,74,88,0]),([w100,w2,w0,w1,w8,w3,w4],[1,4,8,14,13,6,11,15,21,124,5,33,2,3,73,72,74,0]),([w76,w2,w0,w1,w3,w4],[8,13,6,9,20,4,18,1,21,15,31,125,7,25,77,75,187,84,89]),([w20,w2,w0,w1,w26,w4],[72,1,10,70,73,5,2,8,12,14,96,74,0]),([w2,w6,w0,w136,w1,w3,w4],[7,5,3,11,115,71,9,4,77,81,70,75,76])]
noncomputable def s9_G6x43:=[([w2,w6,w0,w178,w1,w3,w4],[7,11,3,5,4,71,9,82,19,75,161,81,79,77]),([w19,w37,w2,w6,w0,w3,w4],[11,5,15,8,3,7,2,4,6,70,16,9,1,22,12,10,28,79,72,80,0]),([w2,w6,w0,w1,w56,w3,w4],[1,11,17,5,2,4,7,71,77,12,29,25,9,70,72,90,76,85]),([w6,w0,w136,w18,w1,w3,w4],[5,3,9,4,71,11,19,115,77,1,81,70,76,0]),([w14,w2,w0,w18,w1,w3,w4],[11,12,4,6,5,2,14,9,79,71,36,77,42,75,0]),([w2,w6,w0,w1,w122,w3,w4],[1,5,15,11,2,4,7,25,88,77,8,12,10,28,6,29,70,76,0]),([w2,w6,w0,w1,w7,w3,w50],[6,3,2,81,79,178,16,76,74,71,0]),([w9,w28,w0,w5,w1,w3,w4],[8,1,2,10,14,22,9,3,19,12,74,4,16,45,6,11,29,80,81,0]),([w13,w28,w2,w5,w1,w3,w4],[1,14,10,13,2,8,3,9,12,19,83,75,4,17,5,29,74,0])]
noncomputable def s9_G6x44:=[([w2,w68,w0,w5,w1,w3,w4],[2,7,10,9,3,12,78,22,73,70,76,80,79,74,71,0]),([w2,w82,w34,w0,w1,w3,w4],[1,3,10,2,5,9,12,71,72,73,79,76,81,70]),([w51,w2,w0,w25,w1,w3],[92,72,71,11,31,15,3,2,78,76,74,0]),([w78,w2,w0,w5,w8,w3,w4],[8,10,7,13,14,21,9,4,70,75,0]),([w2,w0,w1,w44,w47,w3,w4],[2,7,3,6,27,9,4,26,71,73,12,76,74,72,0]),([w62,w2,w0,w138,w1,w3,w4],[10,12,9,5,6,2,18,15,4,80,70,77,55,75,0]),([w16,w2,w6,w0,w5,w1,w3],[1,2,10,8,9,18,4,82,75,28,22,12,16,134,79,73,0]),([w16,w2,w6,w0,w39,w1,w3],[8,10,2,15,3,26,18,16,9,76,72,28,4,22,1,12,0]),([w2,w54,w0,w1,w3,w24,w4],[1,2,5,6,21,8,76,7,74,13,11,10,16,9,37,73,70,119,0]),([w32,w2,w54,w0,w1,w3,w4],[7,21,16,5,9,4,1,6,76,23,13,41,73,128,160,0]),([w31,w2,w0,w1,w3,w24,w4],[1,20,14,7,25,13,5,18,8,72,70,6,9,37,74,73,112,0])]
noncomputable def s9_G6x45:=[([w62,w2,w0,w21,w1,w3,w4],[10,5,9,15,12,7,4,18,77,70,80,6,2,55,75,0]),([w2,w0,w119,w5,w1,w3,w4],[2,7,4,9,70,12,1,75,78,79,76,80,71,73,81,74,0]),([w11,w2,w0,w21,w1,w3,w4],[15,22,5,9,12,7,10,71,4,19,1,48,2,20,76,84,77,87,0]),([w32,w2,w0,w21,w1,w3,w4],[5,4,18,9,12,7,32,6,24,71,3,19,1,2,75,77,0]),([w11,w36,w2,w0,w1,w3,w4],[3,5,10,1,12,9,38,22,15,71,4,7,2,51,20,72,76,84,77,0]),([w32,w36,w2,w0,w1,w3,w4],[5,4,18,6,25,9,12,1,71,3,7,2,51,20,72,84,77,134,0]),([w2,w0,w71,w1,w3],[71,3,9,5,2,6,1,26,82,111,81,75,76,74,84,0]),([w22,w2,w6,w1,w7,w3],[73,7,3,25,14,13,8,16,4,5,2,1,82,6,100,81,93,135,0]),([w16,w2,w65,w6,w1,w3],[82,9,8,12,11,73,1,2,10,4,16,3,15,71,0]),([w2,w0,w5,w1,w7,w24,w4],[2,1,13,18,8,5,72,7,169,6,118,70])]
noncomputable def s9_G6x46:=[([w2,w34,w0,w25,w1,w3],[73,26,71,9,5,10,6,72,8,95,76]),([w61,w11,w2,w0,w5,w1,w4],[8,31,13,1,10,72,2,11,5,15,112,70,0])]
noncomputable def s9_G6x47:=[([w14,w2,w6,w21,w1,w3,w4],[11,32,4,5,6,2,82,19,9,77,92,14,0]),([w19,w46,w2,w0,w3,w4],[109,4,1,17,5,3,70,11,2,6,78,22,9,27,30]),([w19,w2,w0,w41,w3,w4],[109,4,72,7,8,5,70,11,13,3,22,75,0]),([w2,w0,w25,w1,w3],[71,72,1,3,2,12,5,8,11,73,75]),([w19,w28,w2,w8,w3,w4],[108,1,8,2,11,6,22,40,5,16,15,21,14,10,72,9,4,109,83,82]),([w22,w11,w2,w0,w1,w3,w4],[1,5,10,7,9,13,72,8,70,15,20,87,76,77,71,0]),([w106,w2,w0,w25,w1,w3],[72,1,2,15,26,14,3,12,16,8,6,11,71,104,76,39,9,73,151,0]),([w62,w15,w2,w0,w1,w4],[123,72,1,73,5,2,20,9,19,10,77]),([w15,w2,w0,w38,w5,w1,w4],[8,2,11,22,21,27,20,3,4,74,16,9,73,29,1,6,0]),([w12,w2,w70,w0,w1,w3,w4],[8,16,21,1,4,18,11,15,74,9,70,88]),([w2,w6,w1,w7,w3,w23],[7,6,3,14,13,5,2,8,1,76,138,15,120,12,81,73,71,0]),([w2,w0,w173,w1,w3],[71,72,1,3,2,6,31,8,5,11])]
noncomputable def s9_G6x48:=[([w45,w2,w34,w0,w1,w3,w4],[10,1,26,14,3,78,71,4,77,80,74,70,0]),([w2,w0,w1,w185,w3,w4],[73,70,11,13,1,5,6,12,4,27,8,3,14,74,86]),([w2,w0,w1,w47,w8,w7,w3],[1,4,5,14,8,13,6,71,73,7,27,33,2,20,124,93,70,0]),([w16,w2,w0,w25,w1,w3],[82,9,72,1,12,8,7,73,11,76,71]),([w2,w0,w133,w25,w1,w3],[72,1,2,31,15,8,14,3,6,76,7,5,20,11,71,104,73,150,0]),([w15,w2,w0,w1,w26,w56,w4],[8,4,7,14,17,2,21,74,72,1,43,10]),([w16,w14,w2,w6,w0,w3],[73,11,8,1,36,15,2,3,5,42,9,50,6,82,76,19,12,16,0]),([w2,w6,w0,w5,w1,w7],[1,4,2,18,5,3,7,8,20,87,110,82,80,79,72,83,0]),([w16,w2,w6,w0,w72,w1,w3],[8,9,11,1,15,10,73,7,5,12,42,76,71,70,93]),([w2,w6,w0,w39,w1,w3],[1,3,26,10,15,2,9,16,82,74,87,77,72,139,79,71,70,0]),([w0,w5,w1,w99,w17,w3,w4],[2,13,4,9,70,7,98,78,75,81,74,0]),([w64,w2,w0,w1,w3,w24,w4],[8,7,6,2,11,25,5,12,76,73,13,40,74,147,71,107,0])]
noncomputable def s9_G6x49:=[([w2,w0,w1,w42,w7,w3,w4],[13,1,8,12,6,14,5,18,78,70,74,73,0]),([w46,w2,w0,w5,w3,w4],[83,4,7,17,9,22,101,6,1,3,2,10,30,70,14,0]),([w2,w0,w41,w5,w3,w4],[83,4,8,9,17,7,6,13,3,14,75,78,22,70,0]),([w11,w0,w1,w17,w3,w4],[72,2,7,12,22,8,15,5,9,10,140,20,71,80,0]),([w32,w64,w2,w0,w1,w3,w4],[7,25,8,16,6,12,74,1,76,73,11,13,9,4,37,71,107,0])]
noncomputable def s9_G6x50:=[([w2,w0,w35,w42,w3,w4],[73,70,6,11,4,13,1,5,8,12,14,3,27,72,0]),([w244,w0,w1,w3,w4],[70,80,2,79,1,5,4,71,19,75]),([w66,w2,w1,w3,w4],[70,72,2,1,14,10,8,11,5,73,75,0]),([w10,w0,w1,w8,w3,w4],[94,73,1,8,4,10,11,9,71,2,5]),([w2,w0,w38,w5,w1,w4],[1,2,21,11,3,4,9,27,22,83,7,73,127,6,70,88,71,76,0]),([w16,w10,w6,w0,w1,w3],[73,11,8,1,9,2,10,15,4,3,79,76,28,19,50,16,82,0]),([w9,w11,w0,w1,w3,w4],[98,2,72,1,12,34,8,7,13,3,9,10,70,0]),([w153,w2,w0,w1,w7,w3,w4],[12,1,8,13,3,78,2,81,74,79,76,70,0]),([w32,w111,w2,w0,w1,w3,w4],[2,6,1,13,5,26,76,21,27,119,74,8,9,4,37,79]),([w2,w6,w0,w5,w27,w3,w4],[1,9,4,2,36,3,17,83,32,7,12,6,11,80,79,111,0]),([w52,w2,w0,w1,w26,w4],[90,73,70,12,25,10,2,3,81,74,76,0]),([w2,w0,w5,w1,w99,w3,w4],[2,1,13,4,98,70,78,76,75,74,0])]
noncomputable def s9_D6:=(BN (BN (BN (BN (BN (BN (BL s9_G6x0) (BL s9_G6x1)) (BN (BL s9_G6x2) (BL s9_G6x3))) (BN (BN (BL s9_G6x4) (BL s9_G6x5)) (BN (BL s9_G6x6) (BL s9_G6x7)))) (BN (BN (BN (BL s9_G6x8) (BL s9_G6x9)) (BL s9_G6x10)) (BL s9_G6x11))) (BN (BN (BN (BN (BL s9_G6x12) (BL s9_G6x13)) (BN (BL s9_G6x14) (BL s9_G6x15))) (BN (BN (BL s9_G6x16) (BL s9_G6x17)) (BN (BL s9_G6x18) (BL s9_G6x19)))) (BN (BN (BL s9_G6x20) (BL s9_G6x21)) (BN (BN (BL s9_G6x22) (BL s9_G6x23)) (BN (BL s9_G6x24) (BL s9_G6x25)))))) (BN (BN (BN (BN (BL s9_G6x26) (BN (BL s9_G6x27) (BL s9_G6x28))) (BN (BL s9_G6x29) (BL s9_G6x30))) (BN (BN (BN (BL s9_G6x31) (BL s9_G6x32)) (BL s9_G6x33)) (BN (BL s9_G6x34) (BN (BL s9_G6x35) (BL s9_G6x36))))) (BN (BN (BN (BL s9_G6x37) (BN (BL s9_G6x38) (BL s9_G6x39))) (BN (BN (BL s9_G6x40) (BL s9_G6x41)) (BN (BL s9_G6x42) (BL s9_G6x43)))) (BN (BN (BN (BL s9_G6x44) (BL s9_G6x45)) (BN (BL s9_G6x46) (BL s9_G6x47))) (BN (BN (BL s9_G6x48) (BL s9_G6x49)) (BL s9_G6x50))))))
set_option maxHeartbeats 0 in theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x1 : K true s9_T s9_t 5 s9_D5 s9_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x2 : K true s9_T s9_t 5 s9_D5 s9_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x3 : K true s9_T s9_t 5 s9_D5 s9_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x4 : K true s9_T s9_t 5 s9_D5 s9_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x5 : K true s9_T s9_t 5 s9_D5 s9_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x6 : K true s9_T s9_t 5 s9_D5 s9_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x7 : K true s9_T s9_t 5 s9_D5 s9_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x8 : K true s9_T s9_t 5 s9_D5 s9_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x9 : K true s9_T s9_t 5 s9_D5 s9_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x10 : K true s9_T s9_t 5 s9_D5 s9_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x11 : K true s9_T s9_t 5 s9_D5 s9_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x12 : K true s9_T s9_t 5 s9_D5 s9_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x13 : K true s9_T s9_t 5 s9_D5 s9_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x14 : K true s9_T s9_t 5 s9_D5 s9_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x15 : K true s9_T s9_t 5 s9_D5 s9_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x16 : K true s9_T s9_t 5 s9_D5 s9_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x17 : K true s9_T s9_t 5 s9_D5 s9_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x18 : K true s9_T s9_t 5 s9_D5 s9_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x19 : K true s9_T s9_t 5 s9_D5 s9_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x20 : K true s9_T s9_t 5 s9_D5 s9_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x21 : K true s9_T s9_t 5 s9_D5 s9_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x22 : K true s9_T s9_t 5 s9_D5 s9_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x23 : K true s9_T s9_t 5 s9_D5 s9_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x24 : K true s9_T s9_t 5 s9_D5 s9_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x25 : K true s9_T s9_t 5 s9_D5 s9_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x26 : K true s9_T s9_t 5 s9_D5 s9_G6x26 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x27 : K true s9_T s9_t 5 s9_D5 s9_G6x27 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x28 : K true s9_T s9_t 5 s9_D5 s9_G6x28 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x29 : K true s9_T s9_t 5 s9_D5 s9_G6x29 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x30 : K true s9_T s9_t 5 s9_D5 s9_G6x30 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x31 : K true s9_T s9_t 5 s9_D5 s9_G6x31 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x32 : K true s9_T s9_t 5 s9_D5 s9_G6x32 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x33 : K true s9_T s9_t 5 s9_D5 s9_G6x33 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x34 : K true s9_T s9_t 5 s9_D5 s9_G6x34 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x35 : K true s9_T s9_t 5 s9_D5 s9_G6x35 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x36 : K true s9_T s9_t 5 s9_D5 s9_G6x36 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x37 : K true s9_T s9_t 5 s9_D5 s9_G6x37 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x38 : K true s9_T s9_t 5 s9_D5 s9_G6x38 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x39 : K true s9_T s9_t 5 s9_D5 s9_G6x39 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x40 : K true s9_T s9_t 5 s9_D5 s9_G6x40 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x41 : K true s9_T s9_t 5 s9_D5 s9_G6x41 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x42 : K true s9_T s9_t 5 s9_D5 s9_G6x42 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x43 : K true s9_T s9_t 5 s9_D5 s9_G6x43 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x44 : K true s9_T s9_t 5 s9_D5 s9_G6x44 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x45 : K true s9_T s9_t 5 s9_D5 s9_G6x45 = true := rfl
theorem s9_C6x46 : K true s9_T s9_t 5 s9_D5 s9_G6x46 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x47 : K true s9_T s9_t 5 s9_D5 s9_G6x47 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x48 : K true s9_T s9_t 5 s9_D5 s9_G6x48 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x49 : K true s9_T s9_t 5 s9_D5 s9_G6x49 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x50 : K true s9_T s9_t 5 s9_D5 s9_G6x50 = true := rfl
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LN (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x0) (LL s9_B s9_W s9_I5 s9_C6x1)) (LN (LL s9_B s9_W s9_I5 s9_C6x2) (LL s9_B s9_W s9_I5 s9_C6x3))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x4) (LL s9_B s9_W s9_I5 s9_C6x5)) (LN (LL s9_B s9_W s9_I5 s9_C6x6) (LL s9_B s9_W s9_I5 s9_C6x7)))) (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x8) (LL s9_B s9_W s9_I5 s9_C6x9)) (LL s9_B s9_W s9_I5 s9_C6x10)) (LL s9_B s9_W s9_I5 s9_C6x11))) (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x12) (LL s9_B s9_W s9_I5 s9_C6x13)) (LN (LL s9_B s9_W s9_I5 s9_C6x14) (LL s9_B s9_W s9_I5 s9_C6x15))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x16) (LL s9_B s9_W s9_I5 s9_C6x17)) (LN (LL s9_B s9_W s9_I5 s9_C6x18) (LL s9_B s9_W s9_I5 s9_C6x19)))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x20) (LL s9_B s9_W s9_I5 s9_C6x21)) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x22) (LL s9_B s9_W s9_I5 s9_C6x23)) (LN (LL s9_B s9_W s9_I5 s9_C6x24) (LL s9_B s9_W s9_I5 s9_C6x25)))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x26) (LN (LL s9_B s9_W s9_I5 s9_C6x27) (LL s9_B s9_W s9_I5 s9_C6x28))) (LN (LL s9_B s9_W s9_I5 s9_C6x29) (LL s9_B s9_W s9_I5 s9_C6x30))) (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x31) (LL s9_B s9_W s9_I5 s9_C6x32)) (LL s9_B s9_W s9_I5 s9_C6x33)) (LN (LL s9_B s9_W s9_I5 s9_C6x34) (LN (LL s9_B s9_W s9_I5 s9_C6x35) (LL s9_B s9_W s9_I5 s9_C6x36))))) (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x37) (LN (LL s9_B s9_W s9_I5 s9_C6x38) (LL s9_B s9_W s9_I5 s9_C6x39))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x40) (LL s9_B s9_W s9_I5 s9_C6x41)) (LN (LL s9_B s9_W s9_I5 s9_C6x42) (LL s9_B s9_W s9_I5 s9_C6x43)))) (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x44) (LL s9_B s9_W s9_I5 s9_C6x45)) (LN (LL s9_B s9_W s9_I5 s9_C6x46) (LL s9_B s9_W s9_I5 s9_C6x47))) (LN (LN (LL s9_B s9_W s9_I5 s9_C6x48) (LL s9_B s9_W s9_I5 s9_C6x49)) (LL s9_B s9_W s9_I5 s9_C6x50))))))
noncomputable def s9_G7x0:=[([w2,w0,w1,w123,w4],[80,79,2,3,7,1,5,6,4,10,70,23,86,71,0]),([w2,w0,w287,w1,w3,w4],[71,79,3,9,4,78,20,7,31,24,10,77,75,70]),([w2,w29,w0,w8,w3,w4],[71,73,7,6,3,8,10,14,11,9,77,72,70,0]),([w22,w2,w0,w1,w7,w3,w4],[73,7,3,25,24,8,18,5,21,72,14,1,100,70,6,35,96,78,91,74,90,0]),([w20,w2,w0,w25,w1,w3],[71,72,1,5,2,10,15,11,95,3,19,8,35,75,0]),([w2,w0,w85,w1,w3,w4],[78,2,3,4,26,1,6,14,70,9,12,71,81,80,75,0]),([w22,w2,w29,w1,w3,w4],[70,72,1,13,2,12,11,5,10,33,35,73,75,85]),([w22,w2,w0,w1,w26,w3,w4],[70,73,7,14,96,1,8,21,10,35,3,77,72,0]),([w22,w2,w6,w1,w3,w4],[73,7,3,13,5,16,17,9,4,21,82,2,1,8,93,35,10,100,81,75,135,0]),([w16,w15,w2,w0,w1,w3,w4],[1,8,2,11,3,10,12,17,118,105,15,70,71,7,20,21,73,72,18,80,79,0]),([w16,w2,w0,w72,w1,w3,w4],[70,9,10,1,12,8,5,95,3,11,144,7,73,14,18,0])]
noncomputable def s9_G7x1:=[([w2,w34,w0,w21,w1,w3,w4],[71,73,3,4,9,80,10,6,5,70,72,0]),([w231,w2,w0,w1,w3,w4],[71,80,73,10,9,5,6,70,26,11,3,77]),([w204,w2,w0,w1,w3,w4],[70,73,26,41,1,2,96,6,3,5,77,72,0]),([w2,w0,w1,w26,w4],[2,7,3,5,10,8,13,14,73,17,70,1,4,86,84,96,0]),([w205,w2,w0,w1,w3,w4],[73,70,2,7,3,10,15,11,18,12,6,14,8,16,86,84,77,0]),([w2,w0,w138,w1,w3,w4],[70,80,9,4,71,3,81,5,77]),([w2,w54,w0,w1,w3,w4],[73,7,6,5,12,9,15,16,114,14,1,8,74,13,11,10,21,18,70,84,75,105,0]),([w2,w271,w0,w1,w3,w4],[73,26,107,12,3,1,14,6,71,2,10,9,159,21,40,70,75]),([w2,w267,w0,w1,w3,w4],[73,72,7,11,10,17,3,16,5,70,33,84,77,86,71]),([w2,w65,w0,w1,w3,w4],[73,7,15,11,10,3,70,4,30,8,1,9,18,145,115,75,0]),([w31,w2,w0,w1,w3,w4],[73,7,15,20,133,14,3,24,1,4,9,126,2,31,18,70,75,0])]
noncomputable def s9_G7x2:=[([w36,w2,w0,w1,w3,w4],[70,11,10,6,3,194,203,5,84,4,7,89]),([w112,w0,w21,w1,w3,w4],[71,3,9,4,80,79,5,8,1,70,77,0]),([w36,w0,w21,w1,w3,w4],[71,3,9,4,6,70,78,7,79,5,11,10,1,77]),([w2,w0,w21,w5,w1,w3,w4],[78,4,12,3,10,7,24,9,70,80,83,1,22,14,77,75,79,87,0]),([w2,w0,w21,w1,w3,w4],[71,80,3,4,9,70,79,5,77]),([w79,w36,w0,w1,w3,w4],[71,5,79,3,80,32,1,8,7,4,70,9,77,0]),([w36,w2,w0,w5,w1,w3,w4],[78,10,12,4,1,24,9,3,80,70,83,7,75,22,14,77,79,87,0]),([w238,w2,w0,w1,w3,w4],[72,71,13,10,5,1,81,11,2,80,131,75]),([w234,w2,w0,w1,w3,w4],[78,79,5,10,6,3,11,77,7,24,31,9,4,70,75]),([w2,w264,w0,w1,w3,w4],[72,73,10,1,12,5,2,9,17,3,14,13,6,11,33,84,89,0]),([w155,w2,w0,w1,w3,w4],[72,71,1,3,2,6,12,8,20,11,13,17,5,85,84,0]),([w2,w34,w0,w138,w1,w3,w4],[78,73,3,4,5,9,10,6,80,71,70,72,0]),([w9,w0,w1,w3,w4],[80,14,2,3,79,7,1,6,13,9,11,4,10,75,86,0]),([w9,w0,w5,w1,w3,w4],[80,75,13,1,10,2,8,3,9,7,4,98,11,14,131,0]),([w13,w2,w0,w1,w3,w4],[73,7,96,14,3,24,10,1,17,9,5,75,71,13,52,43,90,77,0]),([w13,w2,w0,w5,w1,w3,w4],[72,1,10,14,13,7,9,3,4,24,8,90,5,29,22,78,91,87,73,0]),([w2,w0,w55,w1,w3,w4],[72,1,13,87,5,12,15,4,14,7,3,98,20,6,11,10,71,84,77,0]),([w2,w0,w5,w1,w7,w4],[87,1,2,13,5,3,8,80,14,9,7,74,12,20,70,72,18,79,0]),([w2,w0,w1,w144,w3,w4],[71,79,4,9,70,2,78,5,75]),([w2,w0,w35,w1,w188,w3,w4],[72,27,14,4,5,13,11,15,1,73,7,24,93,97,10,81,75,71]),([w2,w0,w39,w1,w3,w4],[118,1,2,14,87,26,70,3,15,16,98,10,9,77,74,71,72,0])]
noncomputable def s9_G7x3:=[([w2,w0,w5,w1,w27,w3,w4],[72,70,2,4,9,13,10,80,14,83,79,87,0]),([w2,w0,w1,w27,w3,w4],[70,80,2,79,71,9,4,5,75]),([w109,w2,w0,w1,w3,w4],[72,1,10,2,17,12,73,20,14,3,7,117,11,33,71,77,0]),([w2,w0,w1,w47,w8,w3,w4],[70,9,13,4,1,93,11,8,71,27,124,33,2,5,21,73,0]),([w2,w0,w116,w1,w3,w4],[72,1,2,14,6,3,12,4,71,7,8,5,150,101,86,0]),([w2,w255,w0,w1,w3,w4],[71,80,81,2,11,10,3,1,70,5]),([w61,w2,w0,w1,w3,w4],[70,31,8,2,1,106,3,5,15,11,10,74,6,9,72,7,71,77,87,0]),([w93,w2,w0,w1,w3,w4],[72,1,106,2,15,14,3,7,12,11,40,4,158,71,77,75,0]),([w2,w256,w0,w1,w3,w4],[71,79,78,2,10,11,3,1,70,5]),([w2,w0,w1,w7,w3,w23,w4],[1,6,3,8,13,5,14,136,31,171,7,15,20,120,74,73,71,18,78,72,165,0])]
noncomputable def s9_G7x4:=[([w2,w34,w0,w1,w27,w3,w4],[78,4,10,2,17,1,9,15,5,21,80,25,71,72,73,70,79,0]),([w148,w2,w0,w1,w3,w4],[70,4,2,91,1,8,71,3,5,11,17,9,12,6,72,85,0]),([w199,w2,w0,w1,w3,w4],[70,9,2,71,8,1,14,93,10,12,4,16,3,6,73,86,0]),([w2,w167,w0,w1,w3,w4],[71,9,4,70,2,6,78,81,5,75]),([w2,w261,w0,w1,w3,w4],[70,80,81,2,3,11,10,5,1,6,71]),([w64,w2,w0,w1,w3,w4],[71,25,8,5,1,105,3,2,107,21,13,4,14,10,70,75,73,0]),([w12,w2,w0,w1,w3,w4],[110,1,3,12,14,8,15,105,113,7,77,39,21,70,74,4,18,75,0]),([w2,w263,w0,w1,w3,w4],[70,73,2,3,10,11,78,1,5,79]),([w2,w0,w174,w1,w3,w4],[71,72,1,3,5,4,6,7,11,8,16,31,85,70,0]),([w2,w0,w72,w1,w3,w4],[71,3,5,95,1,7,9,144,12,14,70,28,75,0])]
noncomputable def s9_G7x5:=[([w213,w2,w0,w1,w3,w4],[71,72,81,2,6,10,5,1,13,3,7,75,86,85,70,0]),([w214,w2,w0,w1,w3,w4],[71,34,4,80,11,70,5,81,8,9,3]),([w215,w2,w0,w1,w3,w4],[71,22,9,79,10,70,78,4,2,3,5,73]),([w2,w83,w0,w1,w3,w4],[78,2,3,10,8,1,6,4,70,81,14,77,71,80,75,0]),([w46,w2,w0,w1,w3,w4],[71,5,17,1,4,26,9,10,2,81,14,70,78,27,75,85,0]),([w2,w0,w41,w1,w3,w4],[71,4,9,17,7,8,5,72,6,13,14,70,32,81,0]),([w243,w2,w0,w1,w3,w4],[71,6,11,13,10,12,81,70,78,4,1,9,5]),([w2,w0,w35,w1,w8,w3,w4],[70,72,27,9,13,4,11,14,93,8,7,73]),([w16,w2,w34,w0,w1,w3,w4],[73,1,5,8,12,9,15,2,3,10,18,72,70,11,21,55,80,78,74,79,105,0]),([w16,w2,w65,w0,w1,w3,w4],[70,73,7,12,9,10,15,8,11,3,18,145,4,71,79,75,0]),([w2,w0,w1,w7,w3,w50,w4],[78,2,3,79,6,13,5,14,80,20,18,71,70,74,73,72,0])]
noncomputable def s9_G7x6:=[([w201,w2,w0,w1,w3,w4],[70,16,4,80,11,71,5,3,81,9,72]),([w202,w2,w0,w1,w3,w4],[70,30,9,79,10,71,78,8,4,2,3,5]),([w2,w67,w0,w1,w3,w4],[72,1,2,10,80,3,4,14,81,15,78,71,77,0]),([w111,w2,w0,w1,w3,w4],[71,79,70,13,6,2,3,80,8,5]),([w28,w2,w6,w0,w1,w3],[73,71,7,11,6,10,3,14,9,1,79,8,200,0]),([w16,w2,w0,w5,w1,w3,w4],[72,70,1,12,10,9,2,8,13,87,7,18,134,79,73,0]),([w16,w2,w0,w39,w1,w3,w4],[70,12,16,10,1,9,3,18,8,15,87,26,72,73,118,0])]
noncomputable def s9_G7x7:=[([w2,w168,w0,w1,w3,w4],[80,77,79,5,12,10,1,8,6,3,7,11,9,4,70,75]),([w22,w2,w0,w8,w3,w4],[71,73,7,6,3,8,14,10,17,33,35,77,85,0]),([w10,w0,w1,w3,w4],[80,79,2,3,7,1,5,6,13,10,4,11,9,77,85,0]),([w22,w2,w0,w1,w322,w4],[70,73,7,14,1,96,6,35,11,3,5,77,72,0]),([w37,w2,w0,w1,w7,w3,w4],[78,13,2,79,15,5,25,72,1,80,20,14,71,73,74,0])]
noncomputable def s9_G7x8:=[([w2,w29,w0,w179,w1,w3,w4],[70,73,4,72,32,10,11,9,2,3,5,71,84]),([w20,w2,w0,w5,w3,w4],[72,1,2,6,14,3,12,4,9,15,83,22,7,8,91,52,11,101,78,77,130,0]),([w6,w0,w18,w1,w3,w4],[73,6,11,7,3,9,4,2,141,1,71,79,28,5,70,81,0]),([w2,w6,w0,w18,w1,w3,w4],[73,71,3,11,4,6,9,79,5,82,81,78,88,0]),([w37,w2,w6,w0,w1,w3,w4],[81,11,15,9,7,2,4,36,71,79,82,1,77,5,17,16,75,80,88,0]),([w49,w2,w29,w0,w1,w3,w4],[115,5,71,17,73,22,14,38,11,2,9,10,1,70,80,0]),([w2,w29,w0,w1,w7,w3,w4],[73,32,72,12,17,8,20,18,2,3,31,25,115,13,6,33,70,78,117,74,0]),([w20,w2,w1,w8,w3,w4],[70,72,1,5,12,11,8,13,2,33,35,75,85,0]),([w28,w2,w1,w8,w3,w4],[71,9,93,1,8,15,13,11,14,2,10,62,21,4,175,73,75,108,0]),([w22,w20,w2,w0,w3,w4],[71,73,7,6,5,17,15,3,11,72,14,77,70,0])]
noncomputable def s9_G7x9:=[([w2,w0,w1,w180,w3,w4],[70,80,2,4,9,79,17,71,1,7,5,75]),([w236,w2,w0,w1,w3,w4],[70,80,79,3,6,11,10,5,7,1,77]),([w233,w2,w0,w1,w3,w4],[73,80,7,10,4,11,6,9,5,24,12,81,70,75])]
noncomputable def s9_G7x10:=[([w2,w0,w1,w124,w3,w4],[78,2,3,4,1,10,9,81,15,70,72,71,14,80,131,77,0]),([w217,w2,w29,w0,w1,w3,w4],[72,73,11,10,32,2,3,5,14,70,71,33,75,77]),([w111,w2,w0,w1,w7,w3,w4],[78,13,6,2,3,79,74,76,8,80,73,72,81,71,70,0]),([w36,w2,w6,w1,w3,w4],[81,6,11,77,4,2,3,1,12,9,79,82,19,16,5,111,73,71,0]),([w2,w169,w0,w1,w3,w4],[71,73,32,4,3,9,5,8,78,14,70,0]),([w2,w165,w0,w1,w3,w4],[70,4,11,13,3,71,78,5,81,77])]
noncomputable def s9_G7x11:=[([w2,w29,w0,w21,w1,w3,w4],[71,73,3,4,11,9,7,10,17,14,70,26,2,80,164,0]),([w2,w6,w0,w21,w1,w3,w4],[73,71,3,11,4,6,9,79,5,88,82,0]),([w2,w0,w1,w27,w7,w3,w4],[78,2,79,17,13,5,25,15,14,72,80,20,18,71,70,73,74,0]),([w77,w20,w2,w0,w1,w3,w4],[92,72,5,10,71,12,14,70,3,2,75,0]),([w22,w2,w0,w1,w3,w4],[73,70,7,14,96,1,35,11,3,77,75,71,0]),([w2,w6,w0,w5,w1,w3,w4],[1,2,4,3,9,8,110,87,7,75,77,70,71,80,79,10,11,0]),([w0,w1,w17,w3,w4],[131,2,3,1,4,10,81,5,15,7,9,70,71,75,85,0]),([w0,w5,w1,w17,w3,w4],[72,13,1,10,2,9,4,3,140,7,78,29,14,80,70,71,0]),([w2,w0,w1,w17,w3,w4],[71,80,9,4,70,2,81,5,75]),([w2,w0,w5,w1,w17,w3,w4],[72,70,2,4,9,13,10,80,14,83,78,81,87,0]),([w2,w0,w1,w30,w3,w4],[71,3,9,4,91,1,7,10,20,116,72,13,77,0]),([w2,w0,w5,w1,w30,w3,w4],[72,1,10,13,9,7,4,3,14,83,24,8,94,116,11,70,91,71,77,0]),([w61,w2,w0,w1,w7,w3,w4],[74,8,31,15,14,2,3,7,5,106,1,13,118,6,72,70,156,76,78,73,149,87,0])]
noncomputable def s9_G7x12:=[([w2,w0,w1,w44,w3,w4],[91,1,14,2,3,26,10,71,129,70,9,4,94,72,74,0]),([w22,w2,w0,w1,w26,w4],[70,73,7,14,11,3,21,10,96,2,1,8,35,77,0]),([w58,w2,w0,w1,w3,w4],[73,7,20,15,14,3,4,72,11,21,1,100,75,71,0]),([w64,w2,w0,w1,w7,w3,w4],[74,8,25,16,21,14,1,5,6,105,7,76,107,13,73,71,113,78,136,72,110,0])]
noncomputable def s9_G7x13:=[([w2,w0,w1,w321,w3,w4],[71,4,9,70,78,7,81,1,8,12,2,3,5]),([w2,w0,w176,w1,w3,w4],[80,75,79,32,5,13,10,8,11,4,17,71,77]),([w49,w2,w0,w5,w1,w3,w4],[98,78,2,13,14,70,38,83,8,80,3,9,73,0]),([w15,w2,w0,w5,w1,w4],[1,10,4,83,9,12,8,3,11,80,7,21,20,72,127,2,70,77,29,43,74,0]),([w2,w0,w1,w3,w50,w4],[71,79,3,5,70,2,80,1]),([w37,w2,w34,w0,w1,w3,w4],[78,10,4,15,25,7,9,2,5,80,71,72,73,1,12,79,0]),([w20,w52,w2,w0,w1,w3,w4],[101,71,9,12,36,5,4,15,39,81,70,73,35,2,75,76,0]),([w49,w2,w34,w0,w1,w3,w4],[159,78,3,6,14,5,2,73,38,9,71,80,70,0]),([w20,w2,w29,w0,w3,w4],[71,73,1,6,5,72,2,33,3,19,35,11,10,85,77]),([w15,w2,w34,w0,w1,w4],[71,73,4,7,11,5,9,10,1,80,6,0]),([w19,w2,w0,w5,w1,w4],[72,70,1,10,2,11,5,4,12,80,7,8,180,0])]
noncomputable def s9_G7x14:=[([w2,w0,w21,w1,w7,w3,w4],[78,3,12,79,6,24,20,14,73,80,18,71,70,72,74,0]),([w36,w2,w0,w1,w7,w3,w4],[78,73,6,3,12,79,24,5,14,7,18,80,70,72,74,0]),([w2,w0,w25,w1,w3,w4],[95,7,5,3,2,8,11,71,72,6,1,12,92,73,75,76,0]),([w10,w6,w0,w1,w3,w4],[79,77,5,6,7,3,11,8,2,1,9,4,114,10,132,0]),([w2,w0,w55,w1,w7,w3,w4],[72,1,13,2,15,8,74,14,7,12,3,87,6,79,76,106,78,98,73,118,0]),([w37,w0,w1,w27,w3,w4],[71,72,13,11,2,10,7,79,5,4,81,75]),([w48,w2,w0,w5,w1,w4],[70,4,2,13,80,10,3,5,83,98,1,7,74,86,0]),([w2,w0,w1,w26,w3,w4],[96,7,14,2,10,3,8,70,73,13,1,90,17,4,72,74,0]),([w2,w54,w0,w1,w7,w3,w4],[73,7,6,74,15,16,8,21,5,1,114,76,13,105,110,79,78,72,107,0]),([w2,w0,w1,w3,w23,w4],[71,3,5,136,1,171,7,31,13,2,14,10,75,70,0]),([w31,w2,w0,w1,w7,w3,w4],[73,7,15,20,24,6,8,14,133,1,126,31,3,18,74,136,78,72,182,0])]
noncomputable def s9_G7x15:=[([w22,w79,w2,w0,w1,w3,w4],[90,73,14,11,70,17,5,71,2,3,77,0]),([w22,w2,w0,w5,w1,w3,w4],[72,70,1,14,13,9,4,7,10,8,21,17,91,73,87,71,0]),([w19,w20,w2,w0,w3,w4],[72,1,2,10,11,5,12,109,3,8,6,22,7,4,17,15,70,101,77,75,157,0]),([w51,w2,w29,w0,w1,w3,w4],[115,72,10,17,9,11,31,38,7,4,71,1,33,14,78,70,77]),([w2,w0,w179,w1,w3,w4],[71,3,9,4,70,2,78,81,5,77]),([w2,w0,w5,w8,w3,w4],[1,4,91,14,21,83,3,6,13,8,9,15,75,7,121,10,17,70,94,78,77,96,0]),([w0,w18,w1,w3,w4],[132,3,5,6,2,7,9,70,4,11,78,1,23,71,77,86,0]),([w2,w0,w18,w1,w3,w4],[70,79,4,9,71,3,78,5,77])]
noncomputable def s9_G7x16:=[([w239,w2,w0,w1,w3,w4],[70,79,2,78,4,11,13,71,27,10,5,75]),([w2,w265,w0,w1,w3,w4],[73,72,11,1,12,2,15,3,5,4,14,13,6,10,84,89,0]),([w2,w6,w21,w1,w3,w4],[81,3,9,6,4,11,32,12,2,88,79,82,77,5,71,132,0]),([w79,w2,w29,w0,w1,w3,w4],[117,73,11,17,5,10,4,71,9,70,7,75,0]),([w230,w2,w0,w1,w3,w4],[70,73,10,11,78,2,32,13,6,75,1,5,77]),([w200,w2,w0,w1,w3,w4],[70,73,78,3,13,11,7,2,6,1,5,71,77,86,85,0]),([w232,w2,w0,w1,w3,w4],[73,70,6,11,78,3,79,10,1,5,132,77,71]),([w164,w2,w0,w1,w3,w4],[71,73,7,3,5,15,72,77,1,11,14,75,70]),([w22,w51,w2,w0,w1,w3,w4],[100,70,4,17,24,14,9,21,38,78,71,72,35,3,77,74,0]),([w2,w29,w0,w1,w3,w4],[72,73,32,11,10,2,3,5,70,33,71,84,75,77])]
noncomputable def s9_G7x17:=[([w48,w2,w29,w0,w1,w3,w4],[117,14,70,12,72,16,5,39,10,1,3,71,11,79,0]),([w48,w2,w6,w0,w1,w3,w4],[114,81,3,6,5,71,39,82,8,79,2,4,72,0]),([w52,w2,w0,w1,w8,w3,w4],[97,71,5,24,4,9,36,94,70,39,81,33,2,73]),([w240,w2,w0,w1,w3,w4],[81,80,2,13,11,10,4,75,1,5,23,36,25,71,77]),([w16,w2,w0,w35,w1,w3],[70,72,1,10,12,14,4,7,5,11,79,13,75,0])]
noncomputable def s9_G7x18:=[([w37,w2,w0,w1,w3,w4],[71,80,79,2,13,11,10,75,1,5,89]),([w2,w29,w0,w1,w27,w3,w4],[70,72,2,9,10,4,1,11,12,5,71,27,3,79,73,0]),([w2,w6,w0,w1,w27,w3,w4],[81,9,15,11,2,1,4,71,36,79,82,7,5,17,16,75,77,80,88,0]),([w15,w2,w29,w0,w1,w3,w4],[71,72,1,73,20,17,4,8,10,19,2,3,96,80]),([w22,w15,w2,w0,w1,w3,w4],[71,73,4,7,17,3,14,8,96,72,1,11,10,0]),([w15,w2,w6,w0,w1,w3,w4],[73,71,17,1,8,4,11,3,6,110,19,2,20,133,80,72,0]),([w12,w2,w6,w0,w1,w3,w4],[73,6,1,8,2,15,4,39,110,113,71,19,14,28,3,0]),([w2,w266,w0,w1,w3,w4],[72,73,1,11,10,12,2,22,5,71,62,84,75,85,70]),([w16,w2,w29,w0,w1,w3,w4],[70,73,72,1,12,9,2,8,11,10,5,95,79]),([w19,w2,w0,w8,w3,w4],[70,4,91,1,8,5,11,10,6,13,3,33,9,15,7,174,72,77,109,0]),([w19,w2,w6,w0,w1,w3,w4],[1,2,4,8,3,11,5,106,16,82,110,7,72,77,71,70,9,80,10,79,0])]
noncomputable def s9_G7x19:=[([w2,w0,w1,w304,w3,w4],[70,80,2,79,15,9,4,1,7,11,10,5,77,95]),([w246,w2,w0,w1,w3,w4],[80,75,79,5,1,13,10,7,2,77,11,23,15,70]),([w28,w2,w0,w5,w1,w3,w4],[1,3,9,2,10,8,14,107,22,87,83,7,73,75,70,71,4,79,11,80,0]),([w20,w51,w2,w0,w1,w3,w4],[92,72,71,10,31,15,38,2,78,3,35,9,11,14,70,0]),([w49,w2,w6,w0,w1,w3],[71,9,3,6,79,11,2,14,82,111,19,1,76,85,0]),([w22,w20,w2,w0,w1,w3,w4],[71,73,7,5,72,1,14,77,75,70,0]),([w20,w2,w34,w0,w1,w3,w4],[72,73,1,71,5,26,10,6,77,9,91,0]),([w2,w6,w0,w1,w7,w3],[110,1,3,6,18,2,8,79,5,4,7,76,15,71,73,20,72,80,0]),([w32,w2,w0,w1,w7,w3,w4],[72,1,21,18,25,8,13,5,134,7,6,128,2,20,74,149,78,73,176,0])]
noncomputable def s9_G7x20:=[([w2,w0,w1,w44,w8,w3,w4],[70,4,9,1,21,91,10,26,8,15,71,129,33,3,14,72,0]),([w2,w0,w1,w7,w3,w24,w4],[1,2,13,8,173,6,7,5,14,149,25,12,18,119,74,72,70,20,78,73,169,0]),([w37,w2,w0,w5,w3,w4],[78,13,10,75,9,3,2,7,17,4,80,83,1,22,14,98,72,70,0]),([w2,w29,w1,w8,w3,w4],[70,72,1,13,12,11,2,5,10,75,73,71,0]),([w2,w6,w1,w8,w3,w4],[1,5,93,15,8,9,82,13,2,4,6,21,77,11,99,12,71,97,81,75,95,0])]
noncomputable def s9_G7x21:=[([w19,w2,w0,w27,w3,w4],[78,2,4,70,11,3,17,1,5,12,10,80,197,16,9,109,72,0]),([w77,w37,w0,w1,w3,w4],[70,12,80,79,32,8,7,4,1,5,71,2,75,0]),([w48,w2,w0,w35,w1,w3,w4],[158,81,2,13,5,14,3,72,39,4,79,70,71,0]),([w2,w34,w0,w1,w187,w3,w4],[73,26,5,15,9,14,12,10,7,91,1,94,72,11,78,77,70]),([w15,w2,w0,w1,w56,w3,w4],[71,4,11,1,17,96,2,8,14,7,10,142,72,5,20,0]),([w22,w52,w2,w0,w1,w3,w4],[90,73,70,11,24,25,39,4,81,2,35,10,3,5,71,0]),([w2,w29,w0,w1,w8,w3,w4],[70,73,32,4,8,72,10,11,9,5,71,0]),([w2,w6,w0,w1,w8,w3,w4],[73,71,7,6,11,4,9,8,1,13,15,5,95,72,82,88,0]),([w2,w0,w1,w142,w3,w4],[73,7,15,5,2,13,3,9,70,1,8,14,155,100,85,0]),([w2,w0,w1,w187,w3,w4],[70,2,9,4,91,7,1,10,73,5,12,15,11,72,0]),([w2,w0,w1,w33,w3,w4],[70,2,9,4,93,7,1,11,18,103,77,6,75,0])]
noncomputable def s9_G7x22:=[([w19,w37,w2,w0,w3,w4],[70,80,11,13,10,4,5,72,3,2,1,22,7,109,75,184,0]),([w2,w0,w1,w307,w3,w4],[70,79,2,4,9,78,1,17,15,5,11,10,75,77,71]),([w2,w0,w1,w308,w3,w4],[70,80,2,4,9,81,1,25,36,5,11,10,75,77,71]),([w15,w2,w0,w35,w1,w3,w4],[72,1,14,4,21,17,8,3,2,11,20,73,7,71,105,15,10,79,81,80,0]),([w45,w2,w0,w1,w3,w4],[70,14,12,7,9,27,4,11,3,78,5,71,81,26,77,86,0]),([w15,w2,w0,w38,w1,w3,w4],[71,17,11,1,4,6,2,20,8,21,110,27,73,3,72,105,0])]
noncomputable def s9_G7x23:=[([w2,w34,w0,w35,w1,w3,w4],[73,72,15,14,26,27,9,21,40,2,41,3,4,11,10,79,81,80,78,0]),([w2,w0,w38,w1,w3,w4],[105,7,3,5,16,27,6,110,71,21,113,4,73,76,75,70,0]),([w2,w0,w21,w35,w1,w3,w4],[81,9,11,3,12,24,7,4,14,15,79,70,73,72,71,80,0]),([w36,w2,w0,w35,w1,w3,w4],[73,70,11,1,12,5,24,3,15,79,4,14,72,7,80,0]),([w2,w0,w5,w27,w3,w4],[78,2,4,13,9,10,1,17,3,166,80,83,75,14,70,131,0]),([w2,w0,w1,w87,w3,w4],[81,2,3,5,27,15,1,11,70,4,78,9,79,71,77,0])]
noncomputable def s9_G7x24:=[([w2,w0,w178,w1,w3,w4],[70,72,32,2,4,5,12,11,8,71,75,81,0]),([w2,w0,w119,w1,w3,w4],[81,2,3,5,1,6,11,4,70,79,78,9,71,132,73,75,0]),([w2,w82,w0,w1,w3,w4],[81,2,3,11,8,1,15,5,75,70,78,71,79,77,0]),([w242,w2,w0,w1,w3,w4],[72,79,1,11,9,10,13,4,14,15,17,78,71,77]),([w2,w0,w1,w47,w3,w4],[93,7,5,2,3,27,11,70,124,71,4,9,97,73,76,0]),([w62,w2,w0,w1,w3,w4],[72,1,18,5,2,12,9,73,15,10,7,101,70,52,77,86,0]),([w2,w0,w1,w56,w3,w4],[70,2,4,96,1,14,7,142,17,5,71,29,72,0]),([w2,w0,w1,w299,w3,w4],[70,73,2,7,14,13,9,1,10,8,22,25,86,71,0]),([w11,w2,w0,w1,w3,w4],[87,1,2,15,5,8,118,12,22,98,75,7,10,13,71,76,38,20,77,0]),([w32,w2,w0,w1,w3,w4],[72,1,21,18,134,5,2,7,25,9,6,4,3,128,20,71,77,0])]
noncomputable def s9_G7x25:=[([w2,w166,w0,w1,w3,w4],[70,72,1,2,11,10,12,5,73,7,75,77]),([w2,w68,w0,w1,w3,w4],[73,79,5,6,1,2,3,70,9,81,78,11,75,0]),([w95,w2,w0,w1,w3,w4],[73,7,15,107,12,5,3,1,2,10,9,41,159,21,70,75,77,0]),([w2,w0,w1,w295,w3,w4],[72,27,106,2,15,7,3,12,5,11,4,41,70,158,71,77])]
noncomputable def s9_G7x26:=[([w2,w0,w5,w1,w8,w3,w4],[72,70,1,13,9,4,10,8,7,21,6,14,83,96,73,87,0]),([w2,w0,w1,w8,w3,w4],[70,4,9,71,1,8,93,91,7,33,5,77,75]),([w221,w2,w0,w1,w3,w4],[71,72,27,40,3,2,95,13,19,1,5,75,73,0]),([w2,w6,w0,w1,w33,w3,w4],[73,7,11,36,4,1,9,2,5,82,97,8,103,10,71,93,70,75,0]),([w51,w2,w0,w1,w8,w3,w4],[94,71,4,9,24,38,15,97,70,78,33,3,14,72]),([w2,w34,w0,w1,w8,w3,w4],[71,73,26,4,6,9,10,5,91,8,1,72]),([w20,w2,w0,w1,w3,w323],[71,72,1,5,7,95,13,2,35,10,20,75,73,0]),([w2,w0,w35,w1,w27,w3,w4],[70,2,9,72,4,79,11,13,14,71,73,0]),([w2,w0,w1,w8,w7,w3,w4],[1,8,13,6,5,14,21,15,93,91,70,72,73,7,94,33,20,18,78,71,74,97,0]),([w16,w20,w2,w0,w1,w3,w4],[70,72,1,9,12,2,8,5,95,73,7,11,10,0]),([w19,w28,w2,w0,w1,w3,w4],[1,8,2,10,3,11,41,40,16,22,107,106,108,109,7,73,72,9,4,5,79,80,70,0])]
noncomputable def s9_G7x27:=[([w113,w0,w1,w27,w3,w4],[70,2,4,80,79,7,5,71,8,75,0]),([w20,w2,w0,w1,w7,w3,w4],[72,1,2,31,15,8,20,6,14,73,5,7,101,71,13,35,95,78,91,74,92,0]),([w2,w0,w284,w1,w3,w4],[71,80,3,4,9,70,5,79,7,77]),([w2,w0,w170,w1,w3,w4],[71,80,3,4,9,79,12,5,1,7,70,75]),([w77,w2,w29,w0,w1,w3,w4],[115,72,10,5,12,14,70,11,4,71,1,75,77,0]),([w2,w0,w289,w1,w3,w4],[71,80,3,4,9,81,5,7,12,24,10,77,75,70]),([w52,w2,w29,w0,w1,w3,w4],[117,73,11,12,4,10,25,39,1,9,70,7,33,5,81,71,75]),([w16,w2,w6,w0,w1,w3],[1,11,9,82,4,15,8,2,10,3,73,7,18,79,139,71,75,28,42,76,0])]
noncomputable def s9_G7x28:=[([w110,w2,w0,w1,w3,w4],[73,7,15,11,12,3,72,2,5,18,1,115,10,70,75,0]),([w22,w20,w2,w1,w3,w4],[70,72,1,2,5,11,12,13,10,75,73,71,0]),([w22,w28,w2,w1,w3,w4],[73,7,3,5,9,16,17,10,14,108,2,1,13,8,12,71,21,100,75,77,154,0]),([w14,w2,w0,w1,w3,w4],[72,1,95,5,2,36,11,7,12,4,14,77,70,92,35,42,75,0]),([w2,w0,w35,w1,w144,w3,w4],[81,72,2,9,14,4,11,13,79,70,71,73,0]),([w2,w0,w1,w188,w3,w4],[71,3,4,5,1,93,7,72,6,21,11,10,14,75,73,0]),([w28,w2,w21,w1,w3,w4],[81,3,9,71,10,2,12,19,6,14,11,79,4,16,108,152,73,70,0]),([w28,w36,w2,w1,w3,w4],[73,71,6,11,10,1,3,14,2,9,79,19,16,108,77,152,0]),([w20,w2,w0,w1,w3,w4],[72,71,1,5,95,2,19,35,10,75,70,77,0])]
noncomputable def s9_G7x29:=[([w22,w2,w0,w35,w1,w3,w4],[73,72,7,70,14,27,11,13,75,4,93,0]),([w62,w2,w34,w0,w1,w3,w4],[72,73,18,1,21,5,9,26,10,15,101,78,70,77,0]),([w20,w2,w6,w0,w1,w3,w4],[73,71,7,5,6,9,4,1,11,8,12,15,93,72,88,70,0]),([w2,w0,w118,w1,w3],[79,5,2,80,3,7,1,6,13,71,9,85,75,70,0]),([w11,w2,w0,w5,w1,w3,w4],[72,1,13,12,10,8,9,3,87,7,2,70,98,38,15,5,29,0]),([w58,w2,w0,w35,w1,w3,w4],[73,72,20,7,15,14,4,27,11,24,100,81,75,71,0]),([w2,w0,w1,w3,w24,w4],[70,2,149,1,14,173,7,11,25,6,5,3,77,71,0]),([w2,w0,w1,w42,w3,w4],[70,4,9,12,1,8,14,73,13,6,5,71,32,78,0]),([w2,w0,w25,w1,w3],[1,2,6,11,14,8,3,5,72,12,71,7,85,84,75,95,0]),([w15,w2,w53,w0,w1,w3,w4],[71,72,1,17,4,11,21,8,10,2,20,9,122,70,77,86,0]),([w14,w2,w6,w0,w1,w3,w4],[73,7,11,5,36,1,4,2,9,92,8,14,16,28,81,93,88,72,0])]
noncomputable def s9_G7x30:=[([w2,w53,w0,w1,w3,w4],[72,1,10,11,2,12,71,34,9,8,7,4,20,122,33,117,70,86,0]),([w20,w2,w0,w25,w1,w3,w4],[71,72,1,5,95,2,8,11,15,19,35,75,73,0])]
noncomputable def s9_D7:=(BN (BN (BN (BN (BN (BL s9_G7x0) (BN (BL s9_G7x1) (BL s9_G7x2))) (BN (BN (BL s9_G7x3) (BL s9_G7x4)) (BN (BL s9_G7x5) (BL s9_G7x6)))) (BN (BL s9_G7x7) (BN (BL s9_G7x8) (BL s9_G7x9)))) (BN (BN (BN (BL s9_G7x10) (BN (BL s9_G7x11) (BL s9_G7x12))) (BN (BL s9_G7x13) (BL s9_G7x14))) (BN (BN (BL s9_G7x15) (BL s9_G7x16)) (BN (BL s9_G7x17) (BL s9_G7x18))))) (BN (BN (BN (BL s9_G7x19) (BL s9_G7x20)) (BN (BN (BL s9_G7x21) (BL s9_G7x22)) (BN (BL s9_G7x23) (BN (BL s9_G7x24) (BL s9_G7x25))))) (BN (BN (BL s9_G7x26) (BN (BL s9_G7x27) (BL s9_G7x28))) (BN (BL s9_G7x29) (BL s9_G7x30)))))
set_option maxHeartbeats 0 in theorem s9_C7x0 : K true s9_T s9_t 6 s9_D6 s9_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x1 : K true s9_T s9_t 6 s9_D6 s9_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x2 : K true s9_T s9_t 6 s9_D6 s9_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x3 : K true s9_T s9_t 6 s9_D6 s9_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x4 : K true s9_T s9_t 6 s9_D6 s9_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x5 : K true s9_T s9_t 6 s9_D6 s9_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x6 : K true s9_T s9_t 6 s9_D6 s9_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x7 : K true s9_T s9_t 6 s9_D6 s9_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x8 : K true s9_T s9_t 6 s9_D6 s9_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x9 : K true s9_T s9_t 6 s9_D6 s9_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x10 : K true s9_T s9_t 6 s9_D6 s9_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x11 : K true s9_T s9_t 6 s9_D6 s9_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x12 : K true s9_T s9_t 6 s9_D6 s9_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x13 : K true s9_T s9_t 6 s9_D6 s9_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x14 : K true s9_T s9_t 6 s9_D6 s9_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x15 : K true s9_T s9_t 6 s9_D6 s9_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x16 : K true s9_T s9_t 6 s9_D6 s9_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x17 : K true s9_T s9_t 6 s9_D6 s9_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x18 : K true s9_T s9_t 6 s9_D6 s9_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x19 : K true s9_T s9_t 6 s9_D6 s9_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x20 : K true s9_T s9_t 6 s9_D6 s9_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x21 : K true s9_T s9_t 6 s9_D6 s9_G7x21 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x22 : K true s9_T s9_t 6 s9_D6 s9_G7x22 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x23 : K true s9_T s9_t 6 s9_D6 s9_G7x23 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x24 : K true s9_T s9_t 6 s9_D6 s9_G7x24 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x25 : K true s9_T s9_t 6 s9_D6 s9_G7x25 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x26 : K true s9_T s9_t 6 s9_D6 s9_G7x26 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x27 : K true s9_T s9_t 6 s9_D6 s9_G7x27 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x28 : K true s9_T s9_t 6 s9_D6 s9_G7x28 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C7x29 : K true s9_T s9_t 6 s9_D6 s9_G7x29 = true := rfl
theorem s9_C7x30 : K true s9_T s9_t 6 s9_D6 s9_G7x30 = true := rfl
theorem s9_I7 : LevelNT true s9_T 7 s9_D7 := (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I6 s9_C7x0) (LN (LL s9_B s9_W s9_I6 s9_C7x1) (LL s9_B s9_W s9_I6 s9_C7x2))) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x3) (LL s9_B s9_W s9_I6 s9_C7x4)) (LN (LL s9_B s9_W s9_I6 s9_C7x5) (LL s9_B s9_W s9_I6 s9_C7x6)))) (LN (LL s9_B s9_W s9_I6 s9_C7x7) (LN (LL s9_B s9_W s9_I6 s9_C7x8) (LL s9_B s9_W s9_I6 s9_C7x9)))) (LN (LN (LN (LL s9_B s9_W s9_I6 s9_C7x10) (LN (LL s9_B s9_W s9_I6 s9_C7x11) (LL s9_B s9_W s9_I6 s9_C7x12))) (LN (LL s9_B s9_W s9_I6 s9_C7x13) (LL s9_B s9_W s9_I6 s9_C7x14))) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x15) (LL s9_B s9_W s9_I6 s9_C7x16)) (LN (LL s9_B s9_W s9_I6 s9_C7x17) (LL s9_B s9_W s9_I6 s9_C7x18))))) (LN (LN (LN (LL s9_B s9_W s9_I6 s9_C7x19) (LL s9_B s9_W s9_I6 s9_C7x20)) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x21) (LL s9_B s9_W s9_I6 s9_C7x22)) (LN (LL s9_B s9_W s9_I6 s9_C7x23) (LN (LL s9_B s9_W s9_I6 s9_C7x24) (LL s9_B s9_W s9_I6 s9_C7x25))))) (LN (LN (LL s9_B s9_W s9_I6 s9_C7x26) (LN (LL s9_B s9_W s9_I6 s9_C7x27) (LL s9_B s9_W s9_I6 s9_C7x28))) (LN (LL s9_B s9_W s9_I6 s9_C7x29) (LL s9_B s9_W s9_I6 s9_C7x30)))))
noncomputable def s9_G8x0:=[([w51,w2,w0,w1,w3,w4],[79,15,24,38,2,86,4,3,7,1,9,11,5,14,0]),([w2,w0,w1,w27,w3,w4],[12,5,14,9,4,15,2,79,1,70,131,11,17,32,27,71,53,7,10,78,81,0]),([w19,w2,w0,w1,w3,w4],[1,2,10,8,86,4,70,3,16,11,106,7,5,72,80,9,13,0]),([w16,w2,w0,w1,w3,w4],[1,2,11,8,85,9,70,15,3,12,10,118,7,18,79,4,0]),([w2,w34,w0,w1,w3,w4],[1,15,14,26,10,3,86,73,12,2,5,80,9,21,11,77,85,0]),([w15,w2,w0,w1,w3,w4],[1,6,10,8,17,86,4,12,71,11,2,105,7,21,20,80,5,3,0]),([w112,w2,w0,w1,w3,w4],[80,14,15,79,20,2,3,1,13,9,7,12,19,8,77,10,71,0]),([w2,w0,w21,w1,w3,w4],[15,5,10,3,9,4,70,7,12,80,132,11,14,32,26,19,1,71,78,81,0]),([w79,w2,w0,w1,w3,w4],[80,17,79,5,2,7,6,13,4,9,10,1,12,51,32,23,71,85,0]),([w36,w2,w0,w1,w3,w4],[3,5,4,11,6,70,1,10,8,80,12,73,9,14,71,7,51,85,78,0]),([w2,w0,w5,w1,w3,w4],[1,12,14,86,13,10,3,7,87,75,2,80,9,4,11,0]),([w48,w2,w0,w1,w3,w4],[80,14,2,3,7,6,27,5,4,79,70,71,86,0])]
noncomputable def s9_G8x1:=[([w22,w2,w0,w1,w3,w4],[1,11,10,14,7,73,13,3,70,17,5,96,4,21,9,2,6,35,84,85,86,0]),([w2,w0,w1,w7,w3,w4],[1,12,15,8,13,85,86,3,14,6,79,5,7,20,2,18,80,0]),([w37,w2,w0,w1,w3,w4],[2,5,4,13,11,71,8,17,7,79,10,9,78,14,1,54,75,70,86,81,0]),([w49,w2,w0,w1,w3,w4],[79,5,2,3,7,6,1,14,11,80,70,9,26,85,71,0]),([w2,w29,w0,w1,w3,w4],[1,11,10,5,14,72,3,2,32,73,17,12,13,6,33,84,75,77,86,85,0]),([w2,w6,w0,w1,w3,w4],[1,15,5,85,11,3,2,7,110,6,77,79,4,9,10,0])]
noncomputable def s9_G8x2:=[([w2,w0,w1,w8,w3,w4],[1,11,10,8,4,9,71,13,6,21,91,5,93,7,70,15,14,33,2,3,84,0]),([w113,w2,w0,w1,w3,w4],[80,18,24,5,79,2,3,7,6,4,1,15,8,53,75,11,70,0]),([w77,w2,w0,w1,w3,w4],[80,12,14,79,3,32,5,6,4,70,7,15,1,54,11,9,86,0]),([w52,w2,w0,w1,w3,w4],[80,12,25,39,85,9,4,10,7,6,1,13,14,5,0]),([w2,w0,w35,w1,w3,w4],[1,12,5,85,13,15,11,72,3,27,14,4,79,7,10,75,86,0]),([w20,w2,w0,w1,w3,w4],[7,11,10,5,1,72,6,2,71,12,14,95,9,4,15,13,3,35,84,86,85,0]),([w28,w2,w0,w1,w3,w4],[1,6,11,8,85,22,9,71,2,10,14,7,107,73,79,4,0])]
noncomputable def s9_D8:=(BN (BN (BL s9_G8x0) (BL s9_G8x1)) (BL s9_G8x2))
set_option maxHeartbeats 0 in theorem s9_C8x0 : K true s9_T s9_t 7 s9_D7 s9_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C8x1 : K true s9_T s9_t 7 s9_D7 s9_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C8x2 : K true s9_T s9_t 7 s9_D7 s9_G8x2 = true := rfl
theorem s9_I8 : LevelNT true s9_T 8 s9_D8 := (LN (LN (LL s9_B s9_W s9_I7 s9_C8x0) (LL s9_B s9_W s9_I7 s9_C8x1)) (LL s9_B s9_W s9_I7 s9_C8x2))
noncomputable def s9_G9x0:=[([w2,w0,w1,w3,w4],[1,2,6,11,10,5,3,14,13,7,86,85,12,15,4,9,0])]
noncomputable def s9_D9:=(BL s9_G9x0)
theorem s9_C9x0 : K true s9_T s9_t 8 s9_D8 s9_G9x0 = true := rfl
theorem s9_I9 : LevelNT true s9_T 9 s9_D9 := (LL s9_B s9_W s9_I8 s9_C9x0)
theorem s9_L : LowN true s9_R s9_T 10 := lowSearchT s9_B s9_I9 48 (rfl)
def stop_T : Nat := 0x3333eeaa67cfae0a3333eeaa67cfae0a
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,1,5),(3,2,10),(4,0,16),(5,5,37)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffffffff00000000ffffffff,10,[2,0,4,1,3])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s9_B s9_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D9 : BTree StP := BL []
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := levelEmpty
noncomputable def stop_G10x0:=[([w2,w0,w1,w3,w4,w324],[1])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (14757189138309468661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 272222091281721155677543316387823374837
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨1, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨1, by omega⟩ ⟨5, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨5, by omega⟩ ⟨13, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨1, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨5, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨13, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [10]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127770__k13

theorem PEqualNP.Outside.V_meta_127770__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757189138309468661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757189138309468661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127770__k13.Main.upper, PEqualNP.Outside.V_meta_127770__k13.LB.lower⟩
