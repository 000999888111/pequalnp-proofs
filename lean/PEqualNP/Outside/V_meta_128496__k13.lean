import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128496__k13

theorem engine_credit_bchase_V_meta_127349_k13_Apache2 : True := trivial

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
def w0:=0xffff0000ffff0000ffff0000ffff0000
def w1:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w2:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xcccccccccccccccccccccccccccccccc
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w7:=0xffffff00ffffff00ffffff00ffffff00
def w8:=0xcccccccc00000000cccccccc00000000
def w9:=0xffffff0000000000ffffff0000000000
def w10:=0x33333333000000003333333300000000
def w11:=0xffccffccffccffccffccffccffccffcc
def w12:=0xff000000ff000000ff000000ff000000
def w13:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w14:=0xffff000000000000ffff000000000000
def w15:=0xffffccccffffccccffffccccffffcccc
def w16:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w17:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w18:=0xff00ff0000000000ff00ff00000000
def w19:=0xc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0
def w20:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w21:=0xffffff0000000000ffffff00
def w22:=0xffffcccc00000000ffffcccc00000000
def w23:=0xff00ff0000000000ff00ff0000000000
def w24:=0xffff000000000000ffff0000
def w25:=0xf0f0f0f0f0000000f0f0f0f0f0
def w26:=0xcccc0000cccc0000cccc0000cccc
def w27:=0xff000000ff000000ff000000ff00
def w28:=0xff000000ff000000ff000000ff0000
def w29:=0x33330000333300003333000033330000
def w30:=0xf0f0f0f0f0f00000f0f0f0f0f0f0
def w31:=0xffccff00ffccff00ffccff00ffccff00
def w32:=0xcccc0000cccc0000cccc0000cccc0000
def w33:=0xff33ff3300000000ff33ff3300000000
def w34:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w35:=0xffccffccff00ff00ffccffccff00ff00
def w36:=0xff00cc00ff00cc00ff00cc00ff00cc
def w37:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w38:=0xffccffcc00000000ffccffcc00000000
def w39:=0xcccccc00cccccc00cccccc00cccccc00
def w40:=0xffff00ccffff00ccffff00ccffff00cc
def w41:=0xff00ff00ffffff00ff00ff00ffffff00
def w42:=0xffffff00ff00ff00ffffff00ff00ff00
def w43:=0xffffff00ffff0000ffffff00ffff0000
def w44:=0x33003300330033003300330033003300
def w45:=0x33333300333333003333330033333300
def w46:=0xaaaa0088aaaa0088aaaa0088aaaa0088
def w47:=0xcccc0000ffff0000cccc0000ffff0000
def w48:=0x2aa02aa02aa02aa02aa02aa02aa02aa
def w49:=0xccccccccffffffccccccccccffffffcc
def w50:=0xffccff00ffffff00ffccff00ffffff00
def w51:=0xaa00aaaaaaaaaa00aa00aaaaaaaaaa
def w52:=0xff0000ffff000000ff0000ffff0000
def w53:=0xaaaa00aaaaaa00aaaaaa00aaaaaa00aa
def w54:=0xcccccc00ffffff00cccccc00ffffff00
def w55:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w56:=0xc000c0f0f0f0f000c000c0f0f0f0f0
def w57:=0xf000f0f0f0f0f000f000f0f0f0f0f0
def w58:=0xccccccccffffccccccccccccffffcccc
def w59:=0xffff000000000000ffff00000000
def w60:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w61:=0xffffffffff00ff00ffffffffff00ff00
def w62:=0xffffcccc00000000ffffcccc
def w63:=0x50505050505050505050505050505050
def w64:=0xff33ff33ff00ff00ff33ff33ff00ff00
def w65:=0xf000f000f000f000f000f000f000f0
def w66:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w67:=0xaaaa0000aaaa0000aaaa0000aaaa
def w68:=0xff005500ff005500ff005500ff005500
def w69:=0xfcfc0000fcfc0000fcfc0000fcfc
def w70:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w71:=0xcccccccc00cc00cccccccccc00cc00cc
def w72:=0xccccccccffff0000ccccccccffff0000
def w73:=0xcccccccc00000000cccccccc
def w74:=0xffcc0000ffcc0000ffcc0000ffcc
def w75:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc
def w76:=0xf0f00000f0f00000f0f00000f0f0000
def w77:=0xa0a08080a0a08080a0a08080a0a08080
def w78:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w79:=0xc0c0c0c0f0f0f0c0c0c0c0c0f0f0f0c0
def w80:=0xcccccccc0000cccccccccccc0000cccc
def w81:=0xffffccccccccccccffffcccccccccccc
def w82:=0xffffccccffff0000ffffccccffff0000
def w83:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w84:=0x3030000030300000303000003030000
def w85:=0x3300ff003300ff003300ff003300ff00
def w86:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w87:=0xff00f000ff00f000ff00f000ff00f000
def w88:=0xffccff0000000000ffccff0000000000
def w89:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w90:=0xffffffffccccccccffffffffcccccccc
def w91:=0xff00ff0000000000ff00ff00
def w92:=0x33330000ffff000033330000ffff0000
def w93:=0xf0f000c0f0f000c0f0f000c0f0f000c0
def w94:=0xf0f000f0f0f000f0f0f000f0f0f000f0
def w95:=0xfafafafafafafafafafafafafafafafa
def w96:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w97:=0x33003300ff00ff0033003300ff00ff00
def w98:=0x33333300000000003333330000000000
def w99:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w100:=0xccffccccccffccccccffccccccffcccc
def w101:=0xfc00ff00fc00ff00fc00ff00fc00ff00
def w102:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w103:=0xffff333300000000ffff333300000000
def w104:=0xffff3333ffff0000ffff3333ffff0000
def w105:=0xcccccccccccc0000cccccccccccc
def w106:=0xc0c0c0c0f0f0c0c0c0c0c0c0f0f0c0c0
def w107:=0xecececececececececececececececec
def w108:=0xff330000ff330000ff330000ff330000
def w109:=0xffccccccffccccccffccccccffcccccc
def w110:=0xffccffccccccccccffccffcccccccccc
def w111:=0xffffffffffff0000ffffffffffff0000
def w112:=0xc0c0f0f0f0f00000c0c0f0f0f0f0
def w113:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w114:=0x22222222222222222222222222222222
def w115:=0xacacacacacacacacacacacacacacacac
def w116:=0xfeaafeaafeaafeaafeaafeaafeaafeaa
def w117:=0xff00ff000000ff00ff00ff000000ff00
def w118:=0xff33ff00ff33ff00ff33ff00ff33ff00
def w119:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w120:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w121:=0xffffff000000ff00ffffff000000ff00
def w122:=0xff00ff00ff000000ff00ff00ff00
def w123:=0xcc0000ffff000000cc0000ffff0000
def w124:=0xcc00ccffff00cc00cc00ccffff00cc
def w125:=0xff00000000000000ff000000000000
def w126:=0x33333333330033003333333333003300
def w127:=0x333333ff00000000333333ff00000000
def w128:=0x3333cccc3333cccc3333cccc3333cccc
def w129:=0x33ff33ff0000000033ff33ff00000000
def w130:=0x5500ff005500ff005500ff005500ff00
def w131:=0xc0c0c0f0f0f0f0f0c0c0c0f0f0f0f0f0
def w132:=0xcc00cc00ff00ff00cc00cc00ff00ff00
def w133:=0xcccccccccc00cc00cccccccccc00cc00
def w134:=0xf000f000f000f000f000f000f000f000
def w135:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w136:=0xffff0000ff000000ffff0000ff000000
def w137:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w138:=0xffffffccccccccccffffffcccccccccc
def w139:=0x2200aaaaaaaaaa002200aaaaaaaaaa
def w140:=0x330033000000000033003300000000
def w141:=0xaa008800aa008800aa008800aa0088
def w142:=0xcc00cccccccccc00cc00cccccccccc
def w143:=0x3ff000003ff000003ff000003ff0000
def w144:=0x33333030333330303333303033333030
def w145:=0x33333300ffffff0033333300ffffff00
def w146:=0x3333ff330000ff003333ff330000ff00
def w147:=0x5454fcfc5454fcfc5454fcfc5454fcfc
def w148:=0x55005500550055005500550055005500
def w149:=0x88888888888888888888888888888888
def w150:=0xaaaa888800000000aaaa888800000000
def w151:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w152:=0xcc00cccccc00cccccc00cccccc00cccc
def w153:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w154:=0xccccccccffccffccccccccccffccffcc
def w155:=0xccccffccccccffccccccffccccccffcc
def w156:=0xccffccff00000000ccffccff00000000
def w157:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w158:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w159:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w160:=0xfc000000fc000000fc000000fc000000
def w161:=0xfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0c
def w162:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w163:=0xfcfc00fcfcfc00fcfcfc00fcfcfc00fc
def w164:=0xff00ffccff00ffccff00ffccff00ffcc
def w165:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w166:=0xffccffcc000000ccffccffcc000000cc
def w167:=0xffccffcc0000ffccffccffcc0000ffcc
def w168:=0xffffffff00cc00ccffffffff00cc00cc
def w169:=0xffccffcc00000000ffccffcc
def w170:=0xcc000000cc000000cc000000cc
def w171:=0xff330000ff000000ff330000ff00
def w172:=0x3000f0f0f0f0f0003000f0f0f0f0f0
def w173:=0xaa0088aaaa888800aa0088aaaa8888
def w174:=0xfca8fc00fca8fc00fca8fc00fca8fc
def w175:=0xff00ccffffcccc00ff00ccffffcccc
def w176:=0x2020202020202020202020202020202
def w177:=0x3000300030003000300030003000300
def w178:=0x3f300f003f300f003f300f003f300f0
def w179:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w180:=0x3333ffff000000003333ffff00000000
def w181:=0xa0a00080a0a00080a0a00080a0a00080
def w182:=0xa2a2a0a0a2a2a0a0a2a2a0a0a2a2a0a0
def w183:=0xcccccc00ffffcc00cccccc00ffffcc00
def w184:=0xcccccccc000000cccccccccc000000cc
def w185:=0xcccccccccccc0000cccccccccccc0000
def w186:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w187:=0xccffccffccccccccccffccffcccccccc
def w188:=0xec00ec00ec00ec00ec00ec00ec00ec00
def w189:=0xeeee0000eeee0000eeee0000eeee0000
def w190:=0xeeeecccceeeecccceeeecccceeeecccc
def w191:=0xf000f0f0f0f0f0f0f000f0f0f0f0f0f0
def w192:=0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w193:=0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0
def w194:=0xfc00feaafc00feaafc00feaafc00feaa
def w195:=0xfcfc5454fcfc5454fcfc5454fcfc5454
def w196:=0xff00ffff00000000ff00ffff00000000
def w197:=0xffccff00ff00ff00ffccff00ff00ff00
def w198:=0xfff0f5f0fff0f5f0fff0f5f0fff0f5f0
def w199:=0xffffcc0000000000ffffcc0000000000
def w200:=0xffffcc00ffffff00ffffcc00ffffff00
def w201:=0xffffff3300000000ffffff3300000000
def w202:=0xffffff33ff00ff00ffffff33ff00ff00
def w203:=0xffffffccff00ff00ffffffccff00ff00
def w204:=0xccffccffcc000000ccffccffcc
def w205:=0xf0f0f000f0000000f0f0f000f0
def w206:=0xff00000000000000ff00000000
def w207:=0x3300ff00ff0000003300ff00ff00
def w208:=0xcc00ff00ff000000cc00ff00ff00
def w209:=0xccccffffcccc0000ccccffffcccc
def w210:=0xf0f00000f0f00000f0f00000f0f0
def w211:=0xffccffccffcc0000ffccffccffcc
def w212:=0x330000ffff000000330000ffff0000
def w213:=0x330033ff00ff0000330033ff00ff00
def w214:=0x3300ff00000000003300ff00000000
def w215:=0xaa0aaa00aa0aaa00aa0aaa00aa0aaa
def w216:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w217:=0xc000c0f0f000c000c000c0f0f000c0
def w218:=0xcc00cc0000000000cc00cc00000000
def w219:=0xcc00cc00ff00cc00cc00cc00ff00cc
def w220:=0xcc00ccff00ff0000cc00ccff00ff00
def w221:=0xcccccc00cccccc00cccccc00cccccc
def w222:=0xff00cc0000000000ff00cc00000000
def w223:=0xff00cc00ff000000ff00cc00ff0000
def w224:=0xff00ff00cc00cc00ff00ff00cc00cc
def w225:=0xf0000000f0000000f0000000f000000
def w226:=0xf000f000f000f000f000f000f000f00
def w227:=0xfff00000fff00000fff00000fff0000
def w228:=0x22222222aaaaaaaa22222222aaaaaaaa
def w229:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w230:=0x30303030303030303030303030303030
def w231:=0x30f030f030f030f030f030f030f030f0
def w232:=0x33000000330000003300000033000000
def w233:=0x3300ff000000ff003300ff000000ff00
def w234:=0x33333300330033003333330033003300
def w235:=0x33333300ff00ff0033333300ff00ff00
def w236:=0x33333333333300003333333333330000
def w237:=0x33333333cccccccc33333333cccccccc
def w238:=0x33ff000033ff000033ff000033ff0000
def w239:=0x33ff30f033ff30f033ff30f033ff30f0
def w240:=0x55005f0055005f0055005f0055005f00
def w241:=0x55550000555500005555000055550000
def w242:=0x55555050555550505555505055555050
def w243:=0x5f5f00005f5f00005f5f00005f5f0000
def w244:=0x5f5f7f7f000000005f5f7f7f00000000
def w245:=0x8888aaaa8888aaaa8888aaaa8888aaaa
def w246:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w247:=0xaa008800aa008800aa008800aa008800
def w248:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w249:=0xaaaa0088aaaa00aaaaaa0088aaaa00aa
def w250:=0xaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8
def w251:=0xaaaaaa88aaaaaa88aaaaaa88aaaaaa88
def w252:=0xaaff0000aaff0000aaff0000aaff0000
def w253:=0xafaf0000afaf0000afaf0000afaf0000
def w254:=0xc0c000c0f0f000f0c0c000c0f0f000f0
def w255:=0xcccc00cccccc00cccccc00cccccc00cc
def w256:=0xcccccc0000000000cccccc0000000000
def w257:=0xcccccc00ffff0000cccccc00ffff0000
def w258:=0xcccceeeecccceeeecccceeeecccceeee
def w259:=0xccffcc0000000000ccffcc0000000000
def w260:=0xccffcccc00000000ccffcccc00000000
def w261:=0xccffcccc00ff0000ccffcccc00ff0000
def w262:=0xcfcf0000cfcf0000cfcf0000cfcf0000
def w263:=0xeeaaeca0eeaaeca0eeaaeca0eeaaeca0
def w264:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w265:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w266:=0xf000ff00f000ff00f000ff00f000ff00
def w267:=0xf0c0f0c0f0f0f0f0f0c0f0c0f0f0f0f0
def w268:=0xf0f00000f0f00000f0f00000f0f00000
def w269:=0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0
def w270:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w271:=0xfafa0000fafa0000fafa0000fafa0000
def w272:=0xfc00cc00fc00cc00fc00cc00fc00cc00
def w273:=0xfd00fd00fd00fd00fd00fd00fd00fd00
def w274:=0xfdfd0000fdfd0000fdfd0000fdfd0000
def w275:=0xff00fc00ff00fc00ff00fc00ff00fc00
def w276:=0xff00ff000f000f00ff00ff000f000f00
def w277:=0xff00ff00ffccffccff00ff00ffccffcc
def w278:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w279:=0xff33ff0000000000ff33ff0000000000
def w280:=0xff33ff00ffffff00ff33ff00ffffff00
def w281:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w282:=0xffaaff00ffaaff00ffaaff00ffaaff00
def w283:=0xffaaff88ffaaff88ffaaff88ffaaff88
def w284:=0xffcc00ccffcc00ccffcc00ccffcc00cc
def w285:=0xffccccccff000000ffccccccff000000
def w286:=0xffccddccffccddccffccddccffccddcc
def w287:=0xffccffccff00ffccffccffccff00ffcc
def w288:=0xffccffccffffffccffccffccffffffcc
def w289:=0xfff000f0fff000f0fff000f0fff000f0
def w290:=0xffff0000cccc0000ffff0000cccc0000
def w291:=0xffff00ff00000000ffff00ff00000000
def w292:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w293:=0xffffcccc0000ccccffffcccc0000cccc
def w294:=0xffffccccffff00ccffffccccffff00cc
def w295:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def w296:=0xffffff00cccccc00ffffff00cccccc00
def w297:=0xffffff33ffff0000ffffff33ffff0000
def w298:=0xffffff33ffffff00ffffff33ffffff00
def w299:=0xffffffcc00000000ffffffcc00000000
def w300:=0xffffffccffff0000ffffffccffff0000
def w301:=0xffffffccffffffccffffffccffffffcc
def w302:=0xffffffffa0a08080ffffffffa0a08080
def w303:=0xaaaa888800000000aaaa8888
def w304:=0xf0f0000000000000f0f00000
def w305:=0xf0f0f00000000000f0f0f000
def w306:=0xc0f0f0f0f0000000c0f0f0f0f0
def w307:=0xcccccccccc000000cccccccccc
def w308:=0xf000f000f0000000f000f000f0
def w309:=0x30f0f0f0f0f0000030f0f0f0f0f0
def w310:=0x3333000000000000333300000000
def w311:=0xcccc000000000000cccc00000000
def w312:=0xcccc0000ffcc0000cccc0000ffcc
def w313:=0xccccff00ffcc0000ccccff00ffcc
def w314:=0xeeee0000eeee0000eeee0000eeee
def w315:=0xf8f80000f8f80000f8f80000f8f8
def w316:=0xfc000000fc000000fc000000fc00
def w317:=0xfcf00000fcf00000fcf00000fcf0
def w318:=0xffaa0000ffaa0000ffaa0000ffaa
def w319:=0xffff0000cccc0000ffff0000cccc
def w320:=0xffff0000ff000000ffff0000ff00
def w321:=0xffffffff00000000ffffffff0000
def w322:=0x330000003300000033000000330000
def w323:=0x3300cc003300cc003300cc003300cc
def w324:=0xaa0088aaaaaaaa00aa0088aaaaaaaa
def w325:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w326:=0xaa22aa00aa22aa00aa22aa00aa22aa
def w327:=0xaa22aaaaaaaaaa00aa22aaaaaaaaaa
def w328:=0xc000f0f0f0f0f000c000f0f0f0f0f0
def w329:=0xcc000000cc000000cc000000cc0000
def w330:=0xcc00cc000000cc00cc00cc000000cc
def w331:=0xcc00ff0000000000cc00ff00000000
def w332:=0xcc00ff00cc00cc00cc00ff00cc00cc
def w333:=0xcc0ccc00cc0ccc00cc0ccc00cc0ccc
def w334:=0xf030f0f0f0f0f000f030f0f0f0f0f0
def w335:=0xff00330000000000ff003300000000
def w336:=0xff003300ff000000ff003300ff0000
def w337:=0xff00cc00cc00cc00ff00cc00cc00cc
def w338:=0xff00f000ff00f000ff00f000ff00f0
def w339:=0xff00ff00ff000000ff00ff00ff0000
def w340:=0xffcccc00ffcccc00ffcccc00ffcccc
def w341:=0xffff0000ffff0000ffff0000ffff00
def w342:=0xffffff0000000000ffffff00000000
def w343:=0x2a202a202a202a202a202a202a202a2
def w344:=0x2aa00aa02aa00aa02aa00aa02aa00aa
def w345:=0x2aaaaaa02aaaaaa02aaaaaa02aaaaaa
def w346:=0x2fa02fa02fa02fa02fa02fa02fa02fa
def w347:=0x300ff000300ff000300ff000300ff00
def w348:=0x3f003f003f003f003f003f003f003f0
def w349:=0xa0a00000a0a00000a0a00000a0a0000
def w350:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w351:=0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w352:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w353:=0x22220000222200002222000022220000
def w354:=0x222222aaaaaaaaaa222222aaaaaaaaaa
def w355:=0x2222aaaaaaaaaaaa2222aaaaaaaaaaaa
def w356:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w357:=0x303030f0f0f0f0f0303030f0f0f0f0f0
def w358:=0x3030f0f0f0f0f0f03030f0f0f0f0f0f0
def w359:=0x3300cc003300cc003300cc003300cc00
def w360:=0x3300ffcc3300ffcc3300ffcc3300ffcc
def w361:=0x33223300ffaaff8833223300ffaaff88
def w362:=0x33330000000000003333000000000000
def w363:=0x33333300333300003333330033330000
def w364:=0x333333ff33003300333333ff33003300
def w365:=0x3333ff000000ff003333ff000000ff00
def w366:=0x3333ff003333ff003333ff003333ff00
def w367:=0x3333ff33000000003333ff3300000000
def w368:=0x33cc33cc33cc33cc33cc33cc33cc33cc
def w369:=0x33ff00cc33ff00cc33ff00cc33ff00cc
def w370:=0x33ff33330000000033ff333300000000
def w371:=0x33ff333300ff000033ff333300ff0000
def w372:=0x3f3f00003f3f00003f3f00003f3f0000
def w373:=0x44444444444444444444444444444444
def w374:=0x44444c4c44444c4c44444c4c44444c4c
def w375:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w376:=0x52525252525252525252525252525252
def w377:=0x53535050535350505353505053535050
def w378:=0x57570000575700005757000057570000
def w379:=0x70707070707070707070707070707070
def w380:=0x77770000777700007777000077770000
def w381:=0x77777070777770707777707077777070
def w382:=0x88aa8888aaaa888888aa8888aaaa8888
def w383:=0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w384:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w385:=0xa800a800a800a800a800a800a800a800
def w386:=0xaa000000aa000000aa000000aa000000
def w387:=0xaaaa02aaaaaa02aaaaaa02aaaaaa02aa
def w388:=0xaaaa8888aaaa0088aaaa8888aaaa0088
def w389:=0xaaaa8888aaaaaaaaaaaa8888aaaaaaaa
def w390:=0xaaaaaaa0a0a0a0a0aaaaaaa0a0a0a0a0
def w391:=0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa
def w392:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w393:=0xb3b3a0a0b3b3a0a0b3b3a0a0b3b3a0a0
def w394:=0xbbbb0000bbbb0000bbbb0000bbbb0000
def w395:=0xc0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f0
def w396:=0xc0f0c0c0f0f0c0c0c0f0c0c0f0f0c0c0
def w397:=0xcc00cc00cccccccccc00cc00cccccccc
def w398:=0xcc00cccc0000cccccc00cccc0000cccc
def w399:=0xcccc000000000000cccc000000000000
def w400:=0xcccc0000cccccccccccc0000cccccccc
def w401:=0xcccccc00cc00cc00cccccc00cc00cc00
def w402:=0xcccccc00cccc0000cccccc00cccc0000
def w403:=0xcccccc00ccffcc00cccccc00ccffcc00
def w404:=0xcccccc00ff00ff00cccccc00ff00ff00
def w405:=0xcccccc00ffccff00cccccc00ffccff00
def w406:=0xcccccccc80808080cccccccc80808080
def w407:=0xccccccccfcfcccccccccccccfcfccccc
def w408:=0xccccccccfcfcfcccccccccccfcfcfccc
def w409:=0xccccccff00000000ccccccff00000000
def w410:=0xccccff00ccccff00ccccff00ccccff00
def w411:=0xccccffcc00000000ccccffcc00000000
def w412:=0xccccffcc0000ff00ccccffcc0000ff00
def w413:=0xccccffff00000000ccccffff00000000
def w414:=0xccccffffccccccccccccffffcccccccc
def w415:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w416:=0xccff0000ccff0000ccff0000ccff0000
def w417:=0xccffcc00cccccc00ccffcc00cccccc00
def w418:=0xccffcc00ccffcc00ccffcc00ccffcc00
def w419:=0xccffccccccccccccccffcccccccccccc
def w420:=0xccffccccffffccccccffccccffffcccc
def w421:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w422:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w423:=0xecec0000ecec0000ecec0000ecec0000
def w424:=0xee00cc00ee00cc00ee00cc00ee00cc00
def w425:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w426:=0xf050f050f050f050f050f050f050f050
def w427:=0xf0c0f0c0f0f0f0c0f0c0f0c0f0f0f0c0
def w428:=0xf0f000c0f0f000f0f0f000c0f0f000f0
def w429:=0xf0f0c0c0f0f000c0f0f0c0c0f0f000c0
def w430:=0xf0f0c0c0f0f0f0f0f0f0c0c0f0f0f0f0
def w431:=0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w432:=0xf2faf2faf2faf2faf2faf2faf2faf2fa
def w433:=0xf3f30000f3f30000f3f30000f3f30000
def w434:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w435:=0xf8f80000f8f80000f8f80000f8f80000
def w436:=0xfafa5050fafa5050fafa5050fafa5050
def w437:=0xfc005400fc005400fc005400fc005400
def w438:=0xfc00f000fc00f000fc00f000fc00f000
def w439:=0xfc50fc50fc50fc50fc50fc50fc50fc50
def w440:=0xfcfc3030fcfc3030fcfc3030fcfc3030
def w441:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w442:=0xfcff0000fcff0000fcff0000fcff0000
def w443:=0xfeaaffaafeaaffaafeaaffaafeaaffaa
def w444:=0xff000000ffff0000ff000000ffff0000
def w445:=0xff000300ff000300ff000300ff000300
def w446:=0xff003300ff003300ff003300ff003300
def w447:=0xff00cc0000000000ff00cc0000000000
def w448:=0xff00ccccff00ccccff00ccccff00cccc
def w449:=0xff00ff00fff0ff00ff00ff00fff0ff00
def w450:=0xff00ff3300000000ff00ff3300000000
def w451:=0xff00ff33ff00ff00ff00ff33ff00ff00
def w452:=0xff00ffaaff00ffaaff00ffaaff00ffaa
def w453:=0xff00ffcc00000000ff00ffcc00000000
def w454:=0xff00ffcc0000ccccff00ffcc0000cccc
def w455:=0xff00ffccff00ff00ff00ffccff00ff00
def w456:=0xff00ffccffccffccff00ffccffccffcc
def w457:=0xff00fff0fff0fff0ff00fff0fff0fff0
def w458:=0xff00ffffff00ff00ff00ffffff00ff00
def w459:=0xff33333300000000ff33333300000000
def w460:=0xff333333ff000000ff333333ff000000
def w461:=0xff33cc00ff33cc00ff33cc00ff33cc00
def w462:=0xff33ff0033330000ff33ff0033330000
def w463:=0xff33ff00ff00ff00ff33ff00ff00ff00
def w464:=0xff33ff33cc00cc00ff33ff33cc00cc00
def w465:=0xff33ff33ff330000ff33ff33ff330000
def w466:=0xff33ff33ff33ff00ff33ff33ff33ff00
def w467:=0xff33ff33ffccffccff33ff33ffccffcc
def w468:=0xff550000ff550000ff550000ff550000
def w469:=0xffcc3300ffcc3300ffcc3300ffcc3300
def w470:=0xffcccccc00000000ffcccccc00000000
def w471:=0xffccff00cccc0000ffccff00cccc0000
def w472:=0xffccff00ffccffccffccff00ffccffcc
def w473:=0xffccffcc33003300ffccffcc33003300
def w474:=0xffccffccffcc0000ffccffccffcc0000
def w475:=0xffccffccffccff00ffccffccffccff00
def w476:=0xfff00000fff00000fff00000fff00000
def w477:=0xffff000000ff0000ffff000000ff0000
def w478:=0xffff000033330000ffff000033330000
def w479:=0xffff0000ffffccccffff0000ffffcccc
def w480:=0xffff0000ffffff00ffff0000ffffff00
def w481:=0xffff003300000000ffff003300000000
def w482:=0xffff00cc00000000ffff00cc00000000
def w483:=0xffff00cc00cc00ccffff00cc00cc00cc
def w484:=0xffff00f0ffff00f0ffff00f0ffff00f0
def w485:=0xffff00ffffff0000ffff00ffffff0000
def w486:=0xffff330000000000ffff330000000000
def w487:=0xffff330033003300ffff330033003300
def w488:=0xffff3300ffff3300ffff3300ffff3300
def w489:=0xffff3333cccc0000ffff3333cccc0000
def w490:=0xffff3333ff003300ffff3333ff003300
def w491:=0xffffcc00cc00cc00ffffcc00cc00cc00
def w492:=0xffffcccc00ff00ccffffcccc00ff00cc
def w493:=0xffffcccc33330000ffffcccc33330000
def w494:=0xffffccccff00cc00ffffccccff00cc00
def w495:=0xfffffc00fffffc00fffffc00fffffc00
def w496:=0xffffff0033333300ffffff0033333300
def w497:=0xffffff00ff33ff00ffffff00ff33ff00
def w498:=0xffffff00ffccff00ffffff00ffccff00
def w499:=0xfffffff0f0f0f0f0fffffff0f0f0f0f0
def w500:=0xffffffff0000ccccffffffff0000cccc
def s1_T : Nat := 0x66666666666666666666666666666666
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,4,s1_C.map (mkCut true s1_Z),(RN (RN (RL (1,0)) (RL (2,3))) (RN (RL (2,0)) (RL (1,3)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w1,w4],[1,2,3,4])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := by decide +kernel
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
theorem s1_L : LowN true s1_R s1_T 3 := lowSearchT s1_B s1_I2 0 (rfl)
def s2_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,7,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (5,0))) (RN (RL (2,0)) (RL (1,7)))) (RN (RN (RL (5,6)) (RL (2,4))) (RL (1,4)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D1 : BTree StP := BL []
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := levelEmpty
noncomputable def s2_G2x0:=[([w1,w4,w2],[1,2,3,4,5,6,7])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := by decide +kernel
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
theorem s2_L : LowN true s2_R s2_T 3 := lowSearchT s2_B s2_I2 63 (rfl)
def s3_T : Nat := 0x2ac82ac82ac82ac82ac82ac82ac82ac8
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,3,[1,3]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=5) s3_B s1_B s1_L rfl,mkSlice (w:=2) s3_B s2_B s2_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s3_t : Tabs := (2,12,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RL (9,8)) (RL (3,1))) (RL (6,10))) (RN (RN (RL (9,12)) (RL (13,15))) (RL (6,14)))) (RN (RN (RN (RL (3,2)) (RL (11,10))) (RL (9,1))) (RN (RN (RL (6,2)) (RL (6,0))) (RL (11,15))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0:=[([w356,w151,w4,w3],[1,2,4,5,6,7,13]),([w17,w1,w151,w3],[1,2,4,7,8])]
noncomputable def s3_D3:=(BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := by decide +kernel
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
noncomputable def s3_G4x0:=[([w1,w151,w4,w3],[1,2,4,6,7,8,9,13,14,0]),([w1,w37,w4,w2,w3],[1,2,4,6,8,9,10,11,12,13,14]),([w17,w1,w4,w2,w3],[1,2,4,6,8,9,11,14,0])]
noncomputable def s3_D4:=(BL s3_G4x0)
set_option maxHeartbeats 0 in theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := by decide +kernel
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LL s3_B s3_W s3_I3 s3_C4x0)
noncomputable def s3_G5x0:=[([w1,w4,w2,w3],[1,2,3,4,6,8,9,11,13,14,0])]
noncomputable def s3_D5:=(BL s3_G5x0)
set_option maxHeartbeats 0 in theorem s3_C5x0 : K true s3_T s3_t 4 s3_D4 s3_G5x0 = true := by decide +kernel
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := (LL s3_B s3_W s3_I4 s3_C5x0)
theorem s3_L : LowN true s3_R s3_T 6 := lowSearchT s3_B s3_I5 5 (rfl)
def s4_T : Nat := 0x2ae02ae02ae02ae02ae02ae02ae02ae
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,1,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s2_B s2_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s4_t : Tabs := (1,10,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (1,0)) (RL (3,11))) (RL (2,6))) (RN (RL (7,6)) (RL (2,10)))) (RN (RN (RN (RL (2,0)) (RL (5,13))) (RL (9,13))) (RN (RL (9,11)) (RL (9,8))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D3 : BTree StP := BL []
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := levelEmpty
noncomputable def s4_G4x0:=[([w1,w4,w2,w3],[1,2,3,4,5,6,7,8,9,10,11])]
noncomputable def s4_D4:=(BL s4_G4x0)
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := by decide +kernel
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
theorem s4_L : LowN true s4_R s4_T 5 := lowSearchT s4_B s4_I4 5 (rfl)
def s5_T : Nat := 0xacacacacacacacacacacacacacacacac
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,5,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (3,0))) (RN (RL (2,1)) (RL (2,6)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0:=[([w1,w4,w2],[1,2,3,4,5])]
noncomputable def s5_D2:=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := by decide +kernel
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 63 (rfl)
def s6_T : Nat := 0x2ca02ca02ca02ca02ca02ca02ca02ca
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,3,[1,0,2])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s5_B s5_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s6_t : Tabs := (1,14,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (1,0)) (RL (3,11))) (RN (RL (6,2)) (RL (6,14)))) (RN (RN (RL (3,2)) (RL (1,5))) (RL (9,11)))) (RN (RN (RN (RL (6,4)) (RL (9,0))) (RN (RL (1,4)) (RL (9,8)))) (RN (RN (RL (7,5)) (RL (6,10))) (RL (9,4))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0:=[([w4,w2,w95,w3],[1,2,3,5,6,7,8,9,10]),([w179,w4,w2,w3],[1,2,5,6,7,9,10,12]),([w17,w1,w4,w2],[1,2,3,5,11])]
noncomputable def s6_D3:=(BL s6_G3x0)
set_option maxHeartbeats 0 in theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := by decide +kernel
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
noncomputable def s6_G4x0:=[([w1,w4,w2,w3],[1,2,3,4,5,7,9,11,13,14,15,0])]
noncomputable def s6_D4:=(BL s6_G4x0)
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := by decide +kernel
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
theorem s6_L : LowN true s6_R s6_T 5 := lowSearchT s6_B s6_I4 5 (rfl)
def s7_T : Nat := 0x2aefcac02aefcac02aefcac02aefcac
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,2,3,4]),(0x22002200220022002200220022002200,3,[2,4]),(0xa000a000a000a000a000a000a000a00,3,[1,4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0x55555555555555555555555555555555,5,[1,3,2,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,3,[0,3,4]),(0x5555000055550000555500005555,3,[3,1,2]),(0xf0f00000f0f00000f0f00000f0f0000,3,[0,1,3]),(0xff000000ff000000ff000000ff,3,[0,1,2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s3_B s3_L rfl,mkSlice (w:=9) s7_B s1_B s1_L rfl,mkSlice (w:=9) s7_B s1_B s1_L rfl,mkSlice (w:=16) s7_B s4_B s4_L rfl,mkSlice (w:=0) s7_B s6_B s6_L rfl,mkSlice (w:=6) s7_B s2_B s2_L rfl,mkSlice (w:=0) s7_B s5_B s5_L rfl,mkSlice (w:=16) s7_B s2_B s2_L rfl,mkSlice (w:=0) s7_B s5_B s5_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,1,3)]))) (RL (7,[]))) (RN (RL (4,[])) (RL (0,[(2,1,3),(0,1,2)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(1,1,3),(0,2,4)]))) (RL (0,[(0,1,2)]))) (RN (RL (5,[])) (RL (0,[(2,1,3)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,1,3),(0,0,4)]))) (RL (8,[]))) (RN (RL (4,[(1,0,2)])) (RL (0,[(0,1,3)])))) (RN (RN (RL (3,[])) (RL (0,[(0,1,2),(2,0,4)]))) (RN (RL (6,[])) (RL (4,[(2,1,3)]))))))
def s7_t : Tabs := (19,44,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RN (RN (RL (2,0)) (RL (25,1))) (RL (13,29))) (RN (RN (RL (12,8)) (RL (23,27))) (RL (5,0)))) (RN (RN (RN (RL (12,4)) (RL (2,26))) (RL (10,0))) (RN (RL (12,28)) (RL (10,8))))) (RN (RN (RN (RN (RL (2,6)) (RL (2,4))) (RL (10,26))) (RN (RN (RL (18,22)) (RL (18,6))) (RL (25,24)))) (RN (RN (RN (RL (3,1)) (RL (18,0))) (RL (5,1))) (RN (RL (18,16)) (RL (17,0)))))) (RN (RN (RN (RN (RN (RL (7,6)) (RL (2,16))) (RL (3,6))) (RN (RN (RL (14,6)) (RL (12,0))) (RL (5,4)))) (RN (RN (RN (RL (23,22)) (RL (12,20))) (RL (25,29))) (RN (RL (21,29)) (RL (5,20))))) (RN (RN (RN (RN (RL (19,26)) (RL (25,9))) (RL (17,1))) (RN (RN (RL (18,26)) (RL (21,1))) (RL (13,4)))) (RN (RN (RN (RL (25,27)) (RL (5,9))) (RL (19,27))) (RN (RL (17,16)) (RL (11,1))))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D1 : BTree StP := BL []
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := levelEmpty
noncomputable def s7_G2x0:=[([w75,w178,w1],[1,2,3,4,8])]
noncomputable def s7_D2:=(BL s7_G2x0)
set_option maxHeartbeats 0 in theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := by decide +kernel
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
noncomputable def s7_G3x0:=[([w34,w115,w13,w0],[1,5,6,11,14,17,51]),([w48,w115,w13,w0],[13,17,20,46]),([w75,w1,w161,w0],[2,3,8,12,16,23]),([w178,w1,w6,w12],[1,2,3,12,27,46,0]),([w65,w75,w84,w1],[2,14,15,16,0])]
noncomputable def s7_D3:=(BL s7_G3x0)
set_option maxHeartbeats 0 in theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := by decide +kernel
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
noncomputable def s7_G4x0:=[([w343,w161,w6,w3,w0],[2,4,13,20,46,56]),([w65,w75,w1,w6,w0],[1,2,3,8,11,12,14,16,20,46,0]),([w143,w2,w6,w116,w0],[1,2,3,11,15,16,20,23])]
noncomputable def s7_G4x1:=[([w1,w115,w13,w0],[1,5,11,12,13,16,17,20,46,51,0]),([w377,w1,w6,w3,w0],[1,3,5,7,13,14,17,21,51,53]),([w147,w1,w2,w13,w0],[1,2,3,5,8,11,16,51]),([w1,w161,w6,w12,w0],[2,3,12,14,16,23,46,53,0]),([w65,w84,w1,w6,w12],[1,2,8,12,14,20,23,27,46,0]),([w75,w84,w1,w2,w3],[1,2,3,5,8,13,15,20,22,27,0])]
noncomputable def s7_G4x2:=[([w1,w2,w194,w6,w0],[1,5,6,13,15,16,17,19,23,46]),([w1,w86,w6,w12,w3],[1,2,3,12,22,27,47]),([w27,w1,w86,w6,w3],[2,3,4,5,7,12,13,17,29,46,53])]
noncomputable def s7_G4x3:=[([w346,w1,w13,w6,w0],[1,3,11,12,13,15,20,46]),([w34,w115,w6,w3,w0],[2,5,9,16,46,51,53,0]),([w1,w13,w439,w6,w0],[1,3,5,13,16,20,46]),([w63,w1,w101,w6,w0],[5,9,13,16,20,46,51])]
noncomputable def s7_G4x4:=[([w48,w95,w13,w6,w0],[1,2,5,6,12,15,16,19,46]),([w48,w63,w13,w6,w0],[2,5,13,20,46,0]),([w174,w1,w2,w6,w0],[1,2,5,9,12,13,16,20]),([w65,w143,w1,w6,w0],[1,2,3,11,15,16,20,23]),([w48,w432,w13,w6,w0],[1,12,19,20,46,47]),([w48,w426,w13,w6,w0],[5,13,20,46,47])]
noncomputable def s7_G4x5:=[([w63,w34,w13,w6,w0],[1,5,6,13,14,15,16,46,51,0]),([w63,w34,w55,w6,w3],[1,5,6,8,9,13,14,16,21,46,51]),([w1,w115,w13,w6,w0],[3,5,11,13,16,20,46,51]),([w178,w1,w6,w3,w0],[1,2,3,9,13,27,46,51,53,0]),([w75,w1,w2,w13,w0],[1,2,3,5,8,11,16,51]),([w2,w160,w6,w116,w0],[1,2,3,4,8,11,12,13,14,15,16,20,23]),([w2,w101,w6,w443,w0],[2,4,5,9,13,14,16,20,46])]
noncomputable def s7_G4x6:=[([w1,w6,w68,w198,w0],[1,2,5,8,16,47]),([w1,w6,w12,w289,w0],[1,2,8,16,27,46]),([w250,w2,w6,w12,w3],[1,2,3,5,8,9,13,27,53])]
noncomputable def s7_G4x7:=[([w1,w2,w437,w6,w0],[2,5,8,13,16,20,23,24]),([w48,w2,w13,w6,w0],[2,5,13,20,46,47]),([w53,w2,w13,w6,w0],[2,4,5,13,16,20,23,47]),([w1,w2,w13,w163,w0],[1,2,3,11,12,14,16,32,46]),([w345,w2,w13,w6,w0],[2,4,5,12,13,16,20,21,23]),([w387,w2,w13,w6,w0],[2,5,8,13,16,20,23,24]),([w344,w2,w101,w6,w0],[1,2,3,4,5,9,12,13,16,20,21])]
noncomputable def s7_G4x8:=[([w63,w6,w274,w3,w0],[1,2,4,5,6,9,13,15,21])]
noncomputable def s7_G4x9:=[([w348,w1,w13,w6,w0],[2,12,13,16,36,46]),([w48,w96,w6,w3,w0],[2,5,13,20,46,56]),([w48,w13,w96,w6,w0],[2,13,16,20,46])]
noncomputable def s7_G4x10:=[([w174,w1,w4,w2,w0],[2,3,5,8,12,16,21,22]),([w48,w13,w6,w120,w0],[1,12,13,16,20,46]),([w65,w48,w13,w6,w0],[2,3,11,13,20,46,56]),([w65,w1,w160,w6,w0],[1,2,3,4,8,11,12,13,14,15,16,20,23]),([w65,w1,w101,w6,w0],[2,3,5,11,12,13,16,20,23,46]),([w13,w96,w6,w116,w0],[2,5,13,16,20,46])]
noncomputable def s7_G4x11:=[([w376,w6,w3,w0],[1,2,4,5,6,13,15,17,46,51]),([w1,w4,w2,w194,w0],[6,7,11,12,15,23,54]),([w113,w1,w6,w12,w3],[2,5,8,9,13,15,27,53]),([w75,w29,w1,w2,w3],[1,2,3,5,8,13,19,20,22,27])]
noncomputable def s7_D4:=(BN (BN (BN (BL s7_G4x0) (BN (BL s7_G4x1) (BL s7_G4x2))) (BN (BL s7_G4x3) (BL s7_G4x4))) (BN (BN (BL s7_G4x5) (BN (BN (BL s7_G4x6) (BL s7_G4x7)) (BL s7_G4x8))) (BN (BN (BL s7_G4x9) (BL s7_G4x10)) (BL s7_G4x11))))
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x1 : K true s7_T s7_t 3 s7_D3 s7_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x2 : K true s7_T s7_t 3 s7_D3 s7_G4x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x3 : K true s7_T s7_t 3 s7_D3 s7_G4x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x4 : K true s7_T s7_t 3 s7_D3 s7_G4x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x5 : K true s7_T s7_t 3 s7_D3 s7_G4x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x6 : K true s7_T s7_t 3 s7_D3 s7_G4x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x7 : K true s7_T s7_t 3 s7_D3 s7_G4x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x8 : K true s7_T s7_t 3 s7_D3 s7_G4x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x9 : K true s7_T s7_t 3 s7_D3 s7_G4x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x10 : K true s7_T s7_t 3 s7_D3 s7_G4x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x11 : K true s7_T s7_t 3 s7_D3 s7_G4x11 = true := by decide +kernel
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LN (LN (LN (LL s7_B s7_W s7_I3 s7_C4x0) (LN (LL s7_B s7_W s7_I3 s7_C4x1) (LL s7_B s7_W s7_I3 s7_C4x2))) (LN (LL s7_B s7_W s7_I3 s7_C4x3) (LL s7_B s7_W s7_I3 s7_C4x4))) (LN (LN (LL s7_B s7_W s7_I3 s7_C4x5) (LN (LN (LL s7_B s7_W s7_I3 s7_C4x6) (LL s7_B s7_W s7_I3 s7_C4x7)) (LL s7_B s7_W s7_I3 s7_C4x8))) (LN (LN (LL s7_B s7_W s7_I3 s7_C4x9) (LL s7_B s7_W s7_I3 s7_C4x10)) (LL s7_B s7_W s7_I3 s7_C4x11))))
noncomputable def s7_G5x0:=[([w1,w2,w13,w6,w0,w495],[1,2,3,5,8,11,12,13,14,15,16,20,23,38]),([w69,w83,w1,w2,w6,w0],[2,5,12,15,16,20,21,22,47,51]),([w215,w1,w4,w2,w87,w0],[1,3,7,8,13,22,23,47,54])]
noncomputable def s7_G5x1:=[([w1,w192,w6,w3,w0],[5,7,14,47,50,51,53]),([w113,w1,w6,w3,w0],[2,5,9,14,17,19,23,27,51,53,0]),([w48,w1,w4,w2,w13,w0],[1,3,11,19,20,46,47,54]),([w48,w4,w2,w13,w0],[1,6,10,11,13,19,20,23,46,47,54,56,0]),([w1,w2,w55,w6,w3,w0],[1,2,5,6,7,9,14,20,21,51,53]),([w1,w4,w2,w101,w0],[9,11,13,16,46,51,52,54])]
noncomputable def s7_G5x2:=[([w84,w63,w1,w6,w3,w0],[1,4,5,9,13,16,17,20,21,46,51,53,0]),([w147,w1,w4,w2,w3,w0],[3,8,10,13,14,19,20,22,46,50]),([w1,w161,w6,w3,w0],[2,3,12,13,20,23,27,46,53,55,0]),([w1,w2,w13,w55,w6,w0],[2,4,5,6,12,15,16,20,21,23,47,51]),([w1,w2,w6,w442,w3,w0],[1,2,4,5,9,12,16,21,36,51,53]),([w144,w1,w4,w2,w12,w3],[1,2,3,13,19,20,22,27,29,47,48])]
noncomputable def s7_G5x3:=[([w1,w2,w6,w274,w3,w0],[5,7,9,12,14,20,21,50,51,53,0]),([w143,w1,w2,w13,w6,w0],[1,2,3,5,11,12,13,15,16,20,21,23,37,0]),([w84,w1,w2,w6,w12,w3],[1,2,3,5,9,13,19,20,21,27,46,53,0]),([w27,w84,w1,w2,w6,w3],[1,2,3,5,8,9,12,13,14,17,19,20,27,29,36,46,0]),([w75,w1,w2,w6,w3,w0],[1,2,3,5,8,11,20,22,27,36,46,53,0])]
noncomputable def s7_G5x4:=[([w34,w4,w2,w12,w165],[1,3,6,8,12,22,46,47,52]),([w69,w1,w4,w2,w13,w0],[2,3,5,15,16,20,24,51,54,57]),([w99,w1,w2,w13,w6,w0],[5,13,16,17,20,46,47,51]),([w250,w2,w6,w3,w0],[1,2,5,8,9,19,47,50,51,53,0]),([w4,w2,w270,w12,w0],[1,8,11,12,14,46,53,54]),([w70,w4,w2,w12,w3],[1,2,3,5,8,10,12,13,16,19,22,47,52])]
noncomputable def s7_G5x5:=[([w69,w1,w95,w6,w3,w0],[1,2,3,5,8,12,14,15,20,51,53]),([w63,w1,w13,w6,w0],[1,3,5,11,12,13,15,16,20,46,51,0]),([w1,w4,w2,w68,w286,w0],[2,3,8,10,16,22,23,46,54]),([w4,w2,w13,w116,w0],[4,5,6,11,13,15,20,46,47,54]),([w1,w2,w13,w162,w0],[10,12,15,16,47,51,54,55]),([w1,w2,w163,w6,w3,w0],[2,3,5,9,11,14,20,27,29,33,51,53,0]),([w1,w4,w2,w86,w12,w3],[2,13,19,22,27,29,47,52,53,54,0])]
noncomputable def s7_G5x6:=[([w83,w1,w4,w2,w55,w0],[2,3,6,9,11,12,16,20,46,51,54]),([w1,w55,w6,w3,w120,w0],[1,2,3,5,6,9,11,14,16,20,51,53])]
noncomputable def s7_G5x7:=[([w34,w1,w2,w55,w6,w3],[1,2,3,5,7,9,11,13,20,21,24,30,51,53,0]),([w1,w2,w195,w6,w3,w0],[5,6,7,13,20,23,27,32,46,53,0]),([w67,w1,w2,w55,w6,w3],[1,2,5,6,9,12,13,17,20,21,27,33,51,53]),([w70,w2,w6,w3,w0],[1,5,9,16,47,50,51,53])]
noncomputable def s7_G5x8:=[([w1,w95,w13,w6,w0],[1,2,3,5,6,11,12,15,16,19,20,46,51,0]),([w66,w1,w2,w68,w0],[1,2,3,5,8,9,22,23,27,46,53]),([w65,w1,w55,w6,w3,w0],[1,2,3,6,9,11,12,20,23,27,33,46,51,53,0]),([w66,w1,w2,w87,w0],[1,2,3,8,27,47,51,53]),([w66,w53,w2,w3,w0],[1,3,5,8,9,14,22,46,53]),([w27,w1,w4,w2,w86,w3],[2,5,8,13,17,19,22,27,29,46,54,60,0])]
noncomputable def s7_G5x9:=[([w34,w1,w2,w13,w6,w0],[1,2,3,5,6,13,14,15,23,47,51,0]),([w67,w1,w2,w13,w6,w0],[1,2,3,5,6,7,12,13,15,16,23,47,51,0]),([w143,w1,w2,w6,w3,w0],[1,2,3,5,9,11,12,13,15,20,21,27,37,51,0])]
noncomputable def s7_G5x10:=[([w27,w29,w1,w2,w6,w3],[1,2,3,5,19,20,27,29,46,51,53,0]),([w4,w2,w13,w6,w116,w0],[2,5,13,16,19,20,46,47]),([w378,w1,w2,w6,w3,w0],[2,3,5,7,9,11,12,14,15,16,17,21,46,50]),([w2,w13,w6,w116,w0],[1,2,3,5,11,13,14,15,16,20,46,47,0])]
noncomputable def s7_G5x11:=[([w63,w1,w55,w6,w3,w0],[1,3,5,7,9,11,14,16,20,21,46,50,51,53,0]),([w65,w1,w6,w12,w0],[1,2,3,8,11,12,14,20,23,27,46,53,0]),([w48,w2,w13,w6,w3,w0],[1,2,3,5,13,20,23,47,0]),([w1,w2,w160,w6,w3,w0],[1,2,3,5,8,9,11,12,13,15,20,21,27,36,46,47,50,0]),([w1,w2,w13,w6,w12,w0],[1,2,3,5,11,15,23,27,47,51,53,0]),([w1,w2,w101,w6,w3,w0],[1,3,9,13,16,20,27,29,46,50,51,0])]
noncomputable def s7_G5x12:=[([w1,w6,w3,w119,w0],[1,2,3,5,8,14,16,47,51])]
noncomputable def s7_G5x13:=[([w99,w95,w6,w3,w0],[1,2,3,5,6,11,12,15,46,50,51,0]),([w1,w95,w55,w6,w3,w0],[1,2,3,5,6,7,11,12,14,20,21,51,53]),([w176,w63,w6,w3,w0],[1,2,4,5,6,9,15,16,20,46,51,0]),([w1,w2,w6,w12,w3,w15],[1,3,8,15,20,26,27,46,51,53,0]),([w48,w4,w2,w13,w6,w0],[2,3,5,10,13,16,19,20,35,46,47,56]),([w1,w2,w13,w6,w0],[1,2,5,12,13,15,16,20,23,47,51,0]),([w27,w1,w2,w13,w6,w0],[1,2,3,5,11,12,14,15,16,20,23,37,47,51,0]),([w385,w1,w2,w13,w6,w0],[1,2,3,5,13,16,17,20,23,47,51,0]),([w48,w1,w2,w13,w6,w0],[1,2,3,5,13,20,46,47,0]),([w48,w2,w13,w6,w0],[1,2,3,5,7,11,12,13,15,16,20,47,56,0]),([w316,w1,w2,w13,w6,w0],[1,2,3,5,8,11,12,13,14,15,16,20,23,37,47,51,0]),([w83,w1,w2,w55,w6,w0],[1,2,5,6,8,9,12,16,20,47,51]),([w1,w2,w101,w6,w0],[1,2,3,5,7,9,11,13,15,16,20,29,47,51,0])]
noncomputable def s7_G5x14:=[([w69,w83,w1,w4,w2,w0],[2,3,5,16,20,22,24,46,51])]
noncomputable def s7_G5x15:=[([w1,w2,w6,w12,w3,w295],[1,2,5,8,13,15,20,22,27,36,46,53,0]),([w66,w70,w2,w3,w0],[1,3,5,8,14,47,51,53]),([w113,w1,w4,w2,w12,w3],[1,2,3,5,8,9,13,15,20,27,53,0])]
noncomputable def s7_G5x16:=[([w1,w4,w2,w6,w68,w0],[10,13,19,20,46,47,50,54,0]),([w1,w2,w6,w68,w0],[1,2,3,5,8,13,20,46,47,50,53,0]),([w48,w4,w2,w6,w3,w0],[2,3,5,10,11,19,20,46,47,54]),([w53,w4,w2,w6,w3,w0],[2,5,10,13,16,19,46,53,54]),([w1,w4,w2,w163,w3,w0],[2,3,5,9,11,12,14,20,27,29,33,51,53]),([w1,w2,w6,w87,w0],[1,2,8,22,27,47,51,53]),([w48,w2,w6,w3,w0],[1,2,3,5,6,11,12,13,15,20,46,47,50,0]),([w1,w13,w96,w6,w3,w0],[13,16,20,27,46,51,0]),([w1,w2,w6,w275,w0],[1,5,8,13,16,20,22,27,47,51,53]),([w53,w2,w6,w3,w0],[2,5,7,13,16,20,46,47,50,53,0]),([w1,w193,w6,w3,w0],[1,2,4,5,9,47,51,53])]
noncomputable def s7_G5x17:=[([w1,w153,w2,w6,w3,w0],[1,2,3,16,20,27,46,47,50,51])]
noncomputable def s7_G5x18:=[([w1,w159,w6,w3,w0],[1,3,5,8,14,47,50,51]),([w1,w2,w6,w60,w3,w0],[1,2,8,20,27,46,51,53]),([w1,w2,w6,w273,w0],[1,5,9,12,13,15,16,20,47,50,51]),([w65,w84,w1,w6,w3,w0],[1,2,3,5,9,11,12,13,20,23,27,46,53,0]),([w1,w13,w96,w6,w0],[1,2,3,5,11,13,14,15,16,20,46,51,0]),([w1,w2,w6,w275,w3,w0],[1,2,8,13,20,22,27,46,51,53]),([w1,w2,w6,w445,w3,w0],[1,2,3,5,8,11,22,27,46,53]),([w1,w6,w12,w3,w119,w0],[1,2,3,8,14,20,27,47])]
noncomputable def s7_G5x19:=[([w69,w34,w1,w2,w6,w3],[1,2,3,5,8,11,14,15,17,22,51,53]),([w99,w1,w4,w2,w13,w0],[3,5,12,16,17,19,46,51]),([w1,w86,w6,w3,w0],[1,2,3,5,12,14,16,17,19,22,27,47,51,0]),([w29,w1,w2,w6,w12,w3],[1,2,3,19,20,27,46,51,53,0]),([w65,w1,w13,w6,w0],[1,2,3,11,12,13,15,16,20,46,55,0]),([w1,w2,w160,w13,w6,w0],[1,2,3,5,11,12,13,15,16,20,21,23,38,47,51,0]),([w347,w1,w2,w6,w3,w0],[1,2,3,5,9,11,12,14,15,20,27,29,36,46,47])]
noncomputable def s7_G5x20:=[([w75,w1,w4,w2,w3,w0],[2,3,5,8,10,20,22,27,36,46,53,0]),([w1,w13,w6,w120,w0],[1,2,3,5,11,12,13,14,15,16,20,46,51,0])]
noncomputable def s7_G5x21:=[([w1,w115,w6,w3,w0],[3,5,9,13,14,16,17,20,46,51,53,0]),([w147,w1,w2,w6,w3,w0],[2,8,12,13,14,16,20,22,45,50,0]),([w1,w4,w2,w68,w198,w0],[1,2,8,16,22,27,47,54,0]),([w1,w4,w2,w195,w3,w0],[5,7,11,20,23,24,46,50,51,53,54]),([w67,w1,w4,w2,w13,w0],[5,11,12,15,46,47,51,54,0]),([w1,w4,w2,w12,w289,w0],[1,2,5,8,22,27,46,54,0])]
noncomputable def s7_G5x22:=[([w63,w34,w6,w3,w0],[1,5,6,8,9,13,16,46,50,51,53,0]),([w69,w1,w6,w3,w120,w0],[1,2,3,5,8,14,15,16,20,51,53]),([w69,w1,w2,w13,w6,w0],[1,2,4,5,8,12,16,20,47,51,57]),([w1,w4,w157,w2,w12,w3],[2,3,8,9,13,26,27,46,53,54])]
noncomputable def s7_D5:=(BN (BN (BN (BN (BL s7_G5x0) (BL s7_G5x1)) (BN (BL s7_G5x2) (BL s7_G5x3))) (BN (BN (BL s7_G5x4) (BL s7_G5x5)) (BN (BN (BL s7_G5x6) (BN (BL s7_G5x7) (BL s7_G5x8))) (BL s7_G5x9)))) (BN (BN (BN (BL s7_G5x10) (BL s7_G5x11)) (BN (BN (BL s7_G5x12) (BN (BL s7_G5x13) (BL s7_G5x14))) (BL s7_G5x15))) (BN (BN (BN (BN (BL s7_G5x16) (BL s7_G5x17)) (BL s7_G5x18)) (BN (BL s7_G5x19) (BL s7_G5x20))) (BN (BL s7_G5x21) (BL s7_G5x22)))))
set_option maxHeartbeats 0 in theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x1 : K true s7_T s7_t 4 s7_D4 s7_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x2 : K true s7_T s7_t 4 s7_D4 s7_G5x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x3 : K true s7_T s7_t 4 s7_D4 s7_G5x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x4 : K true s7_T s7_t 4 s7_D4 s7_G5x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x5 : K true s7_T s7_t 4 s7_D4 s7_G5x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x6 : K true s7_T s7_t 4 s7_D4 s7_G5x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x7 : K true s7_T s7_t 4 s7_D4 s7_G5x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x8 : K true s7_T s7_t 4 s7_D4 s7_G5x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x9 : K true s7_T s7_t 4 s7_D4 s7_G5x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x10 : K true s7_T s7_t 4 s7_D4 s7_G5x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x11 : K true s7_T s7_t 4 s7_D4 s7_G5x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x12 : K true s7_T s7_t 4 s7_D4 s7_G5x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x13 : K true s7_T s7_t 4 s7_D4 s7_G5x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x14 : K true s7_T s7_t 4 s7_D4 s7_G5x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x15 : K true s7_T s7_t 4 s7_D4 s7_G5x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x16 : K true s7_T s7_t 4 s7_D4 s7_G5x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x17 : K true s7_T s7_t 4 s7_D4 s7_G5x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x18 : K true s7_T s7_t 4 s7_D4 s7_G5x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x19 : K true s7_T s7_t 4 s7_D4 s7_G5x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x20 : K true s7_T s7_t 4 s7_D4 s7_G5x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x21 : K true s7_T s7_t 4 s7_D4 s7_G5x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x22 : K true s7_T s7_t 4 s7_D4 s7_G5x22 = true := by decide +kernel
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LN (LN (LN (LN (LL s7_B s7_W s7_I4 s7_C5x0) (LL s7_B s7_W s7_I4 s7_C5x1)) (LN (LL s7_B s7_W s7_I4 s7_C5x2) (LL s7_B s7_W s7_I4 s7_C5x3))) (LN (LN (LL s7_B s7_W s7_I4 s7_C5x4) (LL s7_B s7_W s7_I4 s7_C5x5)) (LN (LN (LL s7_B s7_W s7_I4 s7_C5x6) (LN (LL s7_B s7_W s7_I4 s7_C5x7) (LL s7_B s7_W s7_I4 s7_C5x8))) (LL s7_B s7_W s7_I4 s7_C5x9)))) (LN (LN (LN (LL s7_B s7_W s7_I4 s7_C5x10) (LL s7_B s7_W s7_I4 s7_C5x11)) (LN (LN (LL s7_B s7_W s7_I4 s7_C5x12) (LN (LL s7_B s7_W s7_I4 s7_C5x13) (LL s7_B s7_W s7_I4 s7_C5x14))) (LL s7_B s7_W s7_I4 s7_C5x15))) (LN (LN (LN (LN (LL s7_B s7_W s7_I4 s7_C5x16) (LL s7_B s7_W s7_I4 s7_C5x17)) (LL s7_B s7_W s7_I4 s7_C5x18)) (LN (LL s7_B s7_W s7_I4 s7_C5x19) (LL s7_B s7_W s7_I4 s7_C5x20))) (LN (LL s7_B s7_W s7_I4 s7_C5x21) (LL s7_B s7_W s7_I4 s7_C5x22)))))
noncomputable def s7_G6x0:=[([w318,w1,w4,w2,w3],[1,3,4,5,6,7,12,13,46,47,48]),([w1,w4,w2,w3,w468,w0],[2,11,12,15,27,46,47,49,52]),([w27,w34,w1,w4,w2,w3],[3,5,6,8,12,13,14,22,29,46,47,54])]
noncomputable def s7_G6x1:=[([w34,w1,w2,w6,w3,w0],[1,2,3,5,6,8,11,12,13,14,46,47,50,51,0]),([w67,w1,w2,w6,w3,w0],[2,5,6,7,13,14,46,47,50,51,53,0]),([w1,w2,w6,w3,w0,w15],[1,3,5,8,14,15,19,26,27,34,46,47,50,51,53,0]),([w1,w153,w4,w2,w3,w0],[2,9,11,15,20,27,29,46,47,49,51,54,0])]
noncomputable def s7_G6x2:=[([w1,w4,w2,w68,w0],[2,3,5,7,8,9,13,19,20,23,24,27,46,47,48,49,54,0]),([w350,w4,w2,w3,w0],[1,5,8,11,19,23,24,47,49,52,53,56]),([w1,w4,w134,w2,w12,w0],[2,5,8,10,11,12,16,23,41,46,47,48,53,54,0]),([w1,w4,w2,w87,w0],[1,3,5,8,13,16,20,22,27,47,48,51,54,63,0]),([w1,w4,w266,w2,w3,w0],[2,9,11,20,27,29,45,47,49,51,53,54]),([w391,w4,w2,w3,w0],[1,2,3,20,27,46,47,48]),([w53,w4,w2,w3,w0],[2,3,5,7,13,19,20,22,24,46,47,48,49,0]),([w1,w4,w155,w2,w3,w0],[3,10,14,22,26,46,48,51])]
noncomputable def s7_G6x3:=[([w1,w4,w2,w55,w6,w3,w0],[2,3,5,6,9,11,16,20,24,35,46,51,53,54,58,0]),([w1,w2,w55,w6,w3,w0],[1,2,3,5,6,7,11,20,24,27,29,34,36,47,50,51,53,58,0]),([w1,w2,w6,w3,w0,w295],[1,2,5,8,14,15,17,19,20,22,27,34,47,50,51,53,0]),([w1,w4,w2,w3,w484],[1,2,5,11,13,27,46,47,48]),([w225,w1,w4,w2,w3,w0],[3,8,9,12,13,14,22,23,27,47,51,52]),([w76,w1,w4,w2,w3,w0],[2,3,9,11,14,47,51,52,53]),([w1,w4,w2,w12,w3,w109,w0],[8,9,11,12,20,22,27,46,52,54])]
noncomputable def s7_G6x4:=[([w1,w4,w2,w13,w0],[1,2,4,5,11,12,13,15,16,20,46,47,51,54,55,0]),([w177,w1,w4,w2,w3,w0],[3,20,27,36,46,47,48,51,54,55]),([w84,w1,w4,w2,w3,w0],[8,9,11,13,14,20,22,27,46,51,52,54,0]),([w232,w1,w4,w2,w3,w0],[5,8,11,12,14,22,27,46,51,52,54]),([w1,w4,w186,w2,w3,w0],[2,3,5,12,14,16,47,51,59]),([w1,w186,w2,w3,w0],[1,2,3,5,14,16,19,20,22,47,48]),([w1,w4,w157,w2,w3,w0],[3,5,8,9,11,13,14,17,26,27,46,51,52,53,54,0])]
noncomputable def s7_G6x5:=[([w1,w95,w6,w3,w0],[1,2,3,5,6,8,11,12,14,16,19,20,45,46,51,0]),([w1,w421,w2,w3,w0],[1,2,3,5,11,13,14,46,47,53]),([w148,w1,w4,w2,w12,w0],[2,5,6,8,9,10,11,14,27,46,47,48,49,52]),([w130,w1,w4,w2,w3,w0],[1,3,8,9,11,14,20,29,46,47,49,52]),([w34,w1,w4,w2,w12,w3],[3,8,13,20,22,46,47,48,52,54,0]),([w1,w4,w2,w192,w3,w0],[5,7,14,23,47,49,51,53,0]),([w67,w1,w4,w2,w12,w3],[2,3,6,7,8,12,13,20,23,27,46,47,52]),([w83,w1,w4,w2,w6,w0],[2,5,12,16,20,46,47,51,55,0])]
noncomputable def s7_G6x6:=[([w99,w1,w2,w6,w3,w0],[1,2,3,5,11,12,14,15,16,17,20,45,46,47,50,53,0]),([w176,w1,w2,w6,w3,w0],[1,5,15,16,20,24,46,47,50,51,53,0])]
noncomputable def s7_G6x7:=[([w63,w1,w6,w3,w0],[1,2,3,5,9,11,13,14,16,20,46,53,0]),([w29,w1,w2,w6,w3,w0],[1,2,3,5,11,12,14,16,19,21,27,46,47,48,50,51,0]),([w66,w1,w2,w12,w3,w0],[1,2,3,8,20,22,23,27,46,47,53]),([w1,w4,w2,w3,w102,w0],[6,8,11,24,46,47,52,54]),([w1,w4,w2,w12,w3,w15],[1,3,5,8,9,15,20,22,26,27,46,48,51,53,0]),([w29,w1,w4,w2,w12,w3],[2,3,19,20,22,27,29,46,48,51,54,0]),([w27,w29,w1,w4,w2,w3],[2,3,5,8,19,20,22,27,29,46,51,54,0])]
noncomputable def s7_G6x8:=[([w1,w4,w2,w3,w281],[1,2,3,5,8,14,22,27,46,47]),([w1,w4,w2,w13,w3,w0],[1,5,11,19,20,27,46,47,49,54]),([w4,w2,w270,w3,w0],[1,2,3,8,11,12,20,27,46,47,0]),([w1,w4,w2,w162,w3,w0],[2,3,4,10,12,16,20,46,47,48,51,52,55]),([w1,w2,w162,w3,w0],[1,2,3,8,10,11,12,20,23,27,47,51,53,54,0]),([w242,w4,w2,w3,w0],[1,2,5,11,13,27,46,47,48]),([w1,w4,w2,w12,w3,w89],[1,2,3,5,8,10,11,13,20,22,27,47,48,51,0])]
noncomputable def s7_G6x9:=[([w1,w4,w2,w12,w165,w0],[2,4,8,11,12,14,15,27,46,47,48,52,0]),([w113,w1,w4,w2,w3,w0],[1,3,5,8,9,14,15,17,19,26,27,45,51,53,0])]
noncomputable def s7_G6x10:=[([w1,w4,w2,w68,w3,w0],[3,8,9,20,27,46,47,48,49,54]),([w99,w1,w4,w2,w6,w3,w0],[3,14,17,20,46,47,50,51,0]),([w1,w4,w262,w2,w3,w0],[2,4,9,11,47,52,53,54]),([w1,w4,w2,w60,w3,w0],[2,3,5,8,22,27,46,47,48,51,54,0]),([w1,w4,w2,w3,w278,w0],[3,4,22,46,47,52,53,54]),([w1,w4,w2,w87,w3,w0],[2,3,8,20,22,27,45,47,48,51,54]),([w1,w4,w2,w12,w3,w0],[2,3,8,22,27,46,47,48,54])]
noncomputable def s7_G6x11:=[([w66,w76,w1,w2,w3,w0],[1,2,3,4,5,22,47,51,53]),([w1,w4,w2,w3,w109,w0],[1,2,3,5,9,11,16,24,46,51])]
noncomputable def s7_G6x12:=[([w243,w1,w4,w2,w3,w0],[2,9,10,11,14,47,52,53]),([w34,w1,w4,w2,w6,w3,w0],[3,6,10,13,14,19,46,47,48,50,51,52,54,0]),([w67,w1,w4,w2,w6,w3,w0],[2,10,13,14,19,46,47,50,51,52,53,0]),([w1,w2,w6,w3,w0,w89],[1,2,3,4,5,22,47,51,53,0]),([w83,w1,w2,w6,w0],[1,2,3,5,8,11,12,13,16,20,21,46,47,51,0]),([w27,w66,w1,w2,w3,w0],[1,2,3,5,9,20,22,23,27,29,46,47,53,0])]
noncomputable def s7_G6x13:=[([w69,w1,w4,w2,w6,w3,w0],[5,11,20,22,26,27,51,53,58,59,0]),([w338,w1,w4,w2,w0],[1,2,5,9,11,24,46,47,48])]
noncomputable def s7_G6x14:=[([w34,w4,w2,w3,w165,w0],[1,2,3,6,8,14,22,46,47,48,49,52,0]),([w1,w4,w2,w3,w281,w0],[1,2,8,11,14,22,27,46,47,52]),([w67,w66,w1,w2,w3,w0],[1,2,3,5,7,9,13,14,23,46,47,53,0]),([w1,w4,w2,w13,w6,w3,w0],[3,13,16,20,27,46,47,51,55,0]),([w65,w1,w6,w3,w0],[1,2,3,5,11,12,13,20,23,27,46,53,0]),([w1,w2,w13,w6,w3,w0],[1,2,3,11,13,15,20,27,45,46,47,51,53,0]),([w1,w4,w2,w12,w3,w119,w0],[1,8,14,20,22,27,47,52,54,0])]
noncomputable def s7_G6x15:=[([w1,w4,w2,w159,w3,w0],[1,5,8,12,22,24,47,49,51,0]),([w1,w4,w2,w13,w6,w0],[1,2,3,5,11,13,14,16,20,46,51,54,55,0]),([w1,w6,w3,w120,w0],[1,2,3,5,8,11,12,14,16,20,45,46,51,0]),([w1,w2,w13,w6,w0],[1,2,3,5,11,13,15,16,20,24,47,51,55,0]),([w66,w1,w2,w3,w0,w89],[1,2,4,5,9,11,47,51,53,0]),([w70,w4,w2,w3,w0],[1,2,3,5,13,16,22,24,47,48,49,51,62,0]),([w1,w4,w2,w193,w3,w0],[2,3,4,5,9,29,47,51,53,0])]
noncomputable def s7_G6x16:=[([w1,w4,w2,w271,w3,w0],[1,3,8,14,19,22,46,47,49,52]),([w69,w1,w2,w6,w3,w0],[1,2,3,5,8,11,14,15,20,27,36,39,46,50,51,53,59,0])]
noncomputable def s7_G6x17:=[([w1,w4,w189,w2,w3,w0],[1,2,3,4,5,6,8,11,12,46,47]),([w1,w253,w4,w2,w3,w0],[1,2,3,14,22,46,47,52,53]),([w1,w4,w2,w55,w3,w0],[5,6,11,16,20,24,34,47,51,52,53,54,58,0]),([w1,w4,w2,w86,w3,w0],[1,5,7,12,14,16,17,19,22,27,29,47,49,51,52,53,54,0]),([w227,w1,w4,w2,w3,w0],[2,4,9,11,47,52,53,54]),([w65,w1,w4,w2,w12,w0],[1,2,3,5,8,9,10,14,22,27,46,47,48,53,0]),([w27,w76,w1,w4,w2,w3],[2,3,5,9,11,13,14,27,47,51,53,54])]
noncomputable def s7_G6x18:=[([w114,w1,w2,w6,w3,w0],[1,2,3,5,6,11,13,14,15,45,46,47,50,51]),([w1,w4,w2,w6,w12,w3,w0],[2,3,5,10,11,12,20,27,46,47,48,51,54,0]),([w27,w1,w4,w2,w6,w3,w0],[2,3,5,11,12,14,20,27,46,47,51,53,54,0]),([w1,w2,w6,w12,w3,w0],[1,2,3,5,8,11,20,27,46,47,51,53,0]),([w27,w1,w2,w6,w3,w0],[1,2,3,5,11,14,20,27,29,46,47,51,53,0]),([w1,w2,w6,w3,w0],[1,2,3,5,11,12,13,20,27,45,47,51,53,0]),([w1,w415,w2,w3,w0],[1,2,3,8,10,11,12,27,46,47]),([w144,w1,w4,w2,w3,w0],[3,5,13,14,17,22,26,27,46,48,49,51,54,61,0])]
noncomputable def s7_G6x19:=[([w44,w1,w2,w6,w3,w0],[1,2,3,5,10,12,15,20,27,46,47,51]),([w83,w1,w4,w2,w0],[2,3,5,8,11,12,16,21,46,47]),([w177,w1,w2,w6,w3,w0],[1,2,5,12,15,27,36,46,47,51,53,0]),([w84,w1,w2,w6,w3,w0],[1,2,3,5,7,9,11,12,14,16,17,19,20,27,29,39,47,50,51,53,0])]
noncomputable def s7_G6x20:=[([w1,w4,w107,w2,w3,w0],[3,5,13,14,46,47,48,49,51,52]),([w1,w107,w2,w3,w0],[1,2,5,9,11,13,14,15,16,47,49,51,52,53]),([w1,w4,w190,w2,w3,w0],[3,5,8,9,11,14,46,49,51]),([w1,w4,w258,w2,w3,w0],[2,3,4,5,9,16,46,48,51]),([w76,w1,w2,w6,w3,w0],[1,2,4,5,9,11,47,51,53])]
noncomputable def s7_G6x21:=[([w63,w34,w4,w2,w3,w0],[1,2,5,6,8,13,14,22,26,46,47,49,53,0]),([w1,w4,w2,w135,w3,w0],[2,3,4,5,12,16,47,51,58]),([w1,w2,w135,w3,w0],[1,2,3,5,8,11,12,20,27,47,51,52,58])]
noncomputable def s7_G6x22:=[([w1,w252,w4,w2,w3,w0],[2,6,11,14,15,46,47,52]),([w66,w34,w1,w2,w3,w0],[1,3,5,8,9,13,22,24,46,47,53]),([w1,w4,w2,w452,w0],[1,3,5,14,46,47,48,49]),([w1,w4,w2,w3,w476,w0],[3,6,8,14,22,46,47,52,54]),([w1,w4,w2,w3,w278],[1,2,3,5,8,12,22,27,46,47]),([w76,w1,w4,w2,w12,w3],[2,3,8,9,13,20,27,47,48,51,54,0]),([w1,w4,w2,w3,w119,w0],[1,2,3,5,8,14,16,22,41,47,48,51,0])]
noncomputable def s7_D6:=(BN (BN (BN (BN (BN (BL s7_G6x0) (BN (BL s7_G6x1) (BL s7_G6x2))) (BN (BN (BL s7_G6x3) (BL s7_G6x4)) (BL s7_G6x5))) (BN (BL s7_G6x6) (BL s7_G6x7))) (BN (BN (BL s7_G6x8) (BN (BL s7_G6x9) (BN (BL s7_G6x10) (BL s7_G6x11)))) (BL s7_G6x12))) (BN (BN (BN (BL s7_G6x13) (BL s7_G6x14)) (BN (BL s7_G6x15) (BN (BL s7_G6x16) (BL s7_G6x17)))) (BN (BN (BL s7_G6x18) (BN (BN (BL s7_G6x19) (BL s7_G6x20)) (BL s7_G6x21))) (BL s7_G6x22))))
set_option maxHeartbeats 0 in theorem s7_C6x0 : K true s7_T s7_t 5 s7_D5 s7_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x1 : K true s7_T s7_t 5 s7_D5 s7_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x2 : K true s7_T s7_t 5 s7_D5 s7_G6x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x3 : K true s7_T s7_t 5 s7_D5 s7_G6x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x4 : K true s7_T s7_t 5 s7_D5 s7_G6x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x5 : K true s7_T s7_t 5 s7_D5 s7_G6x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x6 : K true s7_T s7_t 5 s7_D5 s7_G6x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x7 : K true s7_T s7_t 5 s7_D5 s7_G6x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x8 : K true s7_T s7_t 5 s7_D5 s7_G6x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x9 : K true s7_T s7_t 5 s7_D5 s7_G6x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x10 : K true s7_T s7_t 5 s7_D5 s7_G6x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x11 : K true s7_T s7_t 5 s7_D5 s7_G6x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x12 : K true s7_T s7_t 5 s7_D5 s7_G6x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x13 : K true s7_T s7_t 5 s7_D5 s7_G6x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x14 : K true s7_T s7_t 5 s7_D5 s7_G6x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x15 : K true s7_T s7_t 5 s7_D5 s7_G6x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x16 : K true s7_T s7_t 5 s7_D5 s7_G6x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x17 : K true s7_T s7_t 5 s7_D5 s7_G6x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x18 : K true s7_T s7_t 5 s7_D5 s7_G6x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x19 : K true s7_T s7_t 5 s7_D5 s7_G6x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x20 : K true s7_T s7_t 5 s7_D5 s7_G6x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x21 : K true s7_T s7_t 5 s7_D5 s7_G6x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x22 : K true s7_T s7_t 5 s7_D5 s7_G6x22 = true := by decide +kernel
theorem s7_I6 : LevelNT true s7_T 6 s7_D6 := (LN (LN (LN (LN (LN (LL s7_B s7_W s7_I5 s7_C6x0) (LN (LL s7_B s7_W s7_I5 s7_C6x1) (LL s7_B s7_W s7_I5 s7_C6x2))) (LN (LN (LL s7_B s7_W s7_I5 s7_C6x3) (LL s7_B s7_W s7_I5 s7_C6x4)) (LL s7_B s7_W s7_I5 s7_C6x5))) (LN (LL s7_B s7_W s7_I5 s7_C6x6) (LL s7_B s7_W s7_I5 s7_C6x7))) (LN (LN (LL s7_B s7_W s7_I5 s7_C6x8) (LN (LL s7_B s7_W s7_I5 s7_C6x9) (LN (LL s7_B s7_W s7_I5 s7_C6x10) (LL s7_B s7_W s7_I5 s7_C6x11)))) (LL s7_B s7_W s7_I5 s7_C6x12))) (LN (LN (LN (LL s7_B s7_W s7_I5 s7_C6x13) (LL s7_B s7_W s7_I5 s7_C6x14)) (LN (LL s7_B s7_W s7_I5 s7_C6x15) (LN (LL s7_B s7_W s7_I5 s7_C6x16) (LL s7_B s7_W s7_I5 s7_C6x17)))) (LN (LN (LL s7_B s7_W s7_I5 s7_C6x18) (LN (LN (LL s7_B s7_W s7_I5 s7_C6x19) (LL s7_B s7_W s7_I5 s7_C6x20)) (LL s7_B s7_W s7_I5 s7_C6x21))) (LL s7_B s7_W s7_I5 s7_C6x22))))
noncomputable def s7_G7x0:=[([w1,w4,w265,w2,w3,w0],[1,2,3,4,5,6,7,8,9,10,11,12,13,45,46,47,48,0]),([w114,w1,w4,w2,w3,w0],[1,2,3,4,5,6,11,12,13,14,15,45,46,47,48,49,51,0]),([w248,w1,w4,w2,w3,w0],[1,2,3,4,5,8,11,12,14,27,46,47,49]),([w325,w1,w4,w2,w3,w0],[2,5,7,8,11,12,14,20,23,27,28,46,47,48,49,0]),([w1,w4,w134,w2,w3,w0],[1,2,3,5,8,11,12,13,19,20,23,27,40,45,46,47,48,53,54,55,0]),([w27,w1,w4,w2,w3,w0],[1,2,3,5,9,12,14,20,27,29,33,46,47,48,49,0])]
noncomputable def s7_G7x1:=[([w1,w4,w2,w95,w3,w0],[1,2,3,5,6,8,12,13,14,16,18,19,22,23,46,47,48,0]),([w148,w1,w4,w2,w3,w0],[1,2,3,5,6,8,9,11,13,14,20,27,28,29,45,46,47,48,0]),([w44,w1,w4,w2,w3,w0],[1,2,3,10,11,12,15,19,27,45,46,47,48,51,0]),([w226,w1,w4,w2,w3,w0],[1,2,3,5,8,11,12,13,14,23,27,42,46,47,48,51,0]),([w210,w1,w4,w2,w3,w0],[1,2,3,5,11,13,16,19,22,24,44,45,47,48,59,0]),([w76,w1,w4,w2,w3,w0],[1,3,5,8,9,13,23,24,26,27,44,45,47,48,49,51,52,53,54,0])]
noncomputable def s7_G7x2:=[([w63,w1,w4,w2,w3,w0],[1,2,3,5,8,13,16,22,23,24,25,45,46,47,48,0]),([w1,w4,w2,w3,w165,w0],[1,2,3,4,5,8,11,13,14,20,27,46,47,48,0]),([w1,w4,w2,w3,w0,w292],[1,2,3,5,13,14,30,46,47,48]),([w241,w1,w4,w2,w3,w0],[1,2,3,5,11,12,14,15,31,46,47,48,49]),([w66,w1,w2,w3,w0],[1,2,3,5,8,9,12,13,14,20,22,23,27,45,47,0]),([w1,w4,w2,w3,w11,w0],[1,2,3,8,10,11,16,20,23,24,29,45,46,47,48,0]),([w1,w4,w2,w12,w3,w0],[1,2,3,5,8,10,11,20,22,27,38,46,47,48,49,52,54,0])]
noncomputable def s7_G7x3:=[([w1,w4,w2,w3,w0,w15],[1,2,3,5,8,9,15,19,24,26,27,45,46,47,48,49,51,53,0]),([w65,w1,w4,w2,w3,w0],[1,2,3,5,8,9,12,20,22,27,42,45,46,47,48,0]),([w1,w4,w268,w2,w3,w0],[1,2,3,5,6,8,9,10,13,14,16,19,43,45,47,48,52,58,0]),([w28,w1,w4,w2,w3,w0],[1,2,3,5,6,11,15,20,27,33,46,47,48,0])]
noncomputable def s7_G7x4:=[([w1,w4,w2,w6,w3,w0],[2,3,10,11,13,19,20,24,27,45,46,47,48,49,51,0]),([w1,w2,w6,w3,w0],[1,2,3,5,8,11,13,20,24,27,45,47,0]),([w230,w1,w4,w2,w3,w0],[1,2,3,8,10,11,12,13,14,16,26,45,47,48,0]),([w29,w1,w4,w2,w3,w0],[2,3,5,7,11,12,14,19,22,27,29,45,46,47,48,49,51,52,54,0])]
noncomputable def s7_G7x5:=[([w78,w1,w4,w2,w3,w0],[1,2,3,8,9,10,11,14,16,17,18,19,45,46,47,48,49,52,53,0]),([w179,w1,w4,w2,w3,w0],[1,2,5,9,11,13,14,15,16,24,25,46,47,49,51,52]),([w34,w1,w4,w2,w3,w0],[1,2,3,8,10,12,13,14,19,22,26,30,46,47,48,49,52,0]),([w67,w1,w4,w2,w3,w0],[2,3,5,6,7,13,19,23,24,27,31,46,47,48,49,0]),([w1,w4,w2,w3,w120,w0],[1,2,3,5,8,9,12,14,16,20,22,40,46,47,48,0]),([w1,w4,w2,w3,w0,w89],[1,2,3,5,11,13,16,22,24,27,43,45,47,48,49,51,61,0]),([w1,w4,w2,w3,w0,w7],[1,2,3,5,20,27,38,46,47,48])]
noncomputable def s7_D7:=(BN (BN (BN (BN (BL s7_G7x0) (BL s7_G7x1)) (BL [])) (BL s7_G7x2)) (BN (BL s7_G7x3) (BN (BL s7_G7x4) (BL s7_G7x5))))
set_option maxHeartbeats 0 in theorem s7_C7x0 : K true s7_T s7_t 6 s7_D6 s7_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C7x1 : K true s7_T s7_t 6 s7_D6 s7_G7x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C7x2 : K true s7_T s7_t 6 s7_D6 s7_G7x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C7x3 : K true s7_T s7_t 6 s7_D6 s7_G7x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C7x4 : K true s7_T s7_t 6 s7_D6 s7_G7x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C7x5 : K true s7_T s7_t 6 s7_D6 s7_G7x5 = true := by decide +kernel
theorem s7_I7 : LevelNT true s7_T 7 s7_D7 := (LN (LN (LN (LN (LL s7_B s7_W s7_I6 s7_C7x0) (LL s7_B s7_W s7_I6 s7_C7x1)) levelEmpty) (LL s7_B s7_W s7_I6 s7_C7x2)) (LN (LL s7_B s7_W s7_I6 s7_C7x3) (LN (LL s7_B s7_W s7_I6 s7_C7x4) (LL s7_B s7_W s7_I6 s7_C7x5))))
noncomputable def s7_G8x0:=[([w1,w4,w2,w3,w0],[1,2,3,5,7,9,11,13,15,16,19,20,23,24,27,29,45,0])]
noncomputable def s7_D8:=(BL s7_G8x0)
set_option maxHeartbeats 0 in theorem s7_C8x0 : K true s7_T s7_t 7 s7_D7 s7_G8x0 = true := by decide +kernel
theorem s7_I8 : LevelNT true s7_T 8 s7_D8 := (LL s7_B s7_W s7_I7 s7_C8x0)
theorem s7_L : LowN true s7_R s7_T 9 := lowSearchT s7_B s7_I8 48 (rfl)
def s8_T : Nat := 0x28a028a028a028a028a028a028a028a
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,13,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RL (1,0)) (RL (3,5))) (RN (RL (7,2)) (RL (3,11)))) (RN (RN (RL (3,0)) (RL (7,5))) (RL (9,0)))) (RN (RN (RN (RL (1,2)) (RL (9,11))) (RL (1,8))) (RN (RN (RL (1,4)) (RL (9,5))) (RL (1,5))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w1,w4,w2,w3],[1,2,3,4,5,6,7,8,9,10,11,12,13])]
noncomputable def s8_D3:=(BL s8_G3x0)
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := by decide +kernel
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 5 (rfl)
def s9_T : Nat := 0x2ec02ec02ec02ec02ec02ec02ec02ec
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x22222222222222222222222222222222,3,[2,3]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3,[1,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s9_B s1_B s1_L rfl,mkSlice (w:=1) s9_B s1_B s1_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s9_t : Tabs := (2,9,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (5,4))) (RN (RL (3,0)) (RL (9,11)))) (RN (RN (RL (2,1)) (RL (6,4))) (RN (RL (9,8)) (RL (9,13))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D4 : BTree StP := BL []
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := levelEmpty
noncomputable def s9_G5x0:=[([w1,w4,w2,w3],[1,2,3,4,5,6,7,8,9,10,11])]
noncomputable def s9_D5:=(BL s9_G5x0)
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := by decide +kernel
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 5 (rfl)
def s10_T : Nat := 0x2aeecac02aeecac02aeecac02aeecac
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14),(4,1,17)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x22002200220022002200220022002200,3,[2,4]),(0xa000a000a000a000a000a000a000a00,3,[1,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,3,[0,3,4]),(0xff000000ff000000ff000000ff,3,[0,1,2]),(0xf0f00000f0f00000f0f00000f0f0000,3,[0,1,3]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0x55555555555555555555555555555555,4,[1,3,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=9) s10_B s1_B s1_L rfl,mkSlice (w:=9) s10_B s1_B s1_L rfl,mkSlice (w:=6) s10_B s2_B s2_L rfl,mkSlice (w:=0) s10_B s5_B s5_L rfl,mkSlice (w:=16) s10_B s2_B s2_L rfl,mkSlice (w:=16) s10_B s4_B s4_L rfl,mkSlice (w:=0) s10_B s8_B s8_L rfl,mkSlice (w:=8) s10_B s9_B s9_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RN (RL (2,[])) (RL (6,[])))) (RN (RN (RL (1,[])) (RL (5,[]))) (RN (RL (3,[])) (RL (7,[])))))
def s10_t : Tabs := (8,49,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RN (RN (RL (7,6)) (RL (25,16))) (RN (RL (11,27)) (RL (21,1)))) (RN (RN (RL (18,16)) (RL (25,9))) (RL (3,0)))) (RN (RN (RN (RL (17,16)) (RL (17,0))) (RL (23,22))) (RN (RN (RL (21,20)) (RL (18,0))) (RL (17,20))))) (RN (RN (RN (RN (RL (2,0)) (RL (13,12))) (RL (2,1))) (RN (RN (RL (14,6)) (RL (10,6))) (RL (2,6)))) (RN (RN (RN (RL (13,4)) (RL (2,4))) (RL (21,29))) (RN (RN (RL (18,22)) (RL (18,6))) (RL (14,30)))))) (RN (RN (RN (RN (RN (RL (3,1)) (RL (13,9))) (RL (15,31))) (RN (RN (RL (18,26)) (RL (7,1))) (RL (10,26)))) (RN (RN (RN (RL (5,12)) (RL (25,1))) (RL (25,27))) (RN (RN (RL (19,27)) (RL (23,27))) (RL (5,0))))) (RN (RN (RN (RN (RL (5,4)) (RL (5,20))) (RL (13,29))) (RN (RN (RL (17,1)) (RL (23,29))) (RL (3,6)))) (RN (RN (RN (RL (14,12)) (RL (2,16))) (RL (25,29))) (RN (RN (RL (5,1)) (RL (10,8))) (RL (25,24))))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0:=[([w4,w263,w2,w12],[1,2,14,15,20,24,32])]
noncomputable def s10_D3:=(BL s10_G3x0)
set_option maxHeartbeats 0 in theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := by decide +kernel
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
noncomputable def s10_G4x0:=[([w70,w37,w4,w2,w12],[1,4,11,15,18,20,24,51,0]),([w239,w1,w4,w2,w12],[1,2,11,15,17,20,24,32,51,53]),([w182,w4,w2,w12,w3],[1,2,8,10,15,17,20,24,32]),([w27,w182,w4,w2,w3],[1,2,8,11,15,17,18,24,50]),([w240,w70,w4,w2,w12],[8,11,15,22,24,51])]
noncomputable def s10_G4x1:=[([w48,w188,w107,w2,w0],[11,12,15,18,50,51]),([w174,w1,w4,w2,w0],[1,5,8,10,12,22,31,50]),([w1,w4,w2,w194,w0],[2,5,9,10,15,16,53]),([w75,w1,w37,w2,w0],[1,2,5,8,12,15,22,23,27]),([w4,w263,w2,w3,w0],[1,2,14,15,17,20,23,24,32,0])]
noncomputable def s10_D4:=(BN (BL s10_G4x0) (BL s10_G4x1))
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C4x1 : K true s10_T s10_t 3 s10_D3 s10_G4x1 = true := by decide +kernel
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LN (LL s10_B s10_W s10_I3 s10_C4x0) (LL s10_B s10_W s10_I3 s10_C4x1))
noncomputable def s10_G5x0:=[([w315,w1,w4,w158,w3,w0],[1,3,5,6,8,10,11,12,52,53]),([w149,w1,w4,w2,w87,w0],[4,5,8,9,10,14,51,52,53,54]),([w1,w4,w2,w273,w0],[5,10,11,15,50,52,53]),([w1,w2,w440,w6,w3,w0],[2,5,10,11,12,35,50,52]),([w4,w264,w2,w12,w0],[9,14,15,23,32,50,51,53]),([w326,w1,w4,w2,w60,w0],[2,3,15,16,22,24,26,50,53]),([w215,w1,w4,w2,w87,w0],[2,8,9,15,16,24,31,51,53]),([w333,w1,w4,w2,w87,w0],[1,12,15,18,24,32,52,53,54])]
noncomputable def s10_G5x1:=[([w246,w1,w4,w12,w0],[5,9,10,15,23,50,51,53]),([w48,w1,w4,w2,w13,w0],[3,12,15,26,50,51,53]),([w1,w4,w2,w13,w0],[5,10,11,15,50,52,53]),([w1,w4,w2,w101,w0],[2,5,9,11,12,15,16,26,50,52,53]),([w317,w1,w4,w96,w3,w0],[1,8,9,10,11,23,32,50,52,53]),([w231,w1,w4,w12,w0],[5,9,10,15,23,50,51,53]),([w1,w37,w4,w2,w12,w89],[1,2,9,11,15,18,20,24,32,51,53,0]),([w1,w4,w2,w438,w0],[5,10,11,15,50,52,53]),([w1,w4,w2,w272,w0],[5,9,10,11,15,16,51,52,53])]
noncomputable def s10_G5x2:=[([w1,w423,w107,w2,w3,w0],[1,2,8,11,12,14,21,52,54]),([w147,w1,w4,w2,w3,w0],[1,8,10,12,15,22,23,24,31,32]),([w144,w1,w4,w2,w12,w3],[1,2,12,15,17,20,24,32,48,51,54])]
noncomputable def s10_G5x3:=[([w1,w4,w188,w2,w0],[5,10,11,15,50,52,53]),([w1,w4,w424,w2,w0],[5,10,15,50,52,53]),([w1,w4,w2,w68,w286,w0],[1,4,15,16,22,24,32,50,53]),([w69,w1,w4,w2,w13,w0],[5,8,9,10,11,12,35,52,53]),([w1,w4,w13,w96,w0],[5,11,15,23,50,52,53]),([w1,w4,w2,w86,w12,w3],[1,2,8,10,17,20,24,32,51,53,0]),([w70,w4,w2,w12,w3],[1,2,4,11,15,18,20,22,24,51,54,0])]
noncomputable def s10_G5x4:=[([w34,w4,w2,w436,w3,w0],[1,2,8,10,11,21,31,50,51]),([w83,w1,w4,w2,w55,w0],[1,5,8,10,12,13,15,22,34,52,53]),([w66,w1,w2,w60,w0],[1,2,3,10,12,15,22,32,50,52,54]),([w27,w1,w4,w2,w86,w3],[1,8,11,17,18,23,35,50,53,54,0])]
noncomputable def s10_G5x5:=[([w1,w4,w435,w158,w3,w0],[1,3,5,6,8,10,11,12,13,14,50,52,54]),([w381,w1,w4,w2,w3,w0],[2,4,5,8,10,11,14,17,20,50,52]),([w374,w70,w4,w2,w3,w0],[10,11,15,20,23,24,26,52,56])]
noncomputable def s10_G5x6:=[([w67,w1,w4,w2,w55,w3],[2,8,11,13,14,15,16,17,38,53,54]),([w1,w37,w2,w13,w6,w0],[5,7,8,12,26,50,51,52]),([w1,w2,w6,w12,w3,w15],[4,8,12,15,18,22,32,50,53,54]),([w69,w83,w1,w4,w2,w0],[1,5,8,9,10,11,12,22,51,52]),([w239,w1,w4,w2,w3,w0],[15,20,23,24,32,51,52,53,56,0]),([w182,w4,w2,w3,w0],[2,4,8,9,11,20,23,24,27,32,52,56,0])]
noncomputable def s10_G5x7:=[([w1,w393,w4,w2,w3,w0],[2,8,11,12,17,23,26,52,54]),([w113,w1,w4,w2,w12,w3],[1,8,9,11,15,18,20,32,54]),([w1,w2,w272,w135,w0],[5,9,10,11,15,16,51,52,53]),([w240,w70,w4,w2,w3,w0],[2,8,14,15,18,22,24,51,52,56,0])]
noncomputable def s10_G5x8:=[([w1,w188,w107,w2,w0],[1,2,5,9,10,11,12,15,16,26,51,52,0]),([w1,w4,w2,w6,w68,w0],[1,5,11,26,31,50,53,54,0]),([w99,w1,w4,w2,w13,w0],[5,10,11,15,17,26,50,52]),([w1,w37,w2,w6,w12,w0],[1,3,8,9,15,27,32,50,51,52,54,0]),([w1,w2,w6,w60,w3,w0],[1,3,12,22,32,50,52,54]),([w1,w2,w6,w60,w0],[2,3,5,8,12,16,22,26,32,51,52,54]),([w75,w1,w4,w2,w3,w0],[1,8,11,12,15,22,24,27,32,41,50,54,0]),([w1,w4,w2,w163,w3,w0],[1,8,10,11,12,15,23,27,32,38,52,54])]
noncomputable def s10_G5x9:=[([w78,w1,w4,w86,w3,w0],[5,10,11,15,16,17,20,23,24,26,50,52,54]),([w1,w4,w2,w68,w198,w0],[1,5,8,9,24,32,51,53]),([w1,w4,w2,w195,w3,w0],[2,8,11,12,13,31,32,50,52,53,54]),([w67,w1,w4,w2,w13,w0],[8,10,11,15,31,50,51,52,53,0]),([w26,w1,w2,w13,w6,w0],[1,2,5,10,11,12,27,50,52]),([w229,w4,w2,w3,w0,w89],[2,8,9,10,11,13,50,51,53,56]),([w70,w37,w4,w2,w3,w0],[4,15,18,20,23,24,51,52,56,0]),([w1,w4,w157,w2,w12,w3],[1,15,20,22,26,34,35,50,53,54])]
noncomputable def s10_D5:=(BN (BN (BN (BN (BL s10_G5x0) (BN (BN (BL []) (BL s10_G5x1)) (BL []))) (BL s10_G5x2)) (BN (BL s10_G5x3) (BL s10_G5x4))) (BN (BN (BL s10_G5x5) (BN (BL s10_G5x6) (BL s10_G5x7))) (BN (BL s10_G5x8) (BL s10_G5x9))))
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C5x1 : K true s10_T s10_t 4 s10_D4 s10_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C5x2 : K true s10_T s10_t 4 s10_D4 s10_G5x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C5x3 : K true s10_T s10_t 4 s10_D4 s10_G5x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C5x4 : K true s10_T s10_t 4 s10_D4 s10_G5x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C5x5 : K true s10_T s10_t 4 s10_D4 s10_G5x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C5x6 : K true s10_T s10_t 4 s10_D4 s10_G5x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C5x7 : K true s10_T s10_t 4 s10_D4 s10_G5x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C5x8 : K true s10_T s10_t 4 s10_D4 s10_G5x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C5x9 : K true s10_T s10_t 4 s10_D4 s10_G5x9 = true := by decide +kernel
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LN (LN (LN (LN (LL s10_B s10_W s10_I4 s10_C5x0) (LN (LN levelEmpty (LL s10_B s10_W s10_I4 s10_C5x1)) levelEmpty)) (LL s10_B s10_W s10_I4 s10_C5x2)) (LN (LL s10_B s10_W s10_I4 s10_C5x3) (LL s10_B s10_W s10_I4 s10_C5x4))) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x5) (LN (LL s10_B s10_W s10_I4 s10_C5x6) (LL s10_B s10_W s10_I4 s10_C5x7))) (LN (LL s10_B s10_W s10_I4 s10_C5x8) (LL s10_B s10_W s10_I4 s10_C5x9))))
noncomputable def s10_G6x0:=[([w352,w1,w4,w3,w0],[1,2,6,10,11,13,15,16,22,50,51]),([w349,w1,w4,w2,w3,w0],[5,8,11,14,16,22,24,51,52,53,56]),([w386,w1,w4,w2,w3,w0],[6,12,14,15,22,24,32,50,51,53,56]),([w27,w34,w1,w4,w2,w3],[5,8,11,12,15,22,24,31,35,50,51,53]),([w383,w1,w4,w2,w3,w0],[2,11,15,16,20,23,50,51,52,54,56]),([w216,w1,w4,w2,w3,w0],[1,2,9,10,11,15,16,32,33,50,51,55,56])]
noncomputable def s10_G6x1:=[([w1,w2,w6,w3,w0,w15],[4,8,9,11,14,22,26,32,40,50,51,52,54,0]),([w4,w264,w2,w3,w0],[1,3,9,12,14,15,16,32,50,51,0]),([w1,w4,w96,w3,w0],[1,2,8,9,11,12,15,16,23,32,50,52,53,0]),([w1,w37,w4,w2,w12,w0],[1,9,11,15,23,24,32,44,50,51,53,55,0]),([w1,w153,w4,w2,w3,w0],[2,8,9,12,15,32,34,35,50,51,52,53])]
noncomputable def s10_G6x2:=[([w1,w4,w2,w68,w0],[1,2,8,11,12,24,27,31,32,50,51,53,55,56,0]),([w229,w4,w2,w3,w0],[8,9,10,11,12,13,15,18,23,50,51,53,0]),([w1,w4,w2,w60,w0],[2,3,4,10,12,22,24,26,27,32,50,52,53,54,55,0]),([w1,w4,w134,w2,w12,w0],[1,8,10,11,15,22,35,46,50,51,53,54,55]),([w1,w4,w2,w87,w0],[2,4,8,11,12,15,16,23,24,31,32,51,52,53,55,0]),([w1,w4,w266,w2,w3,w0],[8,12,15,34,35,50,51,52,53,54]),([w53,w1,w4,w2,w3,w0],[2,8,11,14,16,50,51,55,56]),([w1,w4,w155,w2,w3,w0],[4,11,16,23,27,50,52,55])]
noncomputable def s10_G6x3:=[([w1,w4,w434,w3,w0],[1,3,5,9,11,14,15,16,26,50,51]),([w1,w4,w2,w55,w6,w3,w0],[1,5,8,10,11,12,13,15,16,23,27,39,50,52,53,54,0]),([w225,w1,w4,w2,w3,w0],[8,10,12,22,24,32,34,51,52,53]),([w76,w1,w4,w2,w3,w0],[6,8,11,15,51,52,53,54]),([w1,w4,w2,w12,w3,w109,w0],[1,4,10,12,15,16,22,24,32,50,53])]
noncomputable def s10_G6x4:=[([w1,w4,w422,w3,w0],[1,3,5,9,10,11,14,15,16,50,51]),([w246,w1,w4,w3,w0],[1,3,9,10,12,15,16,32,50,51,0]),([w34,w1,w4,w2,w159,w3,w0],[2,8,11,13,14,22,24,51,53,56]),([w1,w4,w2,w13,w0],[2,5,8,9,10,11,12,15,16,26,35,50,51,52,53,0]),([w177,w1,w4,w2,w3,w0],[8,12,32,41,50,51,52,53,55,0]),([w84,w1,w4,w2,w3,w0],[2,8,9,10,11,12,14,15,16,17,20,24,26,32,50,52,53,56,0]),([w231,w1,w4,w3,w0],[1,3,9,10,12,15,16,32,50,51,0]),([w232,w1,w4,w2,w3,w0],[2,8,12,22,23,24,32,50,52,53]),([w1,w4,w186,w2,w3,w0],[1,5,8,10,11,23,50,51,52,55]),([w1,w4,w157,w2,w3,w0],[4,9,11,15,16,20,22,23,26,32,50,52,53,54,56,0])]
noncomputable def s10_G6x5:=[([w76,w149,w1,w4,w2,w3,w0],[4,5,6,8,9,10,11,15,51,52,53,54]),([w148,w1,w4,w2,w12,w0],[5,6,8,11,15,22,23,33,50,51,53,55,0]),([w130,w1,w4,w2,w3,w0],[8,10,12,14,15,26,33,34,50,51,53,55]),([w34,w1,w4,w2,w12,w3],[8,12,15,22,24,31,35,50,51,53,55]),([w1,w4,w2,w192,w3,w0],[1,8,11,15,23,51,52,54]),([w67,w1,w4,w2,w12,w3],[1,2,3,5,12,15,16,22,24,32,50,51,55]),([w83,w1,w4,w2,w6,w0],[1,5,10,11,12,23,50,51,52,0])]
noncomputable def s10_G6x6:=[([w1,w4,w158,w3,w0],[1,3,5,6,8,9,10,11,12,15,16,50,52,53,0]),([w379,w1,w4,w3,w0],[3,4,5,6,9,10,11,15,16,50,51]),([w375,w1,w2,w3,w0],[3,4,5,6,9,10,11,15,16,50,51]),([w384,w4,w2,w3,w0],[1,5,8,9,10,11,15,16,23,31,50,51,52]),([w1,w4,w2,w12,w3,w15],[2,4,9,11,12,15,16,18,22,24,32,50,54,55,0]),([w29,w1,w4,w2,w12,w3],[1,2,8,12,17,18,24,32,50,53,55,0]),([w27,w29,w1,w4,w2,w3],[1,2,8,9,11,12,18,24,26,32,50,53,0])]
noncomputable def s10_G6x7:=[([w1,w4,w425,w2,w0],[1,3,5,9,10,11,14,15,16,50,51]),([w34,w1,w4,w190,w2,w3,w0],[11,14,15,16,21,22,24,50,53,56]),([w1,w4,w2,w13,w3,w0],[5,8,10,12,31,35,50,51,53]),([w392,w4,w2,w3,w0],[1,2,8,10,11,16,18,22,24,32,50,51]),([w1,w37,w4,w134,w2,w0],[3,7,10,15,31,43,44,50,51,53,0]),([w1,w4,w2,w162,w3,w0],[5,8,10,11,12,35,44,50,51,52,53,54,0]),([w242,w4,w2,w3,w0],[1,2,5,8,11,14,16,50,51,55]),([w1,w4,w2,w12,w3,w89],[1,3,11,12,15,16,18,20,22,24,32,51,55,0])]
noncomputable def s10_G6x8:=[([w29,w78,w1,w4,w2,w3,w0],[5,11,15,18,23,26,50,52,54,0]),([w113,w1,w4,w2,w3,w0],[4,8,9,11,15,17,22,23,26,32,52,54,0]),([w216,w1,w4,w2,w12,w3,w0],[2,9,10,12,15,16,22,24,32,50,51,53])]
noncomputable def s10_G6x9:=[([w78,w34,w4,w2,w3,w0],[1,4,8,11,15,22,23,26,27,29,50,51,52,54,55,56]),([w1,w4,w2,w68,w3,w0],[1,8,12,24,32,50,51,53,55]),([w99,w1,w4,w2,w6,w3,w0],[5,10,12,17,23,26,50,51,52,0]),([w1,w4,w262,w2,w3,w0],[1,11,15,16,35,51,53,54]),([w1,w4,w2,w60,w3,w0],[1,12,15,22,24,32,50,51,52,53,55,0]),([w1,w4,w2,w87,w3,w0],[1,8,12,15,24,32,50,51,52,53,55]),([w1,w4,w2,w3,w109,w0],[2,5,10,11,15,16,22,35,44,50,52,55])]
noncomputable def s10_G6x10:=[([w1,w4,w189,w2,w3],[1,3,6,10,11,15,16,21,22,50,51]),([w314,w1,w4,w2,w3],[1,2,5,11,14,15,16,50,51,55]),([w243,w1,w4,w2,w3,w0],[1,4,6,11,15,16,51,53,54]),([w34,w1,w4,w2,w6,w3,w0],[1,4,5,10,11,15,23,31,50,51,52,53,55,56,0]),([w67,w1,w4,w2,w6,w3,w0],[1,5,8,11,13,23,31,50,51,52,54,0]),([w29,w245,w1,w4,w2,w3,w0],[9,11,15,16,23,24,32,50,52,53]),([w351,w1,w2,w3,w0],[1,3,9,10,11,24,27,32,50,51])]
noncomputable def s10_G6x11:=[([w1,w4,w2,w158,w3,w0],[1,2,3,4,5,6,7,8,9,10,11,12,50,51,52,53,54]),([w380,w1,w4,w2,w3,w0],[1,5,6,8,9,10,11,15,17,18,50,51,52,53]),([w1,w4,w2,w13,w6,w3,w0],[5,12,15,17,35,50,51,52,0]),([w69,w1,w4,w2,w6,w3,w0],[4,8,11,12,23,24,32,51,52,53,54,0]),([w1,w4,w2,w12,w3,w119,w0],[1,3,5,8,12,22,23,24,32,51,53])]
noncomputable def s10_G6x12:=[([w114,w78,w4,w2,w3,w0],[1,11,15,21,23,50,51,52]),([w26,w1,w2,w6,w3,w0],[1,2,9,11,12,17,20,27,32,50,54,0]),([w1,w4,w2,w433,w3,w0],[1,2,8,10,11,17,23,24,32,50,52,53,54]),([w1,w4,w2,w96,w3,w0],[5,8,11,12,23,35,43,50,51,52,53,54,0]),([w1,w4,w2,w441,w3,w0],[5,11,12,15,23,35,50,51,52,53,0]),([w1,w4,w2,w193,w3,w0],[1,8,11,15,23,51,52,54])]
noncomputable def s10_G6x13:=[([w1,w4,w2,w159,w3,w0],[1,6,8,9,10,11,13,15,24,29,51,52,55]),([w1,w4,w2,w13,w6,w0],[5,8,10,11,12,15,23,26,27,35,39,50,51,52,53,0]),([w70,w4,w2,w3,w0],[2,4,8,10,11,20,22,23,24,27,51,52,55,56,0])]
noncomputable def s10_G6x14:=[([w1,w4,w2,w271,w3,w0],[8,10,11,13,14,22,24,27,50,51,53])]
noncomputable def s10_G6x15:=[([w1,w4,w189,w2,w3,w0],[3,6,10,11,15,21,22,50,51,53]),([w1,w394,w4,w2,w3,w0],[1,5,10,11,14,15,22,24,50,51,53]),([w1,w253,w4,w2,w3,w0],[1,6,8,11,24,50,51,53,54]),([w1,w4,w2,w55,w3,w0],[2,8,10,11,12,13,15,23,34,40,51,52,53,54,56,0]),([w238,w1,w4,w2,w3,w0],[1,8,9,11,15,17,18,23,32,50,51,52,53]),([w1,w4,w2,w86,w3,w0],[2,5,8,10,11,14,17,20,24,26,35,51,52,53,54,56,0]),([w227,w1,w4,w2,w3,w0],[1,11,15,16,35,51,53,54]),([w27,w76,w1,w4,w2,w3],[1,8,11,12,15,18,20,27,34,35,51,53,54])]
noncomputable def s10_G6x16:=[([w1,w37,w2,w6,w3,w0],[1,3,8,9,10,12,15,23,27,31,32,50,51,54,0]),([w27,w1,w4,w2,w6,w3,w0],[1,5,8,10,11,12,15,23,27,35,50,51,52,53,54,0]),([w1,w4,w2,w6,w3,w0],[5,10,11,12,23,35,50,51,52,53,54,0]),([w1,w4,w2,w431,w3,w0],[4,7,8,12,23,50,52,54]),([w144,w1,w4,w2,w3,w0],[2,3,4,11,20,23,24,26,27,32,48,50,52,53,55,56,0])]
noncomputable def s10_G6x17:=[([w176,w1,w4,w2,w3,w0],[3,5,8,11,12,14,50,51,52,53,54,56,0]),([w353,w1,w4,w2,w3,w0],[2,5,11,15,22,23,24,50,51,52,53,56]),([w99,w1,w4,w2,w3,w0],[1,3,9,11,14,15,18,27,50,51,53,54,56]),([w1,w4,w2,w6,w12,w3,w0],[1,8,10,11,12,15,27,32,50,51,52,53,55,0]),([w16,w1,w4,w2,w3,w0],[3,8,11,14,17,22,24,27,50,51,52,55,56]),([w245,w1,w4,w2,w3,w0],[2,8,9,11,14,15,16,17,50,51,52,56])]
noncomputable def s10_G6x18:=[([w1,w4,w107,w2,w3,w0],[1,5,10,11,12,15,23,50,51,52,53,54,0]),([w1,w107,w2,w3,w0],[1,3,5,11,12,14,15,18,27,50,51,52,54,0]),([w1,w4,w190,w2,w3,w0],[2,4,11,15,16,21,23,50,52,0]),([w1,w4,w258,w2,w3,w0],[1,5,11,23,24,27,50,52,55]),([w44,w1,w2,w6,w3,w0],[1,2,8,9,10,11,12,23,32,50,51,52])]
noncomputable def s10_G6x19:=[([w63,w34,w4,w2,w3,w0],[8,11,13,15,16,22,23,24,31,50,51,54,0]),([w372,w1,w4,w2,w3,w0],[8,11,15,35,50,51,52,53,54]),([w66,w1,w2,w3,w0,w15],[2,4,6,9,10,11,15,16,17,22,24,50,52,54,0]),([w29,w1,w4,w2,w3,w0],[9,11,15,23,24,32,50,52,53]),([w1,w4,w2,w135,w3,w0],[5,10,11,12,15,16,23,35,50,51,52,53,54,0]),([w1,w2,w135,w3,w0],[1,2,9,11,12,15,32,34,51,52,53,54,0])]
noncomputable def s10_G6x20:=[([w149,w1,w4,w2,w3,w0,w89],[3,4,5,8,9,10,11,14,16,18,20,50,51,52,54,56,0]),([w1,w252,w4,w2,w3,w0],[5,9,11,14,15,50,51,53]),([w34,w1,w4,w2,w3,w0],[8,11,14,22,24,50,51,53,55,56]),([w1,w37,w4,w2,w3,w0,w89],[2,9,15,18,20,23,24,32,51,52,53,0]),([w70,w1,w4,w2,w3,w0],[2,11,14,20,22,23,24,27,50,51,52,55,56]),([w76,w1,w4,w2,w12,w3],[1,9,12,18,20,27,32,34,51,53,55,0]),([w1,w4,w2,w3,w119,w0],[5,8,9,11,15,23,24,35,46,51,52,55])]
noncomputable def s10_D6:=(BN (BN (BN (BN (BN (BL s10_G6x0) (BN (BL s10_G6x1) (BL s10_G6x2))) (BN (BN (BL s10_G6x3) (BL s10_G6x4)) (BL s10_G6x5))) (BL s10_G6x6)) (BN (BN (BL s10_G6x7) (BN (BL s10_G6x8) (BL s10_G6x9))) (BL s10_G6x10))) (BN (BN (BL s10_G6x11) (BN (BN (BL s10_G6x12) (BL s10_G6x13)) (BN (BL s10_G6x14) (BL s10_G6x15)))) (BN (BN (BN (BL s10_G6x16) (BL s10_G6x17)) (BN (BL s10_G6x18) (BL s10_G6x19))) (BL s10_G6x20))))
set_option maxHeartbeats 0 in theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x1 : K true s10_T s10_t 5 s10_D5 s10_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x2 : K true s10_T s10_t 5 s10_D5 s10_G6x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x3 : K true s10_T s10_t 5 s10_D5 s10_G6x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x4 : K true s10_T s10_t 5 s10_D5 s10_G6x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x5 : K true s10_T s10_t 5 s10_D5 s10_G6x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x6 : K true s10_T s10_t 5 s10_D5 s10_G6x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x7 : K true s10_T s10_t 5 s10_D5 s10_G6x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x8 : K true s10_T s10_t 5 s10_D5 s10_G6x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x9 : K true s10_T s10_t 5 s10_D5 s10_G6x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x10 : K true s10_T s10_t 5 s10_D5 s10_G6x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x11 : K true s10_T s10_t 5 s10_D5 s10_G6x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x12 : K true s10_T s10_t 5 s10_D5 s10_G6x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x13 : K true s10_T s10_t 5 s10_D5 s10_G6x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x14 : K true s10_T s10_t 5 s10_D5 s10_G6x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x15 : K true s10_T s10_t 5 s10_D5 s10_G6x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x16 : K true s10_T s10_t 5 s10_D5 s10_G6x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x17 : K true s10_T s10_t 5 s10_D5 s10_G6x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x18 : K true s10_T s10_t 5 s10_D5 s10_G6x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x19 : K true s10_T s10_t 5 s10_D5 s10_G6x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C6x20 : K true s10_T s10_t 5 s10_D5 s10_G6x20 = true := by decide +kernel
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LN (LN (LN (LN (LN (LL s10_B s10_W s10_I5 s10_C6x0) (LN (LL s10_B s10_W s10_I5 s10_C6x1) (LL s10_B s10_W s10_I5 s10_C6x2))) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x3) (LL s10_B s10_W s10_I5 s10_C6x4)) (LL s10_B s10_W s10_I5 s10_C6x5))) (LL s10_B s10_W s10_I5 s10_C6x6)) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x7) (LN (LL s10_B s10_W s10_I5 s10_C6x8) (LL s10_B s10_W s10_I5 s10_C6x9))) (LL s10_B s10_W s10_I5 s10_C6x10))) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x11) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x12) (LL s10_B s10_W s10_I5 s10_C6x13)) (LN (LL s10_B s10_W s10_I5 s10_C6x14) (LL s10_B s10_W s10_I5 s10_C6x15)))) (LN (LN (LN (LL s10_B s10_W s10_I5 s10_C6x16) (LL s10_B s10_W s10_I5 s10_C6x17)) (LN (LL s10_B s10_W s10_I5 s10_C6x18) (LL s10_B s10_W s10_I5 s10_C6x19))) (LL s10_B s10_W s10_I5 s10_C6x20))))
noncomputable def s10_G7x0:=[([w149,w1,w4,w2,w3,w0],[1,2,3,4,5,8,9,11,14,15,16,17,19,20,50,51,55,0]),([w1,w4,w265,w2,w3,w0],[1,2,3,4,10,11,14,15,16,17,19,21,22,50,51,55,57,0]),([w114,w1,w4,w2,w3,w0],[1,4,8,9,10,11,14,15,16,17,21,23,25,50,51,52,55,57,0]),([w373,w1,w4,w2,w3,w0],[1,2,3,4,5,10,11,15,16,18,22,23,25,26,50,51,55,0]),([w248,w1,w4,w2,w3,w0],[1,3,5,9,10,11,14,15,16,31,50,51,55,57,0]),([w1,w37,w4,w2,w3,w0],[1,9,10,12,15,18,23,26,32,50,51,53,55,57,0]),([w1,w4,w134,w2,w3,w0],[1,8,9,10,11,12,15,31,32,35,43,50,51,53,54,55,0]),([w27,w1,w4,w2,w3,w0],[1,2,5,8,10,11,12,23,27,34,35,50,51,55,57,0])]
noncomputable def s10_G7x1:=[([w1,w4,w2,w95,w3,w0],[1,3,5,6,8,9,10,11,13,15,16,24,26,28,50,51,55,0]),([w148,w1,w4,w2,w3,w0],[1,5,8,9,10,12,14,15,16,31,50,51,55,57,0]),([w44,w1,w4,w2,w3,w0],[1,9,10,11,12,15,18,23,32,50,51,52,53,55,57,0]),([w226,w1,w4,w2,w3,w0],[1,2,9,10,11,12,15,16,23,32,50,51,52,55,57,0]),([w210,w1,w4,w2,w3,w0],[1,8,10,11,12,15,16,17,18,23,24,32,49,50,51,55,0]),([w76,w1,w4,w2,w3,w0],[3,4,8,11,14,16,20,22,23,27,31,32,34,49,50,51,52,53,54,55,0])]
noncomputable def s10_G7x2:=[([w63,w1,w4,w2,w3,w0],[1,5,8,9,10,11,14,15,16,24,26,30,31,50,51,55,0]),([w1,w4,w2,w3,w0,w292],[1,3,11,14,26,27,36,50,51,55]),([w241,w1,w4,w2,w3,w0],[1,2,6,9,10,11,15,16,26,37,50,51,55,0]),([w1,w151,w4,w2,w3,w0],[1,2,8,9,10,11,15,16,18,24,32,39,50,51,55,0]),([w66,w1,w4,w2,w3,w0],[1,5,8,10,11,15,16,18,23,24,26,42,50,51,52,55,0]),([w1,w32,w4,w2,w3,w0],[1,2,5,8,10,11,12,15,17,20,21,23,40,50,51,53,55,0]),([w26,w1,w4,w2,w3,w0],[1,2,9,10,11,12,17,20,22,27,32,45,50,51,55,0]),([w1,w4,w2,w12,w3,w0],[1,5,8,9,11,12,15,16,22,24,32,50,51,53,55,57,0])]
noncomputable def s10_G7x3:=[([w1,w4,w2,w3,w0,w15],[2,4,9,11,14,16,22,23,26,27,32,40,50,51,52,54,55,57,0]),([w1,w4,w268,w2,w3,w0],[1,5,8,10,11,12,13,16,17,18,23,27,47,50,51,53,55,0])]
noncomputable def s10_G7x4:=[([w78,w1,w4,w2,w3,w0],[1,5,8,9,10,11,15,18,23,26,27,28,50,51,54,55,0]),([w179,w1,w4,w2,w3,w0],[1,3,5,8,9,10,11,13,14,15,18,23,27,30,50,51,52,55,0]),([w34,w1,w4,w2,w3,w0],[1,4,8,10,11,15,22,23,24,26,31,35,36,50,51,53,55,0]),([w67,w1,w4,w2,w3,w0],[1,2,5,8,11,14,16,21,23,27,31,32,37,50,51,55,57,0]),([w1,w4,w2,w6,w3,w0],[1,5,8,10,11,12,15,23,27,31,35,39,50,51,52,55,57,0]),([w230,w1,w4,w2,w3,w0],[1,2,4,5,8,10,11,15,17,20,23,27,42,50,51,52,54,55,0]),([w29,w1,w4,w2,w3,w0],[2,5,8,10,11,15,16,23,24,26,35,45,50,51,52,53,55,0]),([w1,w4,w2,w3,w0,w89],[1,3,8,10,11,15,16,20,23,24,31,32,47,50,51,52,55,57,0])]
noncomputable def s10_D7:=(BN (BN (BN (BN (BL s10_G7x0) (BL s10_G7x1)) (BL [])) (BL s10_G7x2)) (BN (BL s10_G7x3) (BL s10_G7x4)))
set_option maxHeartbeats 0 in theorem s10_C7x0 : K true s10_T s10_t 6 s10_D6 s10_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C7x1 : K true s10_T s10_t 6 s10_D6 s10_G7x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C7x2 : K true s10_T s10_t 6 s10_D6 s10_G7x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C7x3 : K true s10_T s10_t 6 s10_D6 s10_G7x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C7x4 : K true s10_T s10_t 6 s10_D6 s10_G7x4 = true := by decide +kernel
theorem s10_I7 : LevelNT true s10_T 7 s10_D7 := (LN (LN (LN (LN (LL s10_B s10_W s10_I6 s10_C7x0) (LL s10_B s10_W s10_I6 s10_C7x1)) levelEmpty) (LL s10_B s10_W s10_I6 s10_C7x2)) (LN (LL s10_B s10_W s10_I6 s10_C7x3) (LL s10_B s10_W s10_I6 s10_C7x4)))
noncomputable def s10_G8x0:=[([w1,w4,w2,w3,w0],[1,2,3,4,5,8,9,11,12,14,15,16,20,23,26,27,57,0])]
noncomputable def s10_D8:=(BL s10_G8x0)
set_option maxHeartbeats 0 in theorem s10_C8x0 : K true s10_T s10_t 7 s10_D7 s10_G8x0 = true := by decide +kernel
theorem s10_I8 : LevelNT true s10_T 8 s10_D8 := (LL s10_B s10_W s10_I7 s10_C8x0)
theorem s10_L : LowN true s10_R s10_T 9 := lowSearchT s10_B s10_I8 48 (rfl)
def s11_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  intro s hs; cases hs
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,9,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RL (6,4)) (RL (9,5))) (RL (6,2))) (RN (RL (3,2)) (RL (9,0)))) (RN (RN (RL (3,1)) (RL (9,1))) (RN (RL (9,12)) (RL (6,12))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0:=[([w1,w4,w2,w3],[1,2,3,4,5,6,7,8,9])]
noncomputable def s11_D3:=(BL s11_G3x0)
set_option maxHeartbeats 0 in theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := by decide +kernel
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchT s11_B s11_I3 5 (rfl)
def s12_T : Nat := 0xeac8f0f0eac8f0f0eac8f0f0eac8f0f0
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,17,25),(4,3,19)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x22222222222222222222222222222222,3,[3,2,4]),(0xffff0000ffff0000ffff0000ffff0000,4,[0,1,2,3])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s12_B s5_B s5_L rfl,mkSlice (w:=16) s12_B s11_B s11_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s12_t : Tabs := (2,15,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RL (25,24)) (RL (30,28))) (RN (RL (4,0)) (RL (29,21)))) (RN (RN (RL (19,18)) (RL (25,17))) (RN (RL (5,1)) (RL (25,9))))) (RN (RN (RN (RL (22,20)) (RL (19,1))) (RN (RL (29,28)) (RL (19,3)))) (RN (RN (RL (19,17)) (RL (12,8))) (RL (4,20))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D4 : BTree StP := BL []
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := levelEmpty
noncomputable def s12_G5x0:=[([w1,w4,w2,w3,w0],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17])]
noncomputable def s12_D5:=(BL s12_G5x0)
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := by decide +kernel
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LL s12_B s12_W s12_I4 s12_C5x0)
theorem s12_L : LowN true s12_R s12_T 6 := lowSearchT s12_B s12_I5 48 (rfl)
def s13_T : Nat := 0x88fa880088fa880088fa880088fa88
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,9,25)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3,[1,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,3,[0,3,4]),(0xffff0000ffff0000ffff0000ffff,4,[0,3,2,1])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s13_B s2_B s2_L rfl,mkSlice (w:=6) s13_B s2_B s2_L rfl,mkSlice (w:=0) s13_B s11_B s11_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s13_t : Tabs := (3,18,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RL (9,8)) (RL (3,27))) (RL (9,1))) (RN (RL (19,18)) (RL (12,6)))) (RN (RN (RL (3,6)) (RL (19,1))) (RN (RL (12,8)) (RL (19,17))))) (RN (RN (RN (RN (RL (3,2)) (RL (3,31))) (RL (3,17))) (RN (RL (14,10)) (RL (3,5)))) (RN (RN (RL (7,2)) (RL (9,25))) (RN (RL (3,1)) (RL (3,25)))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0:=[([w27,w17,w1,w2],[1,2,3,6,8,9,13,14,20])]
noncomputable def s13_D3:=(BL s13_G3x0)
set_option maxHeartbeats 0 in theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := by decide +kernel
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
noncomputable def s13_G4x0:=[([w17,w1,w2,w3,w0],[1,5,6,8,9,10,11,12,20,0]),([w27,w1,w4,w2,w3],[1,2,3,6,7,8,9,12,16,17,18,20,0])]
noncomputable def s13_D4:=(BL s13_G4x0)
set_option maxHeartbeats 0 in theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := by decide +kernel
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
noncomputable def s13_G5x0:=[([w1,w4,w2,w3,w0],[1,2,3,4,5,6,7,8,9,12,15,17,19,20,21,0])]
noncomputable def s13_D5:=(BL s13_G5x0)
set_option maxHeartbeats 0 in theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := by decide +kernel
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_C5x0)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 48 (rfl)
def stop_T : Nat := 0x33223380a0a0ff8033223380a0a0ff80
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,5,21),(5,10,42)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[2,3,4,5,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[0,3,4,5,1]),(0xaa00aa00aa00aa00aa00aa00aa00aa,6,[2,4,5,1]),(0x2020202020202020202020202020202,3,[5,3,4]),(0x8888000088880000888800008888,3,[2,3,5]),(0xa000a00000000000a000a000000000,3,[1,4]),(0xaa000000aa000000aa000000aa000000,3,[2,5,1]),(0x33330000333300003333000033330000,4,[0,5,3,2]),(0x33333333333333333333333333333333,6,[0,5,3,2,4]),(0x222222220000000022222222,3,[2,3,4]),(0xffff0000ffff0000ffff0000ffff0000,6,[0,2,3,5,1]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[3,5,4,1]),(0xf0f0f0f000000000f0f0f0f000000000,6,[0,3,4,1]),(0xa0a0000000000000a0a000000000,3,[1,3]),(0x88888888888888888888888888888888,5,[2,3,4,5]),(0xaa000000aa000000aa000000aa0000,3,[2,5,1]),(0x5050505050505050505050505050505,4,[3,5,4,1]),(0x303030300000000030303030,3,[0,3,4]),(0xc0c00000c0c00000c0c00000c0c0,3,[0,3,5]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,5,[0,3,4,5]),(0xf0000000f0000000f0000000f0000000,3,[0,5,1])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) stop_B s7_B s7_L rfl,mkSlice (w:=4) stop_B s10_B s10_L rfl,mkSlice (w:=1) stop_B s3_B s3_L rfl,mkSlice (w:=1) stop_B s5_B s5_L rfl,mkSlice (w:=3) stop_B s2_B s2_L rfl,mkSlice (w:=37) stop_B s1_B s1_L rfl,mkSlice (w:=25) stop_B s2_B s2_L rfl,mkSlice (w:=16) stop_B s11_B s11_L rfl,mkSlice (w:=0) stop_B s12_B s12_L rfl,mkSlice (w:=1) stop_B s5_B s5_L rfl,mkSlice (w:=16) stop_B s13_B s13_L rfl,mkSlice (w:=1) stop_B s6_B s6_L rfl,mkSlice (w:=36) stop_B s9_B s9_L rfl,mkSlice (w:=37) stop_B s1_B s1_L rfl,mkSlice (w:=3) stop_B s4_B s4_L rfl,mkSlice (w:=17) stop_B s2_B s2_L rfl,mkSlice (w:=0) stop_B s8_B s8_L rfl,mkSlice (w:=4) stop_B s5_B s5_L rfl,mkSlice (w:=6) stop_B s2_B s2_L rfl,mkSlice (w:=6) stop_B s4_B s4_L rfl,mkSlice (w:=28) stop_B s2_B s2_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(3,2,4)]))) (RN (RL (1,[(1,1,4),(0,3,5)])) (RL (1,[(3,1,3),(1,1,2),(0,3,6)])))) (RN (RN (RL (1,[(3,1,4),(1,1,4)])) (RL (0,[(2,3,4),(2,0,5),(1,1,2)]))) (RN (RL (1,[(3,1,4),(1,1,2),(3,4,6)])) (RL (0,[(2,2,3),(2,4,5)]))))) (RN (RN (RN (RL (10,[])) (RL (0,[(0,3,4),(1,2,5)]))) (RN (RL (0,[(3,2,4),(3,1,5)])) (RL (0,[(3,1,3)])))) (RN (RN (RL (0,[(1,1,4),(0,3,5),(1,1,2)])) (RL (1,[(1,1,2),(0,4,5)]))) (RL (0,[(1,2,4),(0,0,5)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (1,[(3,2,4),(0,3,4)]))) (RN (RL (16,[])) (RL (1,[(2,1,2)])))) (RN (RN (RL (1,[(1,1,4),(0,3,4),(0,2,3)])) (RL (0,[(2,3,4),(1,2,5)]))) (RL (1,[(0,2,4)])))) (RN (RN (RN (RL (1,[(0,1,4),(1,2,4)])) (RL (0,[(0,3,4),(0,2,3)]))) (RN (RL (17,[])) (RL (0,[(0,2,3),(2,4,5)])))) (RN (RN (RL (2,[(0,1,3)])) (RL (0,[(1,1,2),(3,4,5),(3,3,5)]))) (RL (1,[(1,2,4),(3,1,5)])))))) (RN (RN (RN (RN (RN (RL (0,[(3,1,4)])) (RL (0,[(3,2,4),(2,3,5)]))) (RN (RL (1,[(3,2,3),(1,1,4)])) (RL (0,[(1,1,2),(3,3,5)])))) (RN (RN (RL (0,[(0,3,4),(1,1,4),(1,1,2)])) (RL (1,[(2,3,4),(1,1,5),(3,2,6),(2,0,7)]))) (RL (1,[(1,1,2),(2,1,4)])))) (RN (RN (RN (RL (12,[])) (RL (1,[(0,3,4),(1,1,2)]))) (RN (RL (1,[(3,1,4),(2,2,5)])) (RL (1,[(3,1,3)])))) (RN (RN (RL (1,[(3,1,2),(1,1,4)])) (RL (1,[(1,1,2),(3,4,5)]))) (RL (1,[(0,3,4),(1,2,4)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (1,[(2,2,4),(1,1,5)]))) (RN (RL (0,[(0,3,4),(3,1,4),(1,2,6)])) (RL (1,[(0,1,3)])))) (RN (RN (RL (0,[(0,2,4),(1,1,5)])) (RL (0,[(3,1,2)]))) (RL (1,[(1,2,4),(0,0,5),(0,3,4)])))) (RN (RN (RN (RL (0,[(3,1,4),(2,3,4)])) (RL (0,[(1,3,4)]))) (RN (RL (0,[(3,1,4),(0,3,4)])) (RL (0,[(1,2,3)])))) (RN (RN (RL (1,[(1,2,4),(1,1,5),(0,3,6)])) (RL (1,[(0,1,3),(1,1,2),(0,3,6)]))) (RL (1,[(1,2,4),(0,3,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(0,1,4)])) (RL (1,[(3,2,4),(1,1,5)]))) (RN (RL (0,[(2,3,4),(1,1,5)])) (RL (1,[(1,1,2),(0,3,5)])))) (RN (RN (RL (1,[(0,3,4),(1,1,4)])) (RL (1,[(2,3,4),(1,2,5),(1,1,6)]))) (RN (RL (1,[(2,1,4)])) (RL (1,[(3,2,3)]))))) (RN (RN (RN (RL (2,[(0,1,2)])) (RL (0,[(2,3,4)]))) (RN (RL (0,[(3,2,4),(3,1,5),(2,3,6)])) (RL (0,[(1,1,3)])))) (RN (RN (RL (1,[(1,1,2),(3,3,5),(1,1,4)])) (RL (1,[(1,1,2),(0,4,5),(3,3,5)]))) (RL (1,[(2,3,4),(1,2,4),(0,0,6)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (1,[(2,2,4)]))) (RN (RL (1,[(3,1,4),(1,2,5),(0,0,6),(0,3,4)])) (RL (1,[(3,1,2)])))) (RN (RN (RL (10,[(2,3,4)])) (RL (1,[(1,1,2),(2,3,4),(2,5,6)]))) (RL (1,[(0,2,4),(2,1,5)])))) (RN (RN (RN (RL (1,[(0,1,4),(1,2,4),(0,3,6)])) (RL (2,[(0,1,2),(2,0,4)]))) (RN (RL (1,[(3,1,4),(1,2,4)])) (RL (1,[(0,2,3),(1,1,5)])))) (RN (RN (RL (1,[(1,2,4),(1,1,5)])) (RL (1,[(0,1,3),(1,1,2)]))) (RL (1,[(3,1,3),(1,2,4)])))))) (RN (RN (RN (RN (RN (RL (1,[(0,1,4),(1,2,5)])) (RL (1,[(3,2,4),(2,3,5),(1,1,6)]))) (RN (RL (1,[(3,1,4),(1,2,5)])) (RL (0,[(3,2,3),(3,1,5)])))) (RN (RN (RL (0,[(1,2,4),(3,1,5),(0,3,4)])) (RL (1,[(2,3,4),(1,2,5)]))) (RL (0,[(0,2,4)])))) (RN (RN (RN (RL (14,[])) (RL (1,[(1,1,2),(0,3,4),(2,5,6)]))) (RN (RL (0,[(3,1,4),(2,3,5)])) (RL (1,[(0,2,3)])))) (RN (RN (RL (0,[(0,3,4),(1,1,5)])) (RL (0,[(1,1,2),(3,4,5),(0,3,5)]))) (RL (19,[]))))) (RN (RN (RN (RN (RL (0,[(2,2,4)])) (RL (1,[(0,3,4)]))) (RN (RL (0,[(2,3,4),(3,1,4),(1,2,6)])) (RL (1,[(0,1,3),(1,2,5),(3,4,6)])))) (RN (RN (RL (1,[(1,1,4),(1,1,2),(0,3,6),(2,5,7)])) (RL (1,[(1,1,2)]))) (RL (18,[])))) (RN (RN (RN (RL (0,[(1,1,4)])) (RL (1,[(2,3,4)]))) (RN (RL (1,[(3,1,4),(2,3,4)])) (RL (0,[(2,2,3)])))) (RN (RN (RL (0,[(1,1,4),(3,2,5)])) (RL (0,[(0,2,3),(1,1,5)]))) (RL (1,[(1,2,4),(0,3,5),(2,1,6)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(0,3,4),(3,2,4),(1,1,6)]))) (RN (RL (0,[(1,1,4),(0,3,5)])) (RL (0,[(1,1,2),(0,3,5)])))) (RN (RN (RL (1,[(0,2,4),(1,1,4)])) (RL (1,[(2,3,4),(1,1,5)]))) (RN (RL (1,[(3,1,4),(3,1,2)])) (RL (0,[(2,2,3),(1,1,5)]))))) (RN (RN (RN (RL (11,[])) (RL (1,[(0,3,4),(1,2,5)]))) (RN (RL (1,[(3,2,4),(3,1,5),(2,3,6)])) (RL (1,[(0,1,3),(0,2,3)])))) (RN (RN (RL (1,[(1,1,4),(0,3,5),(1,1,2)])) (RL (0,[(1,1,2),(0,4,5),(3,3,5)]))) (RL (0,[(0,3,4),(1,2,4)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (1,[(3,2,4),(2,3,4)]))) (RN (RL (0,[(3,1,4),(1,2,5)])) (RL (0,[(3,1,2),(2,4,5)])))) (RN (RN (RL (1,[(1,1,4),(2,3,4)])) (RL (1,[(2,3,4),(1,1,2)]))) (RL (1,[(0,2,4),(1,1,5)])))) (RN (RN (RN (RL (2,[(1,1,3)])) (RL (1,[(0,3,4),(0,2,3)]))) (RN (RL (1,[(3,1,4),(2,3,5),(1,2,6)])) (RL (0,[(0,2,3),(2,0,5)])))) (RN (RN (RL (1,[(1,2,4),(1,1,5),(0,0,6)])) (RL (1,[(1,1,2),(3,4,5),(3,3,5)]))) (RL (1,[(0,1,3),(1,2,4)])))))) (RN (RN (RN (RN (RN (RL (1,[(0,1,4)])) (RL (1,[(3,2,4),(2,3,5)]))) (RN (RL (1,[(3,1,4)])) (RL (1,[(1,1,2),(3,3,5)])))) (RN (RN (RL (15,[])) (RL (1,[(2,3,4),(1,1,5),(3,2,6)]))) (RL (1,[(2,1,4),(1,1,2),(0,3,6)])))) (RN (RN (RN (RL (13,[])) (RL (0,[(1,1,2),(0,3,4),(2,5,6)]))) (RN (RL (0,[(0,3,4),(3,1,5)])) (RL (0,[(0,2,3)])))) (RN (RN (RL (0,[(3,2,4),(1,1,5)])) (RL (2,[(2,1,3),(0,1,2)]))) (RL (0,[(0,3,4),(1,2,4),(0,0,6)]))))) (RN (RN (RN (RN (RL (0,[(1,2,4)])) (RL (0,[(0,3,4)]))) (RN (RL (1,[(2,3,4),(3,1,4),(1,2,6)])) (RL (1,[(0,1,3),(1,2,5)])))) (RN (RN (RL (1,[(1,1,4),(1,1,2),(0,3,6)])) (RL (0,[(1,1,2)]))) (RL (1,[(1,2,4),(0,0,5)])))) (RN (RN (RN (RL (10,[(2,1,3)])) (RL (0,[(3,3,4)]))) (RN (RL (1,[(3,1,4),(0,3,4)])) (RL (0,[(1,2,3),(0,4,5)])))) (RN (RN (RL (1,[(1,1,4),(3,2,5)])) (RL (0,[(1,1,2),(0,3,5),(2,0,6)]))) (RL (1,[(1,2,4),(0,3,5),(1,1,6)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,3,4),(3,2,5)]))) (RN (RL (1,[(1,1,4),(0,2,3)])) (RL (20,[])))) (RN (RN (RL (0,[(0,3,4),(1,1,4)])) (RL (0,[(1,1,2),(2,3,4),(2,5,6)]))) (RL (1,[(0,2,4),(2,1,4)])))) (RN (RN (RN (RL (1,[(0,1,4),(1,2,5),(0,3,6)])) (RL (0,[(0,3,4),(1,1,2)]))) (RN (RL (1,[(3,2,4),(3,1,5)])) (RL (0,[(1,1,3),(0,4,5)])))) (RN (RN (RL (1,[(1,1,4),(2,1,2)])) (RL (0,[(1,1,2),(3,4,5)]))) (RL (1,[(1,2,4)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (2,[(2,1,3)]))) (RN (RL (1,[(2,3,4),(3,1,4),(1,2,6),(0,0,7)])) (RL (1,[(0,1,3),(2,0,5)])))) (RN (RN (RL (1,[(1,1,4),(1,1,2)])) (RL (1,[(0,1,2)]))) (RL (0,[(3,2,4),(2,3,4)])))) (RN (RN (RN (RL (1,[(0,1,4),(2,2,4)])) (RL (0,[(0,3,4),(2,2,3)]))) (RN (RL (1,[(3,1,4),(2,2,4)])) (RL (0,[(3,2,3)])))) (RN (RN (RL (0,[(1,2,4),(3,1,5)])) (RL (0,[(3,1,3),(1,1,2)]))) (RL (0,[(1,2,4),(0,3,5)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(3,2,4),(0,3,4)]))) (RN (RL (1,[(3,1,4),(1,2,5),(0,0,6)])) (RL (1,[(2,1,2),(2,0,5)])))) (RN (RN (RL (0,[(1,1,4),(3,2,5),(0,3,4)])) (RL (1,[(2,3,4),(1,2,5),(1,1,2)]))) (RL (0,[(3,2,4)])))) (RN (RN (RN (RL (1,[(0,1,4),(1,2,4),(0,0,6)])) (RL (0,[(2,3,4),(1,1,2)]))) (RN (RL (1,[(3,1,4),(2,3,5)])) (RL (1,[(0,2,3),(2,4,5)])))) (RN (RN (RL (1,[(1,1,4),(0,2,5)])) (RL (1,[(1,1,2),(3,4,5),(0,3,5)]))) (RL (1,[(1,2,4),(3,1,5),(0,3,4)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (1,[(0,3,4),(1,1,5)]))) (RN (RL (11,[(2,1,3)])) (RL (1,[(0,1,3),(2,2,5)])))) (RN (RN (RL (0,[(1,1,4),(1,1,2)])) (RL (0,[(1,1,2),(0,4,5)]))) (RL (1,[(1,2,4),(0,0,5),(0,3,5)])))) (RN (RN (RN (RL (1,[(1,1,4)])) (RL (0,[(2,3,4),(2,0,5)]))) (RN (RL (1,[(3,1,4),(1,1,2)])) (RL (0,[(2,2,3),(1,4,5)])))) (RN (RN (RL (0,[(2,2,4),(1,1,5)])) (RL (1,[(3,1,3),(1,1,2)]))) (RL (0,[(1,2,4),(3,3,5)])))))))))
def stop_t : Tabs := (227,77,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (21,20)) (RL (57,25))) (RL (39,47))) (RN (RL (39,35)) (RL (60,52)))) (RN (RN (RN (RL (10,2)) (RL (12,28))) (RL (56,24))) (RN (RL (10,26)) (RL (49,55))))) (RN (RN (RN (RN (RL (21,17)) (RL (10,34))) (RL (49,33))) (RN (RL (23,47)) (RL (23,22)))) (RN (RN (RN (RL (10,18)) (RL (31,51))) (RL (21,55))) (RN (RL (49,17)) (RL (29,25)))))) (RN (RN (RN (RN (RN (RL (49,48)) (RL (49,35))) (RL (12,4))) (RN (RL (8,0)) (RL (49,25)))) (RN (RN (RN (RL (12,6)) (RL (40,48))) (RL (44,46))) (RN (RL (56,58)) (RL (49,19))))) (RN (RN (RN (RN (RL (31,30)) (RL (29,5))) (RL (39,37))) (RN (RL (7,5)) (RL (10,0)))) (RN (RN (RL (14,22)) (RL (40,34))) (RN (RL (8,24)) (RL (23,5))))))) (RN (RN (RN (RN (RN (RN (RL (7,6)) (RL (11,3))) (RL (39,55))) (RN (RL (14,46)) (RL (8,48)))) (RN (RN (RN (RL (8,2)) (RL (40,1))) (RL (60,22))) (RN (RL (49,1)) (RL (53,55))))) (RN (RN (RN (RN (RL (7,3)) (RL (31,47))) (RL (39,38))) (RN (RL (7,47)) (RL (23,19)))) (RN (RN (RL (10,42)) (RL (40,2))) (RN (RL (31,63)) (RL (10,24)))))) (RN (RN (RN (RN (RN (RL (29,28)) (RL (40,58))) (RL (40,42))) (RN (RL (56,48)) (RL (21,37)))) (RN (RN (RN (RL (56,50)) (RL (40,0))) (RL (60,28))) (RN (RL (21,5)) (RL (56,62))))) (RN (RN (RN (RN (RL (31,27)) (RL (56,26))) (RL (40,32))) (RN (RL (49,51)) (RL (10,3)))) (RN (RN (RL (14,6)) (RL (8,16))) (RN (RL (23,55)) (RL (11,27)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0:=[([w361,w46,w2,w0,w5],[4,5,12,17,29,33,56,86]),([w78,w8,w4,w72,w282],[2,3,4,17,33,87])]
noncomputable def stop_D4:=(BL stop_G4x0)
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := by decide +kernel
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_C4x0)
noncomputable def stop_G5x0:=[([w10,w1,w2,w50,w40,w5],[1,3,5,12,13,14,15,17,19,20,37,41,43,86]),([w57,w10,w16,w3,w0,w5],[1,3,4,5,20,24,29,34,57,93,99]),([w1,w79,w54,w3,w0,w5],[3,5,14,20,27,29,32,86,188]),([w25,w1,w4,w41,w0,w9],[1,3,13,23,27,87,99]),([w1,w106,w183,w3,w0,w5],[3,5,14,20,27,29,32,86,188]),([w25,w1,w4,w449,w0,w9],[1,3,15,23,27,87,99]),([w21,w1,w79,w54,w3,w0],[1,3,4,5,6,8,12,14,20,22,25,26,29,32])]
noncomputable def stop_G5x1:=[([w46,w47,w4,w2,w3,w5],[1,3,5,8,14,20,25,30,34,86,89,93]),([w249,w47,w4,w2,w3,w5],[1,3,5,8,14,25,28,32,86,89]),([w1,w54,w4,w2,w88,w0],[1,2,3,5,6,9,12,13,14,23,26,30,49]),([w21,w45,w1,w79,w3,w0],[1,2,3,5,6,14,20,22,24,29,36])]
noncomputable def stop_G5x2:=[([w123,w46,w4,w2,w3,w5],[1,3,5,17,20,34,86,88,89,93]),([w77,w16,w406,w3,w0,w5],[9,20,25,30,33,34,41,85,99]),([w244,w77,w16,w8,w3,w0],[3,5,20,29,30,33,34,85,86,99]),([w139,w4,w2,w88,w50,w0],[3,6,12,14,23,29,88,99])]
noncomputable def stop_G5x3:=[([w1,w39,w2,w167,w7,w5],[1,3,6,8,9,10,12,13,14,17,23,26,29,38,88]),([w130,w46,w8,w2,w0,w5],[1,3,5,9,12,17,24,25,34,38,49,86]),([w173,w10,w2,w3,w0,w5],[3,4,8,9,17,20,24,29,34,43,93]),([w172,w1,w4,w88,w50,w0],[1,2,3,5,12,13,23,26,41,99]),([w25,w52,w1,w4,w9,w7],[1,2,3,20,23,24,87,99]),([w390,w4,w3,w9,w43],[2,3,23,24,25,87,93,273])]
noncomputable def stop_G5x4:=[([w181,w46,w8,w3,w0,w5],[1,3,5,8,9,14,17,24,25,27,29,34,41,56,85]),([w141,w77,w8,w3,w0,w5],[3,4,9,17,20,24,25,27,29,34,41,86]),([w51,w8,w20,w3,w0,w5],[3,5,8,12,13,14,24,34,38,99,166]),([w1,w106,w4,w3,w0,w9],[2,3,4,8,9,14,18,25,29,87,166]),([w1,w79,w4,w3,w0,w9],[1,2,3,8,14,18,20,27,29,87,99]),([w21,w1,w131,w49,w3,w0],[1,3,5,9,14,20,22,25,26,29,99])]
noncomputable def stop_G5x5:=[([w10,w130,w46,w2,w0,w5],[1,3,5,11,14,20,24,29,30,43,86]),([w57,w16,w8,w3,w0,w5],[1,3,4,12,14,17,24,25,34,93,99]),([w51,w10,w20,w3,w0,w5],[1,3,16,20,29,37,99,166]),([w21,w1,w79,w39,w3,w0],[1,3,5,6,7,8,12,14,20,24,25,26,29]),([w1,w106,w58,w3,w0,w9],[1,2,3,8,14,18,20,27,29,87,99]),([w1,w79,w49,w3,w0,w9],[1,2,3,8,14,18,20,27,29,87,99])]
noncomputable def stop_G5x6:=[([w1,w4,w2,w167,w9,w7],[1,3,9,12,13,14,28,29,87,88]),([w1,w49,w2,w166,w0,w7],[1,2,3,5,6,9,12,13,14,20,22,36,46,87]),([w217,w124,w1,w8,w3,w0],[1,2,3,4,8,9,14,19,20,26,34,87]),([w173,w8,w2,w3,w0,w5],[3,8,12,14,17,20,24,34,38,66,93]),([w21,w98,w1,w79,w3,w0],[1,3,14,20,22,24,25,26,29,32,34,43])]
noncomputable def stop_G5x7:=[([w21,w25,w1,w4,w11,w0],[1,2,3,5,6,9,13,26,29,87]),([w10,w46,w19,w3,w0,w5],[3,4,8,9,17,20,24,29,34,36,43,93]),([w56,w1,w4,w41,w33,w0],[1,3,5,6,13,14,27,37,87]),([w114,w78,w8,w72,w3,w0],[2,5,17,20,33,34,87,93])]
noncomputable def stop_G5x8:=[([w10,w181,w46,w3,w0,w5],[1,3,5,8,9,14,24,25,29,32,34,36,56,57]),([w46,w8,w2,w283,w0,w5],[1,4,5,9,17,24,29,33,49,56,86,0]),([w10,w46,w47,w2,w3,w5],[1,3,5,8,13,17,20,34,36,43,86,89,93]),([w78,w34,w8,w4,w72,w3],[8,17,25,33,34,87,93,0]),([w1,w8,w4,w72,w2,w282],[2,4,5,6,9,17,19,33,38,87,0])]
noncomputable def stop_G5x9:=[([w77,w16,w8,w3,w0,w302],[5,9,14,25,29,33,34,41,99]),([w1,w19,w4,w88,w50,w0],[1,2,3,5,12,16,18,29,41,99]),([w25,w1,w58,w3,w0,w9],[3,4,20,25,27,87,166]),([w25,w1,w49,w3,w0,w9],[1,2,3,20,23,27,87,99]),([w25,w1,w408,w3,w0,w9],[1,2,3,20,23,27,87,99]),([w25,w1,w407,w3,w0,w9],[3,4,20,25,27,87,166])]
noncomputable def stop_G5x10:=[([w1,w54,w2,w11,w0,w9],[2,3,5,6,9,14,18,20,23,89,93]),([w10,w1,w2,w166,w0,w7],[1,3,12,13,14,19,20,22,36,46,87]),([w56,w1,w4,w50,w0,w5],[1,3,5,9,12,13,17,23,37,87]),([w77,w150,w8,w3,w0,w5],[1,9,25,33,34,86,99]),([w228,w78,w4,w72,w3,w0],[8,9,14,17,20,34,87,93]),([w21,w1,w131,w4,w3,w0],[1,2,3,5,6,14,20,22,23,24,29])]
noncomputable def stop_D5:=(BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BN (BL stop_G5x2) (BL stop_G5x3)) (BL stop_G5x4))) (BN (BN (BL stop_G5x5) (BN (BL stop_G5x6) (BL stop_G5x7))) (BN (BN (BL stop_G5x8) (BL stop_G5x9)) (BL stop_G5x10))))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x6 : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x7 : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x8 : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x9 : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C5x10 : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := by decide +kernel
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x2) (LL stop_B stop_W stop_I4 stop_C5x3)) (LL stop_B stop_W stop_I4 stop_C5x4))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x5) (LN (LL stop_B stop_W stop_I4 stop_C5x6) (LL stop_B stop_W stop_I4 stop_C5x7))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x8) (LL stop_B stop_W stop_I4 stop_C5x9)) (LL stop_B stop_W stop_I4 stop_C5x10))))
noncomputable def stop_G6x0:=[([w309,w1,w4,w3,w0,w199],[1,2,3,4,6,8,9,14,16,20,23,25,27,28,85,87,93]),([w211,w1,w8,w2,w3,w0,w5],[1,2,3,5,17,20,25,27,29,33,37,86,93]),([w130,w46,w4,w2,w0,w5],[1,3,4,5,16,17,18,20,29,31,34,43,88,150,0]),([w141,w77,w4,w3,w0,w5],[4,17,24,29,31,34,88,100,115,150,0]),([w36,w1,w8,w2,w35,w0,w5],[3,4,5,8,14,17,19,24,25,29,33,34,38,44,89]),([w1,w8,w20,w3,w0,w22],[3,4,8,9,17,24,25,27,29,33,34,38,41,89,100,188]),([w146,w1,w19,w4,w3,w0,w5],[1,2,3,8,14,20,23,25,28,32,34,86,87]),([w10,w53,w19,w4,w3,w0,w5],[1,3,8,9,20,23,25,29,37,86,87]),([w10,w1,w254,w4,w3,w0,w5],[1,3,8,9,20,25,37,85,87,188]),([w146,w1,w254,w4,w3,w0,w5],[1,2,3,4,14,20,23,28,32,34,36,37,40,87,188]),([w126,w1,w4,w2,w3,w0,w9],[1,2,3,6,14,20,41,61,87,88,99]),([w30,w1,w4,w3,w0,w9],[3,9,23,25,27,93,99,166,232]),([w357,w1,w4,w3,w0,w9],[2,3,4,6,8,9,14,18,23,25,27,28,29,89,93,166])]
noncomputable def stop_G6x1:=[([w28,w1,w8,w2,w3,w40,w5],[3,4,5,8,14,17,19,23,24,25,27,28,29,34,38,44,89,99]),([w56,w123,w1,w4,w3,w0,w5],[1,3,5,9,14,17,20,23,27,32,38,87,93,166,0]),([w36,w1,w80,w2,w3,w0,w5],[3,4,14,19,24,29,36,85,86,89,188])]
noncomputable def stop_G6x2:=[([w123,w1,w4,w2,w3,w40,w5],[1,3,5,14,17,20,27,34,37,86,88,89,93,99,0]),([w1,w405,w4,w2,w31,w0,w5],[2,3,4,5,8,13,14,17,29,134,166]),([w85,w16,w4,w2,w0,w5],[3,9,14,18,86,89,99,115]),([w1,w54,w4,w2,w50,w0,w5],[1,3,5,6,13,14,20,23,37,39,41,86,88,188,0]),([w21,w1,w39,w4,w2,w23,w0],[1,3,5,6,7,8,13,14,19,20,26,32,40,46,49,74,99,115])]
noncomputable def stop_G6x3:=[([w213,w1,w4,w2,w3,w38,w0],[1,3,5,7,8,17,25,28,34,38,87,88]),([w220,w1,w4,w2,w3,w33,w0],[1,3,5,7,8,25,29,37,87,88]),([w85,w1,w4,w2,w0,w22],[1,3,9,17,20,38,93,99,115]),([w112,w208,w1,w4,w3,w0,w5],[3,5,18,20,25,28,29,38,86,150,166]),([w51,w4,w2,w35,w0,w5],[1,3,5,9,12,17,20,23,25,28,33,87,93]),([w220,w1,w4,w2,w35,w0,w5],[1,3,5,17,23,25,28,29,38,87,88]),([w213,w1,w4,w2,w64,w0,w5],[1,2,3,5,8,17,23,25,28,32,87,88]),([w1,w47,w4,w2,w3,w9],[1,3,4,5,8,9,14,23,25,36,87,93,99]),([w52,w1,w4,w2,w9,w7],[1,2,3,5,6,9,14,19,23,24,28,29,99,115,0]),([w52,w382,w4,w2,w3,w5],[1,3,5,13,17,19,29,34,86,99,115])]
noncomputable def stop_G6x4:=[([w57,w1,w4,w31,w0,w5],[2,3,5,7,12,23,37,99,134,166]),([w97,w92,w1,w4,w2,w3,w14],[2,3,4,6,8,14,22,25,34,41,89,93]),([w235,w1,w4,w2,w3,w0,w5],[2,3,6,20,23,24,25,32,33,34,41,93,150,166])]
noncomputable def stop_G6x5:=[([w1,w8,w2,w3,w11,w0,w9],[1,2,3,5,8,9,14,25,27,28,29,36,41,87,93]),([w181,w46,w4,w3,w0,w5],[1,3,5,17,24,29,30,31,34,56,88,115,150,0]),([w56,w1,w4,w3,w0,w7,w5],[1,2,3,4,6,8,9,14,23,25,27,29,87,93]),([w36,w97,w1,w8,w2,w0,w5],[3,4,8,17,19,23,25,27,32,33,34,38,40,89]),([w51,w4,w20,w3,w0,w5],[1,3,6,16,18,19,29,31,34,99,115,150,0]),([w1,w4,w2,w41,w0,w9],[1,2,3,5,6,13,14,23,31,36,41,87,88,0]),([w354,w4,w2,w3,w0,w9],[3,4,6,8,9,14,18,23,25,27,28,29,89,93,96,166])]
noncomputable def stop_G6x6:=[([w56,w29,w1,w4,w3,w0,w5],[2,3,5,6,9,20,24,29,32,34,85,166]),([w36,w1,w8,w20,w3,w0,w5],[3,4,8,14,17,19,24,25,29,34,36,38,41,89,99]),([w52,w1,w4,w20,w3,w5],[3,13,14,19,29,34,99,115,188]),([w171,w1,w19,w4,w3,w0,w5],[3,5,14,20,23,24,25,29,41,86,87,150,188]),([w21,w1,w54,w4,w2,w3,w0],[2,3,4,6,8,14,22,23,32,40,46,89,99,120])]
noncomputable def stop_G6x7:=[([w17,w1,w54,w2,w3,w0,w5],[2,3,4,6,8,14,23,27,32,40,47,89,100,120]),([w97,w16,w8,w2,w3,w0,w5],[3,4,8,17,25,27,29,32,33,34,38,41,89,99]),([w1,w8,w20,w3,w14,w0],[3,4,5,8,20,24,26,27,29,44,89,99,188]),([w1,w8,w2,w3,w0,w293],[3,4,5,8,14,24,38,86,89,93,99]),([w57,w10,w1,w3,w0,w15,w5],[2,3,5,19,20,24,29,34,57,99,157,166,0]),([w1,w71,w2,w3,w0,w22],[1,3,9,17,20,38,93,99,115]),([w1,w80,w2,w3,w0,w22],[2,3,4,5,8,14,20,24,29,86,89,93,99]),([w25,w1,w4,w3,w0,w9,w61],[1,3,5,8,20,23,25,27,28,29,87,93]),([w308,w25,w1,w4,w3,w0,w9],[1,3,4,14,23,25,27,28,87,166,232])]
noncomputable def stop_G6x8:=[([w1,w8,w2,w11,w0,w42,w5],[1,3,8,12,17,20,23,33,38,86,87,93]),([w1,w4,w2,w167,w7,w5],[1,3,5,17,28,29,38,86,87,88,99,0]),([w1,w4,w259,w2,w0,w9,w7],[1,2,3,6,13,20,23,24,41,44,49,87,115]),([w233,w1,w19,w4,w0,w5],[1,3,5,13,19,24,29,87,99,188]),([w10,w1,w4,w2,w88,w50,w0],[1,2,3,5,6,9,13,14,19,21,23,37,41,45,88,99,0]),([w1,w131,w4,w3,w0,w7,w5],[3,5,20,23,24,28,29,41,86,93,150,188,0]),([w21,w45,w1,w4,w2,w41,w0],[1,2,3,5,6,9,13,14,20,22,23,26,41,88]),([w1,w4,w419,w2,w0,w9,w7],[1,2,3,5,6,9,14,19,28,41,88,99])]
noncomputable def stop_G6x9:=[([w1,w47,w4,w2,w3,w40,w5],[1,2,3,5,8,14,17,20,34,37,86,88,89,93,99,0]),([w18,w145,w1,w4,w2,w0,w5],[1,3,5,9,13,17,23,29,31,34,38,39,87]),([w1,w19,w47,w4,w3,w7,w5],[1,2,3,5,20,23,24,25,28,30,32,37,87,93,99,188]),([w1,w19,w54,w4,w3,w0,w5],[1,3,5,14,20,23,25,32,37,45,85,86,87,188]),([w21,w98,w1,w49,w2,w3,w0],[2,3,6,14,20,22,23,32,89,99,120,0])]
noncomputable def stop_G6x10:=[([w1,w19,w4,w3,w0,w137,w5],[1,2,3,6,8,18,19,20,25,85,86,87,93]),([w1,w8,w2,w3,w11,w14,w82],[2,3,5,6,9,17,23,24,26,27,29,33,34,41,86,89]),([w1,w4,w2,w88,w0,w9,w7],[1,2,3,6,12,20,23,28,29,88,99]),([w17,w10,w1,w93,w3,w0,w5],[2,3,6,9,14,19,24,32,34,36,49,85,87,89]),([w139,w4,w2,w3,w0,w5],[3,18,23,25,27,28,29,93,99,150]),([w1,w4,w2,w31,w0,w22],[1,3,9,17,20,38,88,93,99]),([w16,w4,w2,w3,w136,w5],[3,5,9,17,20,41,86,88,99]),([w16,w4,w2,w41,w0,w5],[3,5,9,17,20,41,86,88,99]),([w1,w4,w20,w117,w0,w5],[3,14,20,29,99,115,188]),([w1,w19,w4,w3,w0,w200,w5],[2,3,5,14,20,25,29,31,85,86,87,93,188]),([w1,w19,w4,w3,w0,w43,w5],[2,3,6,8,20,23,27,87,99,166]),([w1,w19,w4,w3,w0,w42,w5],[3,20,25,41,86,87,150,166,188]),([w170,w10,w1,w2,w50,w0,w5],[2,3,5,6,12,13,14,19,20,23,37,39,41,43,86,99,188,0]),([w1,w39,w49,w2,w3,w0,w5],[3,7,8,10,14,20,23,24,85,86,87,89,188]),([w1,w39,w58,w2,w3,w0,w5],[3,7,8,14,20,23,24,25,85,86,89,93,188]),([w1,w106,w4,w3,w0,w7,w5],[2,3,4,8,14,27,29,85,87,99,188,0]),([w1,w79,w4,w3,w0,w7,w5],[2,3,4,8,14,27,29,85,87,99,188,0]),([w1,w4,w427,w41,w0,w5],[1,3,6,9,13,20,31,41,87,88,188])]
noncomputable def stop_G6x11:=[([w1,w54,w2,w3,w11,w0,w5],[1,3,4,5,8,17,23,25,30,32,37,38,39,86,89,115]),([w1,w4,w93,w3,w0,w5,w90],[1,2,3,5,6,8,9,14,19,25,31,32,85,89,120]),([w10,w1,w93,w3,w0,w5],[2,3,4,6,8,9,14,24,25,32,34,36,37,49,58,85,87,120,157]),([w16,w133,w2,w3,w0,w5],[3,4,5,9,10,14,17,88,89,99]),([w18,w10,w1,w20,w3,w0,w5],[2,3,4,8,13,17,24,27,32,37,41,99,166]),([w1,w4,w2,w110,w0,w9,w7],[1,2,3,5,6,9,14,18,19,29,36,87,99,115])]
noncomputable def stop_G6x12:=[([w139,w4,w2,w3,w31,w0,w5],[2,3,17,23,25,37,88,93,99]),([w77,w16,w4,w3,w0,w5,w302],[5,9,19,24,25,30,33,34,86,99,150,0]),([w51,w10,w2,w3,w0,w15,w5],[1,3,5,17,19,20,24,29,34,93,99,0]),([w18,w1,w19,w4,w0,w7,w5],[1,3,5,6,9,13,23,27,29,87]),([w21,w1,w19,w4,w3,w0,w7],[1,2,3,4,6,8,14,23,27,29,87,93,99]),([w51,w19,w4,w3,w0,w5],[3,5,20,23,24,66,87,150,166]),([w18,w1,w54,w4,w2,w0,w5],[1,3,5,9,13,17,19,23,32,37,38,39,87]),([w21,w1,w79,w4,w3,w0,w7],[1,2,3,4,6,8,14,27,29,87,99,0])]
noncomputable def stop_G6x13:=[([w56,w1,w4,w3,w108,w0,w5],[1,2,3,5,14,16,17,20,23,27,29,85]),([w16,w8,w20,w3,w0,w5],[4,8,9,17,24,25,27,29,33,34,38,41,44,89,100,186]),([w16,w8,w2,w60,w3,w0,w5],[3,4,8,10,14,17,24,25,27,29,34,38,41,89,99]),([w16,w8,w2,w3,w35,w0,w5],[3,4,5,8,14,17,24,25,29,33,34,38,44,89,99]),([w57,w1,w4,w35,w0,w5],[1,3,9,12,17,20,23,25,28,38,85,87,93]),([w25,w18,w1,w4,w0,w7,w5],[1,3,5,9,13,23,27,29,38,87,99]),([w25,w1,w4,w3,w9,w43],[2,3,4,9,20,23,27,87,107,166,232]),([w30,w51,w4,w3,w0,w5],[1,3,9,23,25,87,93,99,150])]
noncomputable def stop_G6x14:=[([w74,w1,w4,w2,w38,w7,w5],[1,3,5,17,20,28,29,33,36,38,86,88]),([w25,w1,w4,w11,w0,w7,w5],[1,3,5,9,13,14,17,20,29,31,38,48,85,87,0]),([w328,w1,w4,w3,w118,w0,w5],[1,2,3,4,14,23,25,27,32,34,99]),([w1,w19,w4,w3,w0,w82,w5],[2,3,5,9,20,24,29,99,166,188]),([w52,w1,w19,w4,w3,w5],[3,4,25,29,40,87,166,188])]
noncomputable def stop_G6x15:=[([w212,w1,w4,w2,w38,w7,w5],[1,3,5,12,13,17,19,20,23,28,29,31,33,38,86]),([w1,w19,w4,w3,w0,w40,w5],[1,2,3,5,8,18,20,29,34,85,86,99,150]),([w172,w1,w4,w3,w31,w0,w5],[1,3,4,5,23,25,27,37,93,99]),([w247,w16,w8,w2,w3,w0,w5],[1,3,4,5,8,9,17,20,24,25,27,34,41,65,89,99,100]),([w25,w1,w4,w3,w0,w42,w5],[1,2,3,20,23,27,87,93,99]),([w1,w4,w3,w9,w43,w499],[2,5,8,25,29,30,44,87,166,273,0])]
noncomputable def stop_G6x16:=[([w1,w47,w4,w2,w3,w137,w5],[2,3,8,17,20,25,26,81,86,89,93]),([w1,w183,w4,w2,w3,w0,w5],[1,2,3,5,8,14,17,19,20,23,25,86,89,93]),([w145,w1,w2,w3,w11,w0,w5],[2,3,4,5,6,8,14,17,23,25,27,29,33,34,41,89]),([w127,w1,w2,w3,w11,w0,w5],[1,3,5,8,17,25,29,37,38,39,47,93]),([w1,w4,w2,w31,w0,w9],[2,3,6,9,14,88,89,93,99]),([w1,w4,w93,w3,w33,w0,w5],[1,3,6,9,20,25,32,36,37,85,87,88,120]),([w1,w4,w2,w3,w108,w9],[2,3,6,9,14,88,89,93,99]),([w1,w4,w20,w3,w33,w0,w5],[2,3,9,17,32,34,36,49,85,88,99,166]),([w25,w44,w1,w4,w0,w7,w5],[1,3,4,9,12,14,19,20,23,24,31,38,41,61,87]),([w16,w71,w2,w3,w0,w5],[1,3,6,14,17,19,25,33,34,89,99,115]),([w16,w80,w2,w3,w0,w5],[3,4,5,8,9,14,17,24,29,86,89,99]),([w1,w47,w4,w2,w3,w200,w5],[2,3,14,20,25,28,32,37,86,87,89,93,188]),([w1,w257,w4,w2,w3,w0,w5],[1,2,3,8,9,17,20,23,26,30,67,86,87,89,93]),([w1,w257,w4,w2,w3,w43,w5],[1,2,3,8,9,17,20,23,26,30,67,87,88,89,93]),([w1,w404,w4,w2,w3,w0,w5],[3,5,18,20,25,28,29,38,86,150,166]),([w1,w4,w2,w197,w0,w9],[2,3,6,9,14,88,89,99,166]),([w388,w71,w2,w3,w0,w5],[1,3,6,14,17,19,25,33,34,89,99,115])]
noncomputable def stop_G6x17:=[([w251,w8,w2,w3,w0,w5],[3,4,8,9,17,24,25,27,29,33,34,38,41,43,44,89,100]),([w1,w4,w93,w3,w0,w5,w168],[1,3,5,6,7,24,25,32,34,85,88,115,120]),([w46,w8,w2,w3,w0,w5],[3,4,8,9,17,24,25,29,34,38,43,44,49,89,120,152,0]),([w1,w4,w2,w33,w50,w0,w5],[1,3,6,9,13,17,20,23,27,37,88,99,0]),([w51,w4,w2,w31,w0,w5],[1,3,8,12,14,17,29,93,99,134]),([w18,w16,w8,w2,w3,w0,w5],[3,4,8,13,14,17,24,27,29,34,93,99]),([w1,w8,w20,w23,w3,w0,w5],[3,9,13,16,24,27,32,34,38,41,85,89,99,166,196,0]),([w92,w1,w4,w2,w3,w9],[2,3,4,6,8,9,14,23,24,36,89,93,99]),([w24,w25,w1,w4,w3,w9],[3,4,20,23,25,27,87,166,232])]
noncomputable def stop_G6x18:=[([w10,w1,w2,w11,w0,w9,w7],[2,3,6,9,14,18,20,23,36,43,87,89,0]),([w24,w1,w39,w2,w11,w7,w5],[1,2,3,5,7,8,10,13,14,17,20,23,24,26,28,86,89,0]),([w1,w4,w2,w38,w0,w9,w7],[1,3,6,12,13,17,23,29,38,87,88,99,127]),([w24,w56,w1,w4,w3,w33,w0],[2,3,5,7,9,20,29,32,34,37,87,166,0]),([w17,w10,w1,w2,w50,w0,w5],[1,2,3,5,12,17,19,20,25,27,30,32,37,41,43,86,0]),([w30,w1,w4,w3,w0,w22],[2,3,4,5,8,14,20,29,86,93,99,107]),([w1,w19,w4,w3,w0,w9],[2,3,4,8,9,14,18,20,25,27,29,87,93,99,166]),([w52,w1,w4,w260,w2,w3],[1,3,9,13,14,17,28,38,93,99,115])]
noncomputable def stop_G6x19:=[([w129,w1,w4,w20,w3,w0,w5],[2,3,6,16,18,20,25,85,89,99]),([w204,w1,w4,w2,w3,w0,w5],[1,3,5,7,17,24,25,29,37,45,81,88,93]),([w10,w1,w4,w93,w3,w0,w5],[2,3,6,9,14,24,25,37,49,85,87,89]),([w56,w28,w1,w4,w3,w0,w5],[1,3,4,5,6,8,14,20,23,24,25,27,29,87]),([w172,w1,w4,w31,w0,w5],[3,4,5,12,13,23,37,99,166]),([w30,w16,w4,w3,w0,w5],[3,18,19,24,27,29,86,99,107,150]),([w62,w36,w1,w8,w2,w3,w0],[3,4,8,14,17,19,24,25,29,34,36,38,41,89,99]),([w10,w1,w4,w428,w3,w0,w5],[1,3,9,20,24,25,30,37,85,87,89,188]),([w25,w45,w1,w4,w3,w0,w5],[2,3,4,9,14,17,20,23,29,61,85,107]),([w1,w71,w2,w3,w14,w294],[1,3,19,25,26,27,32,41,89,99,115])]
noncomputable def stop_G6x20:=[([w1,w256,w2,w3,w11,w0,w9],[2,3,5,6,8,9,14,23,24,26,27,29,36,44,87,89,93]),([w1,w8,w2,w3,w14,w40],[1,3,4,8,14,17,18,19,23,24,25,26,34,35,41,89,93]),([w217,w124,w1,w4,w3,w0,w5],[1,2,3,4,8,9,14,19,20,27,32,34,37,87,0]),([w24,w36,w1,w8,w2,w3,w0],[1,3,4,5,8,24,25,27,29,30,41,86,89,188]),([w91,w112,w1,w4,w3,w0,w103],[3,7,14,20,22,25,37,41,99,166])]
noncomputable def stop_G6x21:=[([w25,w1,w4,w3,w11,w0,w9],[1,3,5,6,7,8,9,14,25,28,29,87,93]),([w56,w1,w4,w3,w0,w40,w5],[1,2,3,14,17,20,24,29,34,35,36,85,93,99,150]),([w56,w1,w4,w3,w0,w15,w5],[1,2,3,5,14,16,17,23,25,34,40,85,87,93,150,166]),([w16,w8,w2,w3,w0,w22,w5],[3,5,17,20,33,34,86,93,99]),([w150,w16,w8,w2,w3,w0,w5],[5,17,20,33,34,86,93,99,0]),([w24,w16,w8,w2,w3,w0],[1,3,4,5,8,14,24,25,29,30,41,86,89,99]),([w1,w131,w4,w3,w0,w9],[2,3,4,6,8,9,14,18,20,23,25,27,28,29,93,166])]
noncomputable def stop_G6x22:=[([w16,w4,w2,w31,w0,w5],[3,9,14,18,86,88,89,99]),([w139,w4,w2,w31,w0,w5],[1,3,8,12,15,17,23,37,93,99]),([w62,w16,w8,w2,w3,w0],[1,3,4,8,9,17,24,25,27,29,34,41,89,99,100]),([w77,w16,w8,w3,w0,w5],[3,5,8,9,17,20,25,27,29,33,34,41,58,86,99,100,0]),([w175,w10,w1,w2,w3,w0,w5],[3,9,17,24,25,29,34,40,43,87,93,157,166,0]),([w30,w36,w1,w4,w3,w0,w5],[3,5,19,23,29,36,41,86,107,150,188]),([w1,w4,w2,w41,w0,w22],[1,3,5,6,9,17,20,88,99,188]),([w171,w1,w47,w4,w2,w3,w5],[1,3,5,14,20,25,26,34,37,86,88,89,188,0]),([w21,w1,w39,w49,w2,w3,w0],[2,3,6,7,8,10,14,23,24,40,46,87,89,99,0]),([w25,w125,w1,w4,w0,w9,w7],[1,2,3,5,23,24,41,75,99,232,266,0])]
noncomputable def stop_G6x23:=[([w10,w16,w2,w23,w3,w0,w5],[3,4,8,13,14,17,24,27,29,34,86,93,99,120,0]),([w1,w132,w4,w2,w50,w0,w5],[3,4,5,8,12,14,20,23,29,32,86,88,188])]
noncomputable def stop_G6x24:=[([w98,w1,w2,w3,w11,w0,w9],[1,3,4,5,8,14,25,27,28,29,32,36,45,87,93]),([w323,w128,w1,w4,w2,w3,w5],[1,3,5,7,8,19,28,29,30,85,86,88]),([w21,w127,w1,w4,w2,w3,w0],[2,3,6,14,17,20,22,23,32,89,99,120]),([w25,w1,w4,w23,w0,w9,w7],[1,2,3,5,6,20,23,27,87,99,232,267,0]),([w1,w80,w2,w3,w0,w9],[2,3,6,9,14,24,87,89,93,99]),([w1,w184,w2,w3,w0,w9],[2,3,6,14,19,27,29,87,89,93,99]),([w25,w1,w4,w276,w0,w9,w7],[1,2,3,5,6,14,20,23,25,27,87,99,232,267])]
noncomputable def stop_G6x25:=[([w129,w16,w4,w2,w3,w0,w5],[3,7,8,9,14,17,20,25,86,89,93]),([w1,w8,w269,w3,w0,w5],[3,4,8,11,17,24,25,27,29,33,34,38,44,85,86,89]),([w10,w46,w4,w2,w3,w0,w5],[1,3,8,17,20,24,25,86,89,93,149,150,0]),([w1,w8,w93,w3,w0,w5],[3,4,8,9,17,24,25,27,29,34,38,44,49,85,89,120]),([w18,w1,w8,w20,w3,w0,w5],[3,4,8,13,14,17,24,27,29,34,38,99,166]),([w36,w1,w8,w2,w3,w0,w22],[3,4,8,14,17,19,23,24,25,27,29,34,38,41,89,99]),([w114,w1,w8,w72,w2,w3,w0],[9,17,33,34,38,41,87,89,93,0]),([w364,w1,w4,w2,w3,w0,w5],[1,2,3,5,9,14,17,20,25,31,41,88,93]),([w45,w1,w2,w3,w0,w9,w138],[2,3,4,6,9,14,23,24,32,36,55,61,89])]
noncomputable def stop_G6x26:=[([w52,w16,w4,w2,w3,w5],[1,3,5,13,17,19,29,34,86,99,115]),([w1,w71,w20,w3,w0,w5],[1,3,9,19,25,26,32,38,49,85,99,115]),([w1,w80,w20,w3,w0,w5],[3,4,9,14,24,29,85,89,99,188]),([w53,w19,w4,w3,w0,w5],[1,3,5,16,20,23,24,25,29,30,73,86,87,150]),([w1,w19,w4,w3,w43,w5],[2,3,5,6,20,23,25,27,66,87,166]),([w1,w71,w429,w3,w0,w5],[1,3,9,19,25,26,32,38,49,85,99,115])]
noncomputable def stop_G6x27:=[([w204,w1,w4,w2,w3,w0,w9],[1,3,5,6,7,24,25,26,28,29,45,87,88,93,124]),([w1,w4,w2,w11,w121,w7,w5],[2,3,5,13,17,20,28,50,86,87,89,99]),([w21,w1,w49,w2,w11,w0,w7],[1,2,3,5,6,9,14,22,36,46,87,89,99,0]),([w25,w29,w1,w4,w3,w0,w9],[2,3,5,20,23,29,36,93,99,107]),([w237,w1,w4,w2,w3,w467,w0],[1,3,5,6,7,8,9,25,28,87,93]),([w235,w1,w4,w2,w3,w14,w0],[2,3,6,14,20,22,23,25,28,32,34,41,93,166]),([w10,w249,w4,w2,w3,w0,w5],[1,3,5,16,17,20,24,25,28,86,89,150,242,0]),([w25,w45,w1,w4,w3,w0,w9],[2,3,4,6,9,14,18,20,23,29,61,93,107]),([w24,w25,w1,w4,w3,w9,w7],[1,2,3,4,8,20,23,25,27,31,87,99,232]),([w21,w1,w49,w2,w288,w0,w7],[1,2,3,5,6,9,12,13,20,22,36,41,46,87,99,0])]
noncomputable def stop_G6x28:=[([w10,w1,w19,w3,w0,w40,w5],[1,2,3,5,8,20,23,24,29,30,36,86,87,93,155,0]),([w28,w10,w1,w2,w3,w40,w5],[1,3,4,5,8,14,23,24,25,28,32,43,86,89]),([w51,w4,w2,w3,w0,w22],[3,9,14,17,20,23,25,27,93,115,166]),([w52,w1,w4,w2,w3,w22],[1,3,9,13,14,17,28,38,93,99,115]),([w327,w4,w2,w3,w0,w22],[3,9,14,17,20,23,25,27,93,115,166])]
noncomputable def stop_G6x29:=[([w74,w28,w1,w8,w2,w3,w5],[1,3,5,9,17,24,29,33,34,38,86,89]),([w25,w1,w4,w3,w11,w0,w5],[1,3,4,5,8,14,25,28,29,38,87,93]),([w1,w4,w2,w38,w7,w300,w5],[1,2,3,6,9,12,13,17,20,23,33,86,88]),([w306,w1,w4,w3,w0,w201],[2,3,4,6,8,14,16,18,23,25,27,28,29,85,93,107]),([w36,w1,w8,w2,w3,w14,w0],[3,4,5,8,19,24,27,29,34,44,86,89,188]),([w57,w1,w8,w3,w0,w15,w5],[2,3,5,14,19,20,27,34,58,85,99,166,0]),([w234,w1,w4,w2,w3,w0,w9],[1,2,3,6,9,14,20,25,31,44,61,88,93])]
noncomputable def stop_G6x30:=[([w85,w1,w4,w20,w0,w5],[1,2,3,9,18,49,85,99,115]),([w30,w1,w4,w3,w35,w0,w5],[3,4,18,23,25,27,28,29,85,87,166]),([w30,w1,w4,w3,w64,w0,w5],[2,3,5,8,20,23,25,28,86,87,166]),([w1,w4,w2,w88,w50,w0],[1,2,3,5,6,9,12,14,23,29,41,88,99,0]),([w1,w4,w58,w2,w3,w0,w9],[2,3,6,9,14,25,35,87,89,93,0]),([w1,w58,w2,w3,w0,w9],[2,3,6,9,14,19,24,87,89,99,120,0]),([w205,w1,w4,w3,w121,w7,w5],[1,2,3,4,8,14,23,25,27,71,87,232]),([w1,w4,w49,w2,w3,w0,w9],[2,3,6,9,14,19,87,89,99,120,0]),([w1,w49,w2,w3,w0,w9],[2,3,6,9,14,20,24,87,89,99,120,0])]
noncomputable def stop_G6x31:=[([w127,w1,w2,w11,w0,w7,w5],[2,3,6,9,14,17,20,22,23,28,86,89]),([w24,w1,w4,w2,w11,w9,w7],[1,2,3,5,6,9,10,13,14,20,28,87,88,89,99,0]),([w10,w1,w20,w23,w3,w0,w5],[2,3,9,13,14,16,24,27,29,37,99,120,157,166,188,0]),([w1,w19,w4,w23,w0,w7,w5],[1,3,5,6,9,13,14,20,23,27,87,99,188]),([w1,w54,w4,w2,w23,w0,w5],[1,2,3,5,9,13,14,17,19,20,23,37,39,49,86,99]),([w21,w1,w39,w4,w2,w41,w0],[1,2,3,5,6,7,8,13,14,19,23,26,44,87,88]),([w21,w1,w4,w2,w110,w0,w7],[1,2,3,5,6,9,14,22,29,36,46,87,99,115])]
noncomputable def stop_G6x32:=[([w10,w46,w2,w3,w0,w5],[2,3,4,6,8,9,14,17,24,25,32,34,36,49,86,89,120,152,153,0]),([w1,w4,w259,w2,w0,w7,w5],[1,3,6,17,20,23,24,38,87,96,115]),([w18,w10,w16,w2,w3,w0,w5],[3,4,8,13,17,24,27,32,34,41,93,99]),([w28,w1,w8,w4,w72,w2,w3],[3,4,5,8,17,25,26,30,34,38,86,87,89]),([w1,w4,w187,w2,w0,w9,w7],[1,2,3,5,6,14,19,31,39,41,87,88])]
noncomputable def stop_G6x33:=[([w17,w10,w46,w2,w3,w0,w5],[2,3,17,20,24,32,34,35,36,43,86,89,93]),([w46,w4,w2,w283,w0,w5],[1,4,5,16,17,20,43,44,56,86,88,150,0]),([w1,w19,w4,w3,w31,w0,w5],[3,5,7,25,37,85,86,99,166]),([w1,w4,w20,w31,w0,w5],[2,3,16,18,85,88,89,99]),([w77,w150,w4,w3,w0,w5],[1,14,17,19,20,31,33,34,41,88,99,100,115,150,0]),([w1,w19,w4,w3,w104,w7,w5],[2,3,5,20,23,24,29,37,41,86,93,188]),([w1,w19,w4,w3,w50,w0,w5],[3,4,5,6,8,23,25,27,29,32,37,41,99,188])]
noncomputable def stop_G6x34:=[([w30,w1,w4,w3,w40,w5],[1,3,4,6,8,18,24,25,28,29,35,36,85,93,107]),([w209,w1,w8,w2,w3,w0],[3,4,5,8,14,19,23,24,38,41,86,89,99]),([w1,w4,w2,w117,w0,w22],[1,3,5,6,9,14,17,20,99,115,188]),([w112,w1,w4,w3,w0,w202,w5],[3,20,25,28,29,41,86,93,150,166,188]),([w78,w1,w8,w4,w72,w3,w0],[1,3,5,9,17,20,33,34,41,87,93,0]),([w21,w45,w1,w4,w2,w23,w0],[1,2,3,5,6,9,13,14,20,22,29,31,115]),([w1,w131,w4,w3,w0,w9,w7],[1,2,3,4,5,6,8,9,13,14,20,23,25,27,28,32,0]),([w1,w4,w191,w3,w0,w9],[1,2,3,6,14,20,23,24,88,93,99])]
noncomputable def stop_G6x35:=[([w1,w100,w2,w3,w33,w0,w5],[1,3,4,6,9,17,23,24,25,27,32,34,88,99]),([w359,w128,w1,w4,w2,w3,w5],[1,3,4,7,8,19,25,30,41,61,62,86,115]),([w30,w1,w4,w3,w82,w5],[3,4,9,17,23,25,27,28,85,99,107,166]),([w52,w1,w396,w4,w3,w5],[3,13,14,19,29,34,99,115,188])]
noncomputable def stop_G6x36:=[([w1,w8,w2,w102,w11,w7,w5],[1,3,5,13,17,28,29,33,34,38,39,86,87,89]),([w1,w8,w72,w2,w3,w11,w0],[3,4,5,8,17,23,30,38,41,86,87,89]),([w1,w4,w2,w280,w38,w0,w5],[1,3,5,9,17,23,27,33,38,86,87,88]),([w46,w4,w2,w3,w0,w5,w90],[1,3,8,17,20,25,86,89,93,120]),([w1,w8,w58,w2,w3,w35,w0],[1,3,4,5,8,9,14,25,26,30,41,87]),([w1,w19,w4,w3,w0,w9,w7],[1,2,3,4,5,6,8,9,13,14,20,23,25,27,32,87]),([w1,w106,w58,w3,w0,w7,w5],[2,3,4,6,8,27,29,30,32,87,99,188,0]),([w1,w79,w49,w3,w0,w7,w5],[2,3,4,6,8,27,29,30,32,87,99,188,0])]
noncomputable def stop_G6x37:=[([w53,w4,w2,w31,w0,w5],[2,3,6,9,14,17,88,89,99]),([w1,w4,w94,w31,w0,w5],[2,3,6,9,14,85,88,89,99]),([w1,w4,w2,w31,w43,w5],[1,3,4,17,23,38,88,93,99]),([w1,w54,w4,w2,w3,w0,w9],[2,3,4,6,8,9,13,14,20,23,25,31,32,89,99,0]),([w1,w39,w4,w2,w41,w0,w5],[3,5,7,8,14,19,20,23,41,86,88,188]),([w1,w403,w4,w2,w3,w0,w5],[3,5,20,23,32,41,86,88,150,188])]
noncomputable def stop_G6x38:=[([w1,w37,w4,w2,w50,w0,w5],[1,2,3,5,7,8,12,14,20,23,32,35,86,88]),([w21,w25,w1,w4,w3,w0],[2,3,5,6,14,20,23,27,29,87,99,107,0]),([w21,w1,w79,w49,w3,w0,w7],[1,2,3,4,6,8,14,27,29,32,87,99,0])]
noncomputable def stop_G6x39:=[([w30,w1,w8,w3,w11,w0,w5],[1,3,4,5,8,17,25,27,28,33,86,87,93]),([w21,w1,w4,w2,w38,w0,w7],[1,3,5,6,9,17,23,29,38,86,87,88,99]),([w244,w77,w16,w4,w3,w0,w5],[9,20,24,30,31,33,34,58,86,88,99,150,0]),([w57,w16,w4,w3,w0,w5],[1,3,5,8,14,17,20,29,34,36,66,93,115,150,0]),([w21,w1,w54,w49,w2,w3,w0],[2,3,4,6,8,14,22,23,32,40,46,89,99,120,0])]
noncomputable def stop_G6x40:=[([w1,w4,w2,w166,w0,w7,w5],[1,3,5,6,13,17,19,29,33,36,38,87,88,99,0]),([w21,w1,w4,w2,w166,w0,w7],[1,2,3,5,6,13,19,22,29,31,46,87,88,99,0]),([w324,w4,w2,w3,w0,w5],[3,16,18,20,23,24,93,115,150,166]),([w34,w1,w8,w4,w72,w2,w3],[2,5,9,17,25,33,34,38,89,93,99,0]),([w24,w45,w1,w4,w2,w3,w9],[2,3,4,6,8,9,14,24,25,34,89,259])]
noncomputable def stop_G6x41:=[([w24,w1,w8,w2,w11,w7],[1,3,5,12,13,21,22,26,28,29,38,86,87,89]),([w10,w1,w47,w2,w3,w40,w5],[1,3,5,8,17,20,23,34,36,37,43,86,89,93,120,0]),([w124,w1,w8,w2,w3,w0],[3,4,8,14,17,19,26,34,38,41,86,87,89,0]),([w173,w4,w2,w3,w0,w5],[1,3,17,18,29,34,43,49,66,93,115,150,0]),([w57,w1,w4,w3,w0,w22],[3,9,14,17,20,23,25,27,93,115,166]),([w334,w1,w4,w3,w0,w22],[3,9,14,17,20,23,25,27,93,115,166]),([w52,w1,w39,w4,w2,w7,w5],[2,3,5,6,7,8,14,19,23,28,29,40,115,188])]
noncomputable def stop_G6x42:=[([w46,w4,w2,w3,w0,w5,w168],[3,4,17,19,20,24,32,34,36,88,89,93,120]),([w24,w1,w8,w20,w3,w0],[1,3,4,5,8,24,25,27,29,30,41,89,99,188]),([w45,w1,w4,w2,w3,w121,w5],[3,14,20,24,25,50,86,89,188])]
noncomputable def stop_G6x43:=[([w21,w10,w1,w2,w11,w0,w7],[1,2,3,5,6,9,14,22,23,36,46,87,89,0]),([w46,w4,w2,w3,w33,w0,w5],[3,4,9,17,20,32,34,36,88,89,93,120,149,150,0]),([w16,w4,w2,w3,w33,w0,w5],[3,4,9,17,20,32,34,36,88,89,93,99,150]),([w56,w1,w4,w3,w0,w297,w5],[3,5,9,14,17,20,23,24,29,37,38,93,166]),([w1,w19,w4,w31,w0,w5],[3,5,7,13,37,85,86,99,166]),([w62,w1,w8,w20,w3,w0],[3,4,5,8,9,14,24,25,26,27,29,33,38,44,89,99]),([w1,w19,w4,w50,w0,w5],[1,3,5,6,12,13,19,23,37,41,99,188,0]),([w1,w4,w417,w2,w0,w7,w5],[2,3,5,6,8,14,19,23,41,87,88,188])]
noncomputable def stop_G6x44:=[([w56,w1,w4,w3,w11,w0,w5],[1,3,4,8,14,25,28,29,38,87,93]),([w56,w1,w4,w3,w64,w0,w5],[2,3,20,23,25,27,28,87,93,166]),([w16,w8,w2,w3,w0,w22],[1,3,4,8,9,17,24,25,27,29,33,34,41,89,99,100]),([w145,w1,w4,w2,w23,w0,w5],[1,2,3,5,9,13,17,20,22,23,31,33,34,39,99]),([w1,w54,w49,w2,w3,w0,w5],[1,3,5,6,14,20,23,32,86,89,120,188,0]),([w25,w1,w4,w23,w0,w7,w5],[1,3,5,14,20,23,27,29,38,87,99,232]),([w1,w183,w58,w2,w3,w0,w5],[1,3,5,6,14,19,20,23,86,89,120,188,0]),([w25,w1,w4,w276,w0,w7,w5],[1,2,3,5,14,20,23,25,27,87,99,232])]
noncomputable def stop_G6x45:=[([w30,w1,w4,w3,w33,w0],[2,3,4,9,18,20,23,25,27,28,29,85,166]),([w365,w1,w4,w2,w3,w7,w5],[2,3,6,14,20,23,25,28,32,36,89,99]),([w25,w1,w4,w3,w43,w5],[3,4,9,20,23,24,38,87,107,166]),([w30,w53,w4,w3,w0,w5],[3,9,14,19,29,87,99,107,150]),([w30,w1,w4,w3,w43,w5],[3,9,23,24,38,87,99,107,166])]
noncomputable def stop_G6x46:=[([w85,w1,w19,w4,w0,w5],[2,3,5,20,23,24,86,87,166]),([w25,w18,w1,w4,w0,w9,w7],[1,3,5,15,16,20,23,24,38,41,75,87,266,0]),([w25,w1,w4,w457,w0,w9,w7],[1,2,3,8,13,15,23,24,28,29,99,266,0]),([w53,w4,w2,w3,w0,w81,w5],[1,3,5,17,19,24,86,89,99]),([w1,w4,w94,w3,w0,w81,w5],[1,3,5,19,24,89,99,188])]
noncomputable def stop_G6x47:=[([w1,w54,w2,w11,w0,w7,w5],[1,2,3,5,6,17,20,23,24,37,46,86,89,0]),([w21,w1,w4,w2,w11,w0,w9],[1,3,5,6,9,13,19,20,22,36,87,88,89,99,0]),([w1,w8,w20,w3,w35,w0,w5],[3,4,5,14,17,24,25,29,33,34,37,38,44,85,89]),([w1,w8,w20,w60,w3,w0,w5],[3,4,8,10,14,17,24,25,27,29,34,38,41,89,99]),([w1,w133,w20,w3,w0,w5],[1,3,9,10,18,38,49,85,88,99]),([w21,w1,w4,w2,w3,w0,w138],[2,3,4,6,9,14,22,23,24,36,40,61,87,89])]
noncomputable def stop_G6x48:=[([w10,w1,w2,w3,w11,w0,w9],[1,2,3,5,8,9,14,25,27,28,29,36,45,87,93]),([w16,w4,w2,w117,w0,w5],[3,5,14,17,20,29,86,99,115]),([w1,w4,w20,w3,w136,w5],[3,9,20,41,88,99,188]),([w1,w4,w20,w41,w0,w5],[3,9,20,41,88,99,188]),([w1,w19,w4,w3,w35,w0,w5],[3,7,8,23,25,28,33,87,166]),([w21,w98,w1,w4,w2,w3,w0],[2,3,6,14,20,22,23,24,32,89,99,120,0])]
noncomputable def stop_G6x49:=[([w1,w8,w2,w284,w11,w0,w5],[2,3,9,12,19,41,42,86,87,89]),([w98,w1,w2,w11,w0,w9,w7],[2,3,6,14,18,20,22,23,28,36,43,89,0]),([w16,w8,w2,w3,w14,w0],[3,4,5,8,14,20,24,29,34,44,86,89,99]),([w97,w1,w8,w20,w3,w0,w5],[3,4,8,17,25,27,29,32,33,34,38,44,85,89]),([w21,w45,w1,w49,w2,w3,w0],[2,3,6,14,20,22,23,25,31,32,89,0]),([w24,w25,w1,w4,w3,w0,w9],[2,3,4,23,27,93,99,107,232,0]),([w21,w25,w1,w4,w3,w0,w9],[1,2,3,4,23,27,87,93,99,107,0]),([w305,w25,w1,w4,w3,w0,w9],[1,3,4,23,27,73,87,93,99,266,0]),([w304,w25,w1,w4,w3,w0,w9],[2,3,4,23,27,99,107,166,232,273,0])]
noncomputable def stop_G6x50:=[([w1,w4,w2,w41,w38,w0],[1,3,6,13,17,36,38,86,87,88]),([w56,w1,w4,w3,w33,w0,w61],[2,3,4,5,20,23,25,27,28,29,37,87,166]),([w1,w4,w2,w41,w33,w0],[1,2,3,5,6,13,14,37,87,88,0]),([w1,w4,w156,w2,w0,w9,w7],[1,3,6,17,23,24,38,41,87,96,115]),([w25,w44,w1,w4,w0,w9,w7],[1,2,3,4,5,6,12,13,19,20,23,24,29,31,41,61,87]),([w16,w8,w2,w23,w3,w0,w5],[3,4,8,13,17,24,27,32,34,41,89,93,99,100,0]),([w53,w4,w2,w35,w0,w5],[2,3,6,9,14,17,36,87,88,89]),([w1,w4,w94,w35,w0,w5],[1,3,9,12,20,25,30,85,87,88]),([w1,w4,w2,w35,w43,w5],[2,3,6,9,17,23,69,87,88,89]),([w1,w8,w2,w110,w0,w7,w5],[1,3,12,13,19,20,23,29,33,42,86,87]),([w228,w1,w4,w72,w2,w3,w0],[8,9,14,17,34,38,87,89,93,0]),([w1,w39,w4,w2,w50,w0,w5],[3,5,7,8,14,19,20,23,41,86,88,188]),([w1,w47,w4,w2,w3,w9,w7],[2,3,6,14,20,23,25,28,36,87,89,99]),([w1,w39,w2,w110,w0,w7,w5],[2,3,5,6,12,14,19,23,28,29,46,115,188])]
noncomputable def stop_G6x51:=[([w25,w1,w4,w11,w0,w9,w7],[1,2,3,5,6,9,13,14,18,20,23,28,29,31,48,93,0]),([w36,w16,w8,w2,w3,w0,w5],[3,4,8,14,17,19,24,25,29,34,36,38,41,89,99]),([w51,w8,w2,w3,w0,w15,w5],[1,3,5,14,17,19,20,24,27,34,93,99,0]),([w175,w1,w8,w2,w3,w0,w5],[3,9,17,24,25,27,32,34,38,40,85,93,99,166,0]),([w1,w19,w4,w3,w0,w298,w5],[2,3,5,20,23,24,28,29,41,85,86,87,188]),([w25,w28,w1,w4,w3,w0,w9],[1,2,3,4,5,23,24,27,99,107,232])]
noncomputable def stop_G6x52:=[([w141,w16,w8,w2,w3,w0,w5],[1,4,5,8,9,17,25,27,29,34,41,58,100,0]),([w1,w8,w20,w3,w0,w22,w5],[3,20,33,34,38,86,99,166]),([w205,w1,w4,w3,w0,w121,w5],[1,2,3,4,14,23,27,87,99,107,232]),([w25,w1,w4,w3,w0,w9,w42],[2,3,14,23,25,27,166,232,273]),([w30,w1,w4,w3,w0,w9,w42],[2,3,6,20,23,27,99,232,273])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BN (BL stop_G6x6) (BL stop_G6x7)))) (BN (BL stop_G6x8) (BN (BL stop_G6x9) (BN (BL stop_G6x10) (BL stop_G6x11))))) (BN (BN (BN (BL stop_G6x12) (BL stop_G6x13)) (BN (BN (BL stop_G6x14) (BL stop_G6x15)) (BN (BL stop_G6x16) (BL stop_G6x17)))) (BN (BN (BL stop_G6x18) (BN (BL stop_G6x19) (BL stop_G6x20))) (BN (BN (BL stop_G6x21) (BL stop_G6x22)) (BN (BL stop_G6x23) (BL stop_G6x24)))))) (BN (BN (BN (BN (BN (BL stop_G6x25) (BL stop_G6x26)) (BN (BL stop_G6x27) (BL stop_G6x28))) (BN (BN (BL stop_G6x29) (BL stop_G6x30)) (BL stop_G6x31))) (BN (BN (BN (BL stop_G6x32) (BL stop_G6x33)) (BN (BL stop_G6x34) (BL stop_G6x35))) (BN (BL stop_G6x36) (BN (BL stop_G6x37) (BL stop_G6x38))))) (BN (BN (BN (BN (BL stop_G6x39) (BL stop_G6x40)) (BL stop_G6x41)) (BN (BN (BL stop_G6x42) (BL stop_G6x43)) (BL stop_G6x44))) (BN (BN (BN (BL stop_G6x45) (BL stop_G6x46)) (BN (BL stop_G6x47) (BL stop_G6x48))) (BN (BN (BL stop_G6x49) (BL stop_G6x50)) (BN (BL stop_G6x51) (BL stop_G6x52)))))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x14 : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x15 : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x16 : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x17 : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x18 : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x19 : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x20 : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x21 : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x22 : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x23 : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x24 : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x25 : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x26 : K true stop_T stop_t 5 stop_D5 stop_G6x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x27 : K true stop_T stop_t 5 stop_D5 stop_G6x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x28 : K true stop_T stop_t 5 stop_D5 stop_G6x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x29 : K true stop_T stop_t 5 stop_D5 stop_G6x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x30 : K true stop_T stop_t 5 stop_D5 stop_G6x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x31 : K true stop_T stop_t 5 stop_D5 stop_G6x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x32 : K true stop_T stop_t 5 stop_D5 stop_G6x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x33 : K true stop_T stop_t 5 stop_D5 stop_G6x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x34 : K true stop_T stop_t 5 stop_D5 stop_G6x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x35 : K true stop_T stop_t 5 stop_D5 stop_G6x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x36 : K true stop_T stop_t 5 stop_D5 stop_G6x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x37 : K true stop_T stop_t 5 stop_D5 stop_G6x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x38 : K true stop_T stop_t 5 stop_D5 stop_G6x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x39 : K true stop_T stop_t 5 stop_D5 stop_G6x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x40 : K true stop_T stop_t 5 stop_D5 stop_G6x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x41 : K true stop_T stop_t 5 stop_D5 stop_G6x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x42 : K true stop_T stop_t 5 stop_D5 stop_G6x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x43 : K true stop_T stop_t 5 stop_D5 stop_G6x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x44 : K true stop_T stop_t 5 stop_D5 stop_G6x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x45 : K true stop_T stop_t 5 stop_D5 stop_G6x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x46 : K true stop_T stop_t 5 stop_D5 stop_G6x46 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x47 : K true stop_T stop_t 5 stop_D5 stop_G6x47 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x48 : K true stop_T stop_t 5 stop_D5 stop_G6x48 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x49 : K true stop_T stop_t 5 stop_D5 stop_G6x49 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x50 : K true stop_T stop_t 5 stop_D5 stop_G6x50 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x51 : K true stop_T stop_t 5 stop_D5 stop_G6x51 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C6x52 : K true stop_T stop_t 5 stop_D5 stop_G6x52 = true := by decide +kernel
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LL stop_B stop_W stop_I5 stop_C6x5)) (LN (LL stop_B stop_W stop_I5 stop_C6x6) (LL stop_B stop_W stop_I5 stop_C6x7)))) (LN (LL stop_B stop_W stop_I5 stop_C6x8) (LN (LL stop_B stop_W stop_I5 stop_C6x9) (LN (LL stop_B stop_W stop_I5 stop_C6x10) (LL stop_B stop_W stop_I5 stop_C6x11))))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x12) (LL stop_B stop_W stop_I5 stop_C6x13)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x14) (LL stop_B stop_W stop_I5 stop_C6x15)) (LN (LL stop_B stop_W stop_I5 stop_C6x16) (LL stop_B stop_W stop_I5 stop_C6x17)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x18) (LN (LL stop_B stop_W stop_I5 stop_C6x19) (LL stop_B stop_W stop_I5 stop_C6x20))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x21) (LL stop_B stop_W stop_I5 stop_C6x22)) (LN (LL stop_B stop_W stop_I5 stop_C6x23) (LL stop_B stop_W stop_I5 stop_C6x24)))))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x25) (LL stop_B stop_W stop_I5 stop_C6x26)) (LN (LL stop_B stop_W stop_I5 stop_C6x27) (LL stop_B stop_W stop_I5 stop_C6x28))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x29) (LL stop_B stop_W stop_I5 stop_C6x30)) (LL stop_B stop_W stop_I5 stop_C6x31))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x32) (LL stop_B stop_W stop_I5 stop_C6x33)) (LN (LL stop_B stop_W stop_I5 stop_C6x34) (LL stop_B stop_W stop_I5 stop_C6x35))) (LN (LL stop_B stop_W stop_I5 stop_C6x36) (LN (LL stop_B stop_W stop_I5 stop_C6x37) (LL stop_B stop_W stop_I5 stop_C6x38))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x39) (LL stop_B stop_W stop_I5 stop_C6x40)) (LL stop_B stop_W stop_I5 stop_C6x41)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x42) (LL stop_B stop_W stop_I5 stop_C6x43)) (LL stop_B stop_W stop_I5 stop_C6x44))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x45) (LL stop_B stop_W stop_I5 stop_C6x46)) (LN (LL stop_B stop_W stop_I5 stop_C6x47) (LL stop_B stop_W stop_I5 stop_C6x48))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x49) (LL stop_B stop_W stop_I5 stop_C6x50)) (LN (LL stop_B stop_W stop_I5 stop_C6x51) (LL stop_B stop_W stop_I5 stop_C6x52)))))))
noncomputable def stop_G7x0:=[([w17,w10,w1,w2,w3,w0,w104,w5],[3,6,14,20,24,27,32,36,37,38,60,86,89,120,166]),([w44,w180,w1,w4,w2,w3,w0,w5],[3,4,17,25,31,33,36,37,38,61,86,90,93,99,166]),([w36,w1,w8,w2,w3,w0,w5],[3,4,8,17,19,23,24,25,27,29,34,36,38,40,41,89,99,100,116,197,0]),([w62,w1,w8,w2,w3,w0,w15],[3,4,8,9,14,17,19,23,24,25,26,27,29,34,38,41,87,89,99,0]),([w27,w10,w1,w19,w4,w3,w0,w5],[3,14,20,23,25,28,29,32,34,37,86,87,93,188,0]),([w1,w4,w2,w3,w0,w9,w61],[1,3,6,7,14,23,24,25,28,41,87,88,93,115,0]),([w1,w4,w2,w3,w0,w7,w138,w5],[1,2,3,5,6,14,20,23,24,28,32,36,86,87,88,89,93,188,0]),([w98,w1,w4,w2,w3,w0,w9],[2,3,4,6,8,9,14,20,23,24,25,28,32,45,88,89,93,96,99,120,123,166,0]),([w25,w1,w4,w3,w0,w9],[2,3,4,5,6,8,9,14,20,23,25,27,29,107,123,166,232,267,0]),([w142,w1,w4,w2,w3,w14,w0],[2,3,8,9,25,26,32,41,89,93,96,166])]
noncomputable def stop_G7x1:=[([w24,w1,w8,w2,w3,w0,w15],[3,4,8,14,17,19,23,24,25,26,29,30,38,41,89,99,0]),([w1,w4,w2,w3,w0,w296,w7,w5],[2,3,4,6,8,14,23,27,32,87,89,93,99]),([w1,w4,w2,w3,w0,w9,w138],[2,3,4,6,8,9,14,23,24,25,28,32,36,59,87,88,89,93,166])]
noncomputable def stop_G7x2:=[([w24,w1,w4,w2,w11,w7,w5],[1,3,5,9,13,14,17,20,28,31,37,38,50,86,87,88,99,0]),([w21,w1,w4,w2,w11,w0,w7],[1,2,3,5,6,13,14,20,22,29,36,46,87,88,89,99,123,128,0]),([w27,w1,w4,w2,w38,w11,w0,w5],[1,3,5,9,13,17,19,28,29,33,34,36,38,86,87,88]),([w124,w1,w4,w2,w3,w0,w5],[1,2,3,4,5,14,19,27,32,34,36,37,49,86,87,89,95,0]),([w1,w4,w156,w2,w3,w14,w0],[3,5,7,8,14,22,25,41,86,87,98,100,166]),([w105,w122,w1,w4,w2,w3,w0,w5],[1,3,7,8,17,25,28,29,86,93,99])]
noncomputable def stop_G7x3:=[([w1,w8,w2,w3,w38,w11,w0,w5],[1,3,5,9,17,25,28,33,34,38,86,87,93]),([w24,w1,w4,w2,w3,w38,w0],[1,3,5,17,19,25,26,29,33,34,38,50,86,87,88,100,0]),([w24,w1,w4,w2,w3,w33,w0],[1,2,3,4,5,6,9,14,23,32,34,37,49,87,88,90,93,0]),([w17,w1,w8,w2,w3,w14,w0],[3,4,8,14,17,19,20,25,27,38,41,44,59,86,87,89,93,96,99,166,0]),([w17,w10,w1,w2,w3,w64,w0,w5],[1,2,3,8,17,20,23,25,27,34,36,41,86,87,93]),([w17,w124,w1,w4,w2,w3,w0,w5],[1,3,17,19,20,32,34,38,85,86,87,88,89,93]),([w16,w32,w4,w2,w3,w0,w5],[3,7,8,9,14,25,30,86,88,89,94,99,115,0]),([w16,w8,w4,w2,w3,w0,w5],[2,3,4,8,9,17,29,31,33,34,41,88,89,99,100,103,186]),([w1,w4,w2,w12,w3,w0,w22],[3,4,5,6,17,25,88,94,99,115,188]),([w1,w4,w2,w60,w3,w0,w22],[3,4,5,17,23,24,25,34,88,115,196]),([w1,w4,w2,w3,w14,w0,w22],[3,4,17,20,24,34,88,93,94,99,104,115,188,0]),([w1,w4,w2,w3,w0,w103,w202,w5],[1,3,17,20,23,24,28,37,88,93,115,188,212,0]),([w1,w4,w2,w23,w35,w0,w5],[1,3,5,9,17,20,23,25,27,28,33,38,87,88,93,115,0]),([w105,w1,w8,w2,w3,w14,w0],[3,4,5,8,14,20,24,25,26,28,29,38,44,59,86,89,99]),([w1,w4,w2,w23,w64,w0,w5],[1,2,3,9,17,20,23,25,28,33,40,49,87,88,93,100,115,0]),([w10,w1,w4,w2,w23,w0,w7,w5],[1,2,3,5,9,13,14,17,19,20,23,29,31,86,87,99,115,0]),([w45,w1,w4,w2,w23,w0,w7,w5],[1,3,5,6,9,13,14,19,20,23,29,32,33,34,38,49,50,86,99,115,0]),([w1,w4,w2,w23,w14,w0,w7],[1,2,3,5,6,9,14,19,20,27,29,32,87,99,115]),([w18,w1,w4,w2,w0,w9,w7,w5],[1,3,5,9,13,17,23,24,38,87,88,96,0]),([w21,w1,w4,w2,w41,w0,w7],[1,2,3,5,6,14,23,29,41,87,88,99,0]),([w52,w1,w4,w420,w2,w3,w5],[3,5,6,13,14,19,28,29,34,99,115,188,0]),([w52,w1,w398,w4,w2,w3,w5],[3,5,6,9,20,25,28,29,99,115,166,188]),([w1,w4,w2,w23,w14,w0,w42],[1,2,3,5,6,8,20,23,27,50,51,77,93,96,99]),([w1,w71,w2,w3,w14,w0],[1,2,3,6,8,20,22,25,26,27,32,41,96,99,0]),([w321,w1,w4,w2,w3,w0],[2,3,4,6,8,9,10,14,27,86,87,89,94,99])]
noncomputable def stop_G7x4:=[([w17,w1,w4,w2,w3,w0,w9],[2,3,4,6,9,14,25,32,88,89,94,96,166,0]),([w73,w1,w4,w2,w3,w0,w22],[2,3,4,6,8,9,23,25,29,41,88,89,93,99,115,196]),([w62,w1,w4,w20,w3,w0,w5],[2,3,4,5,9,19,25,34,88,94,99,115,194,196,0]),([w1,w4,w2,w3,w454,w0,w5],[3,4,14,17,28,29,31,36,38,61,86,103,115,166]),([w26,w1,w154,w2,w3,w0,w5],[3,5,6,14,20,25,29,99,115,188]),([w26,w1,w58,w2,w3,w0,w5],[2,3,4,5,8,14,19,24,25,27,29,32,86,99,120]),([w92,w1,w4,w2,w3,w7,w5],[2,3,4,6,8,14,17,23,24,28,29,31,36,89,99,0]),([w145,w1,w4,w2,w3,w0,w5],[2,3,4,6,8,17,20,23,24,25,29,31,33,34,39,44,86,87,89,150,227,228,0]),([w371,w1,w4,w2,w3,w0,w5],[3,5,6,14,20,23,94,99,115,188]),([w127,w1,w4,w2,w3,w0,w5],[2,3,4,8,9,14,17,20,23,25,32,37,39,81,89,93,99,120,166,0]),([w1,w256,w4,w2,w3,w0,w9],[3,6,7,8,9,14,23,24,25,26,28,29,44,59,88,89,93,96,123,166,0]),([w307,w1,w4,w2,w3,w0,w9],[2,3,4,6,8,9,14,23,24,25,26,27,28,29,44,45,87,88,89,93,166]),([w370,w1,w4,w2,w3,w0,w5],[1,3,7,8,17,20,25,37,81,86,88,90,93,95,99]),([w312,w1,w154,w2,w3,w0,w5],[3,5,6,14,20,25,29,99,115,188])]
noncomputable def stop_G7x5:=[([w1,w4,w2,w3,w0,w199],[2,3,4,6,9,14,16,18,20,23,24,25,27,85,87,88,93,94,96,97,0]),([w1,w4,w2,w3,w461,w0,w5],[2,3,6,14,17,19,20,25,32,34,35,85,87,88,90,93,100]),([w1,w4,w2,w3,w464,w0,w5],[1,2,3,8,17,20,25,86,87,88,90,93,100]),([w1,w4,w2,w31,w0,w7,w5],[2,3,4,6,14,17,23,28,29,88,89,99,0]),([w1,w4,w2,w3,w108,w7,w5],[2,3,6,13,14,17,23,28,88,89,99,0]),([w56,w1,w4,w3,w33,w0,w5],[2,3,4,8,9,14,17,20,23,25,27,32,37,87,93,166,0]),([w44,w1,w4,w2,w0,w9,w7,w5],[1,3,6,12,13,17,19,20,23,24,38,87,99,115,0]),([w1,w4,w2,w3,w88,w0,w5],[1,3,4,8,14,17,23,25,27,37,81,93,95,99,0]),([w128,w1,w4,w2,w3,w0,w5],[2,3,7,8,14,19,32,86,88,89,94,99,115]),([w57,w1,w32,w4,w3,w0,w5],[2,3,5,7,8,9,14,20,23,24,25,32,62,99,134,166,0]),([w16,w4,w2,w3,w0,w22,w5],[2,3,4,5,17,19,24,31,33,34,88,94,99,100,115,150,186,188,189,0]),([w77,w16,w4,w3,w0,w5],[3,5,14,17,19,20,29,30,31,33,34,36,58,86,88,100,101,115,150,190,0]),([w28,w1,w4,w20,w3,w0,w5],[3,19,34,41,94,99,115,188]),([w91,w1,w4,w20,w3,w0,w5],[1,3,4,8,9,14,20,22,25,29,32,33,34,38,85,99,100,115,188,0]),([w24,w1,w4,w20,w3,w0,w5],[1,3,4,5,19,25,88,94,99,100,115,188,0]),([w1,w4,w2,w3,w451,w0,w5],[3,4,5,17,23,24,31,34,88,115,196]),([w1,w4,w2,w3,w453,w0,w5],[3,9,13,14,17,23,33,34,36,37,38,81,93,115,166]),([w26,w57,w1,w4,w3,w0,w5],[2,3,5,6,9,14,17,20,23,25,63,85,115,166]),([w1,w4,w2,w3,w463,w0,w5],[2,3,5,6,14,20,23,32,81,88,99,196]),([w1,w4,w2,w3,w280,w0,w5],[2,3,4,6,14,17,23,29,32,81,88,89,99]),([w57,w1,w8,w4,w3,w0,w5],[1,3,8,9,14,17,20,23,25,34,38,87,93,98,99,115,0]),([w1,w8,w4,w2,w3,w0,w42,w5],[1,3,8,14,17,20,23,25,38,87,88,93,99,100,0]),([w1,w8,w2,w3,w14,w0,w81],[3,4,6,8,20,24,25,27,28,29,34,59,72,93,99,188,196]),([w18,w1,w4,w2,w3,w0,w9],[1,3,7,14,17,20,25,41,87,88,93]),([w30,w1,w4,w23,w3,w0,w5],[3,4,8,14,23,25,27,87,95,99,166,0]),([w1,w401,w4,w2,w3,w0,w42,w5],[1,3,7,8,14,17,20,23,25,28,29,41,86,88,93])]
noncomputable def stop_G7x6:=[([w16,w4,w2,w60,w3,w0,w5],[3,5,7,17,18,24,25,34,41,58,62,88,100,103,0]),([w16,w4,w2,w12,w3,w0,w5],[3,4,5,17,25,29,86,88,94,99,103]),([w16,w4,w2,w3,w14,w0,w5],[3,4,5,17,19,20,24,34,86,88,94,99,101,115,0]),([w1,w4,w20,w23,w3,w0,w5],[3,4,8,9,16,25,29,32,34,36,38,51,58,85,88,94,95,99,115,166,196,0]),([w1,w4,w261,w2,w3,w0,w5],[1,2,3,5,6,9,19,25,32,33,34,41,89,99,115]),([w10,w1,w152,w2,w3,w0,w5],[1,3,7,8,17,20,24,25,28,29,32,86,88,93,99]),([w1,w4,w409,w2,w3,w0,w5],[3,4,8,17,25,29,33,34,38,41,87,88,89,93,196]),([w1,w4,w260,w2,w3,w0,w5],[3,4,8,17,23,25,33,34,81,88,93,99,196]),([w30,w122,w1,w4,w3,w0,w5],[1,3,7,8,14,25,27,29,36,86,87,93,99])]
noncomputable def stop_G7x7:=[([w150,w16,w4,w2,w3,w0,w5],[1,6,17,19,20,31,33,34,44,58,86,88,99,100,115,150,0])]
noncomputable def stop_G7x8:=[([w1,w4,w2,w11,w0,w40,w5],[2,3,5,9,14,17,18,19,20,24,33,34,35,86,89,90]),([w1,w8,w2,w3,w11,w0,w82,w5],[2,3,5,6,9,17,23,24,33,34,38,86,89,90,99,100,0]),([w1,w4,w2,w3,w0,w481,w5],[2,3,4,14,16,17,18,20,23,24,86,87,88,93,94,95,115]),([w212,w1,w4,w2,w3,w38,w0,w5],[1,3,5,9,17,23,27,29,33,34,38,86,87,88,93,100,0]),([w1,w4,w2,w3,w0,w201,w5],[2,3,4,16,17,23,25,27,28,37,40,85,87,88,93,94,95,115,159]),([w1,w4,w2,w3,w0,w487,w5],[1,2,3,16,17,20,23,27,41,61,86,87]),([w1,w4,w2,w88,w31,w0,w5],[1,3,4,8,12,14,15,17,23,37,93,99,0]),([w1,w8,w2,w3,w35,w0,w15,w5],[3,4,5,8,14,17,23,24,25,28,29,33,34,36,38,44,87,89,99,0]),([w1,w8,w2,w60,w3,w0,w15,w5],[3,4,8,14,17,19,23,24,25,27,28,29,34,38,39,41,87,89,99,116,0]),([w1,w133,w2,w3,w0,w15,w5],[3,5,9,14,17,19,23,28,38,88,89,99,0]),([w1,w4,w2,w3,w0,w494,w5],[1,3,5,6,14,19,20,33,38,44,88,94,99]),([w1,w4,w2,w3,w0,w203,w5],[2,3,5,6,14,17,20,23,24,25,28,33,34,44,51,81,85,88,100,166]),([w1,w4,w2,w3,w0,w496,w5],[2,3,6,9,17,23,24,25,87,89,94,99])]
noncomputable def stop_G7x9:=[([w74,w1,w4,w2,w3,w38,w0,w5],[1,3,5,9,10,17,19,20,25,28,29,36,38,86,87,88,89,0]),([w123,w17,w1,w4,w2,w3,w0,w5],[2,3,4,5,17,23,32,36,86,87,88,89,93,0]),([w62,w16,w4,w2,w3,w0],[2,3,4,5,9,14,17,25,29,32,34,35,36,88,94,99,100,115,0]),([w1,w4,w2,w3,w136,w15,w5],[3,5,6,19,20,28,31,41,88,99,188,0]),([w1,w4,w2,w41,w0,w15,w5],[3,5,6,19,20,31,41,88,99,188,0]),([w112,w1,w4,w3,w0,w103,w5],[3,4,5,8,14,20,23,25,27,29,37,86,166,211,0]),([w10,w1,w4,w2,w3,w0,w9,w7],[2,3,4,6,8,9,13,14,20,23,25,32,87,88,89,93,96,120,123,0]),([w45,w1,w4,w2,w3,w0,w9,w5],[2,3,4,6,9,17,23,24,25,31,39,49,86,87,89,93,174,0]),([w21,w45,w1,w4,w2,w3,w0],[2,3,4,5,6,14,20,22,23,25,32,34,73,87,88,89,262,263,0])]
noncomputable def stop_G7x10:=[([w1,w8,w2,w11,w0,w7,w5],[1,3,5,9,12,13,17,20,23,29,33,36,38,41,42,86,87,89,90,114,0]),([w27,w10,w1,w2,w11,w0,w5],[1,2,3,5,9,11,12,13,14,19,20,23,28,29,30,36,86,87]),([w1,w39,w2,w11,w0,w7,w5],[2,3,6,9,10,11,13,14,15,17,18,20,23,24,28,36,43,47,88,89,0]),([w140,w1,w4,w2,w0,w7,w5],[1,2,3,6,9,12,14,17,18,20,22,23,86,87,88,99,126]),([w27,w1,w4,w2,w38,w0,w5],[1,3,5,17,19,23,28,29,33,34,38,86,87,88,126]),([w169,w74,w1,w4,w2,w3,w0,w5],[1,2,3,5,6,9,17,20,25,29,36,86,88,89]),([w17,w45,w1,w2,w3,w0,w5],[2,3,6,14,17,20,23,24,31,32,34,39,49,55,88,89,100,174]),([w16,w4,w20,w3,w0,w5],[2,3,4,5,14,17,19,24,31,33,34,44,88,94,100,115,150,187,188,0]),([w73,w36,w1,w4,w2,w3,w0,w5],[2,3,4,6,8,19,25,29,31,34,41,88,89,100,103,116,196]),([w221,w10,w1,w2,w3,w0,w5],[3,5,14,20,23,25,27,29,37,86,87,166,188]),([w105,w10,w1,w2,w3,w0,w5],[1,3,7,8,17,20,24,25,27,37,86,90,93,99]),([w341,w1,w4,w2,w0,w5],[2,3,6,9,12,14,27,44,86,89,94,99,115]),([w1,w4,w187,w2,w0,w7,w5],[1,2,3,5,6,13,19,31,39,41,86,87,88,188,0]),([w1,w80,w2,w3,w0,w7,w5],[2,3,6,14,17,20,23,27,29,87,89,99,0]),([w1,w184,w2,w3,w0,w7,w5],[2,3,6,17,20,23,25,27,29,41,87,89,99,0]),([w51,w4,w2,w3,w14,w0,w5],[1,3,5,17,20,23,27,29,87,93,99,0]),([w18,w1,w4,w2,w0,w42,w5],[1,3,8,17,23,38,51,87,93,273])]
noncomputable def stop_G7x11:=[([w51,w32,w4,w2,w3,w0,w5],[3,6,7,8,9,14,20,23,24,25,32,62,93,99,134,0]),([w51,w8,w4,w2,w3,w0,w5],[1,3,5,14,16,17,20,23,34,38,87,93,99,115,0]),([w224,w1,w4,w2,w0,w7,w5],[1,3,5,6,13,14,19,29,38,44,87,88,99,100]),([w28,w1,w39,w4,w2,w3,w0,w5],[3,6,7,8,14,23,28,88,89,115,188]),([w24,w1,w39,w4,w2,w3,w7,w5],[2,3,6,7,8,14,17,20,23,25,26,28,50,86,89,93,94,99,134,0]),([w21,w1,w39,w4,w2,w3,w0,w5],[2,3,6,7,8,17,19,23,24,25,37,39,40,47,76,87,89,99,241,0]),([w24,w1,w39,w4,w2,w3,w0,w5],[3,7,8,14,20,23,86,89,93,94,134,188,0])]
noncomputable def stop_G7x12:=[([w10,w1,w4,w2,w3,w31,w0,w5],[1,3,7,8,17,25,37,86,88,90,93,99,134,0]),([w247,w16,w4,w2,w3,w0,w5],[1,3,4,5,17,24,31,34,44,64,88,94,100,103,150,0]),([w1,w8,w2,w3,w0,w22,w15,w5],[3,4,17,19,33,34,38,86,89,93,99,0]),([w62,w36,w1,w4,w2,w3,w0],[3,4,5,17,25,29,34,36,88,115,196,0]),([w92,w1,w4,w2,w3,w35,w0,w5],[2,3,4,6,8,14,17,23,27,29,33,34,86,89,90]),([w1,w4,w2,w3,w0,w9,w7,w90],[1,2,3,5,6,14,20,23,27,29,31,39,87,88,93,96,99]),([w10,w1,w4,w2,w3,w104,w7,w5],[2,3,14,20,23,31,32,37,86,89,93,99,188,245,0]),([w10,w1,w4,w2,w3,w50,w0,w5],[1,3,5,7,8,14,17,23,25,32,37,41,86,88,93,99,241,0]),([w1,w71,w4,w2,w3,w14,w0],[2,3,6,20,22,25,26,28,29,32,70,89,96,99])]
noncomputable def stop_G7x13:=[([w180,w1,w4,w2,w3,w11,w0,w5],[1,3,5,9,17,23,25,33,37,38,86,90,93,99]),([w44,w1,w4,w2,w0,w42,w5],[1,2,3,4,12,17,23,24,31,41,61,86,87,93,96]),([w16,w4,w2,w3,w0,w5,w61],[1,3,5,6,9,14,20,25,29,33,44,51,88,89,94,99,100,0]),([w97,w1,w8,w2,w3,w0,w15,w5],[3,4,8,17,23,25,27,28,29,32,33,34,38,39,41,87,89,99,0]),([w207,w1,w4,w2,w3,w0,w22,w5],[1,3,4,8,17,20,23,25,27,34,88,93,100,115]),([w389,w4,w2,w3,w0,w5],[1,3,4,8,14,17,19,20,23,25,27,34,88,94,99,100,115,196]),([w1,w19,w47,w4,w3,w0,w5],[1,3,4,5,8,20,23,24,30,32,36,37,87,99,100,188,0])]
noncomputable def stop_G7x14:=[([w251,w4,w2,w3,w0,w5],[2,3,4,6,14,17,19,25,33,34,36,43,44,88,94,100,103,135,0]),([w1,w4,w267,w3,w0,w5],[1,3,4,5,20,23,29,31,34,35,38,44,86,87,88,95,100]),([w46,w4,w2,w3,w0,w5],[2,3,4,6,9,14,17,20,25,29,31,34,36,88,89,94,115,149,150,0]),([w17,w10,w1,w19,w3,w0,w5],[2,3,4,8,17,20,25,27,29,30,32,34,36,37,86,87,93,166,0]),([w1,w32,w4,w2,w3,w0,w22],[2,3,7,8,17,20,30,88,89,93,99,100,115,0]),([w18,w16,w4,w2,w3,w0,w5],[1,3,4,9,14,17,22,24,25,34,43,44,86,88,89,93,99,103,150,0]),([w1,w8,w4,w2,w3,w0,w22],[3,4,8,17,24,25,29,33,34,38,41,88,89,93,100,115,166]),([w30,w1,w4,w3,w0,w15,w5],[2,3,4,5,8,18,19,24,27,28,29,86,87,95,99,107,0]),([w1,w8,w100,w2,w3,w0,w5],[1,3,4,17,19,23,24,29,31,33,34,38,41,61,88,99,100,116]),([w1,w19,w4,w3,w0,w7,w5],[2,3,4,5,8,13,14,17,20,23,25,27,29,31,73,85,86,87,93,98,150,188,238,0]),([w18,w1,w4,w267,w3,w0,w5],[3,5,7,20,22,23,25,29,87,88,166])]
noncomputable def stop_G7x15:=[([w17,w46,w4,w2,w3,w0,w5],[2,3,4,6,9,14,17,19,20,24,25,32,34,36,55,88,89,149,0]),([w17,w16,w4,w2,w3,w0,w5],[2,3,6,14,17,19,24,31,32,34,49,88,89,99,100,150,0]),([w10,w1,w4,w2,w31,w0,w5],[1,3,7,8,13,17,20,37,86,88,90,93,99,0]),([w10,w1,w20,w3,w0,w5],[2,3,4,5,8,9,14,20,24,25,27,32,37,99,100,120,194,196,0]),([w1,w4,w2,w3,w279,w118,w0,w5],[2,3,4,6,17,23,25,27,32,34,88,89,99,0]),([w10,w1,w4,w2,w50,w0,w5],[1,2,3,5,9,13,14,17,20,23,37,41,86,88,99,0])]
noncomputable def stop_G7x16:=[([w1,w8,w2,w3,w0,w301,w5],[3,4,8,9,17,19,23,24,25,27,28,29,33,34,38,39,41,43,44,85,87,89,100,116,0]),([w1,w8,w2,w3,w0,w40,w5],[3,4,8,17,19,23,24,29,34,38,43,44,49,85,87,89,93,116,120,154,0]),([w24,w17,w1,w4,w2,w3,w33,w0],[1,2,3,5,6,9,14,19,20,32,34,87,88,93]),([w18,w1,w8,w2,w3,w0,w15,w5],[1,3,9,14,17,19,24,25,27,29,34,38,87,93,99,0]),([w24,w1,w4,w2,w3,w9],[1,3,5,7,8,9,14,20,23,25,26,27,28,87,93,94,0]),([w25,w1,w4,w3,w0,w9,w7,w5],[2,3,4,13,17,20,23,25,27,87,99,107,0])]
noncomputable def stop_G7x17:=[([w21,w44,w1,w4,w2,w0,w7],[2,3,6,9,12,14,20,23,40,44,87,89,99,115]),([w128,w1,w2,w3,w0,w5],[2,3,6,7,8,9,14,19,27,32,88,94,99,115]),([w1,w71,w2,w3,w0,w15,w5],[2,3,6,17,19,25,28,34,86,89,99,103,0]),([w1,w80,w2,w3,w0,w15,w5],[2,3,4,5,8,14,17,19,29,86,87,89,90,99,0]),([w28,w1,w8,w4,w2,w3,w82,w5],[2,3,5,6,9,17,23,25,28,30,33,34,38,89,93,99]),([w28,w1,w19,w4,w3,w0,w5],[3,4,5,8,14,19,24,25,27,29,71,87,99,188,238]),([w59,w1,w19,w4,w3,w0,w5],[3,4,5,8,14,20,23,25,27,28,38,98,99,166]),([w1,w71,w2,w3,w0,w294,w5],[2,3,6,17,19,25,27,30,34,89,99,103,0])]
noncomputable def stop_G7x18:=[([w1,w4,w2,w11,w0,w137,w5],[1,2,3,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,81,84,85,86,87,88]),([w1,w4,w2,w11,w0,w42,w5],[1,3,5,9,12,17,18,20,22,25,28,38,41,51,86,87,88,90,93,0]),([w1,w4,w2,w3,w167,w0,w5],[1,2,3,4,5,8,18,19,27,28,29,34,86,87,0]),([w36,w1,w32,w4,w2,w3,w0,w5],[2,3,7,8,14,30,86,88,89,100,115]),([w36,w1,w8,w4,w2,w3,w0,w5],[3,4,8,17,24,29,31,34,38,41,88,89,100,103]),([w97,w92,w1,w4,w2,w3,w0,w5],[2,3,4,6,8,23,29,32,33,34,39,44,86,89,90,115,0]),([w97,w1,w8,w4,w2,w3,w14,w0],[3,4,8,14,17,23,25,32,33,38,41,59,86,87,93,115,166,0]),([w1,w4,w2,w277,w0,w7,w5],[2,3,5,9,14,17,28,29,39,88,89,99]),([w10,w1,w4,w2,w3,w0,w298,w5],[2,3,6,14,20,23,24,25,28,32,37,86,87,89,90,120,188,240,241,0]),([w1,w4,w2,w109,w0,w7,w5],[3,5,6,14,19,28,29,88,89,99,188]),([w45,w1,w4,w2,w3,w0,w5,w61],[1,3,5,6,7,9,14,31,44,86,88,89,217]),([w1,w4,w191,w3,w0,w5],[1,2,3,9,18,20,25,27,29,73,95,99,232,273]),([w18,w1,w4,w191,w3,w0,w5],[3,4,8,23,25,27,29,87,99,166]),([w105,w1,w4,w2,w3,w0,w42,w5],[1,3,5,7,8,17,25,28,41,86,93,99])]
noncomputable def stop_G7x19:=[([w1,w8,w2,w3,w11,w0,w7,w5],[3,4,5,8,17,23,25,27,29,36,38,41,86,87,89,90,0]),([w1,w4,w2,w3,w0,w489,w5],[1,2,3,4,8,17,20,23,24,31,37,81,86,88,93,99]),([w1,w4,w2,w3,w471,w0,w5],[1,3,7,8,17,26,27,29,30,31,93,99,134]),([w1,w4,w2,w3,w0,w493,w5],[2,3,4,6,8,9,17,25,29,34,41,81,88,89,90,99,100]),([w1,w4,w2,w3,w0,w22,w61],[1,3,5,6,17,20,23,25,28,33,38,40,86,88,93,99,115]),([w1,w4,w2,w3,w462,w0,w5],[2,3,6,9,17,25,27,32,34,89,99,217]),([w1,w4,w2,w35,w0,w7,w5],[2,3,6,12,14,17,18,20,23,25,33,69,85,87,88,89,93,99,126]),([w223,w1,w8,w4,w2,w3,w0,w5],[3,4,8,9,14,17,23,24,25,29,31,34,38,41,59,88,89,99,115]),([w1,w4,w2,w3,w0,w498,w5],[1,3,5,6,7,14,23,25,32,41,86,87,88,94,99]),([w1,w4,w2,w3,w0,w497,w5],[2,3,4,6,14,17,23,29,87,88,89,94,99]),([w1,w47,w4,w2,w3,w64,w0,w5],[1,2,3,5,8,14,20,23,30,32,36,37,86,87,88,196,0]),([w1,w4,w2,w3,w470,w0,w5],[1,3,4,8,13,17,23,38,87,90,93,99,100]),([w1,w4,w2,w3,w459,w0,w5],[2,3,5,17,20,25,37,86,87,90,95,166]),([w1,w4,w2,w3,w136,w7,w5],[1,2,3,5,6,7,13,14,20,23,28,44,86,87,88,99]),([w1,w4,w2,w41,w0,w7,w5],[1,3,5,6,14,23,29,38,44,86,87,88,99,0])]
noncomputable def stop_G7x20:=[([w1,w4,w2,w3,w33,w11,w0,w5],[1,3,5,7,17,25,32,37,87,88,90,93,0]),([w1,w4,w2,w11,w0,w9,w7,w5],[2,3,6,9,10,13,17,20,36,86,87,88,89,99,121,0]),([w1,w8,w20,w3,w0,w15,w5],[3,4,8,17,19,24,25,27,29,31,33,34,38,41,89,99,100,188,195,0]),([w26,w1,w8,w2,w3,w14,w0],[3,4,5,8,14,20,24,25,26,29,38,44,86,89,99,0]),([w26,w1,w4,w2,w117,w0,w5],[3,5,6,14,20,29,34,99,115,188]),([w21,w18,w1,w4,w2,w0,w7],[1,3,5,9,13,14,17,22,29,38,41,76,87,88,99]),([w1,w4,w2,w3,w0,w81,w7,w5],[2,3,4,5,8,14,17,24,28,32,81,86,88,89,93,99]),([w57,w1,w4,w3,w14,w0,w5],[2,3,5,20,23,27,29,87,95,99,166]),([w1,w4,w2,w3,w0,w81,w42,w5],[1,3,7,8,17,25,28,30,72,86,88,93,99])]
noncomputable def stop_G7x21:=[([w1,w4,w2,w3,w38,w35,w0,w5],[1,3,4,5,17,23,25,28,29,34,38,87,88,93]),([w1,w4,w2,w3,w33,w64,w0,w5],[1,3,7,17,20,23,25,28,37,87,88,93,0]),([w1,w8,w4,w2,w3,w14,w82],[3,4,8,9,17,23,25,26,28,33,34,38,41,88,89,93,99,115,166,0]),([w98,w1,w4,w2,w3,w0,w7,w5],[2,3,6,14,20,23,24,28,32,86,89,93,99,120,188,241,0]),([w126,w1,w4,w2,w3,w0,w7,w5],[1,2,3,4,5,6,23,32,41,61,86,87,88,99,188,0]),([w30,w1,w4,w3,w0,w7,w5],[2,3,4,14,17,20,23,27,28,29,61,85,86,99,107,0]),([w25,w1,w4,w3,w0,w7,w5],[2,3,4,13,14,17,20,23,25,27,29,61,73,87,99,107,123,166,267,0]),([w1,w4,w2,w3,w0,w9,w42,w5],[1,3,17,20,23,25,27,87,88,93,0]),([w30,w1,w4,w3,w0,w42,w5],[1,3,7,8,14,17,23,25,27,28,51,65,73,86,87,93,99,232,0])]
noncomputable def stop_G7x22:=[([w1,w8,w2,w3,w11,w14,w0],[1,3,4,5,8,9,17,25,27,28,29,33,38,41,44,86,87,89,100,118,0]),([w1,w4,w156,w2,w0,w7,w5],[1,3,5,9,13,17,19,20,23,31,38,41,86,87,115,0]),([w1,w32,w4,w2,w3,w0,w9],[2,3,6,7,8,9,14,23,25,30,62,88,89,93,96,99,0]),([w10,w1,w2,w23,w3,w0,w15,w5],[1,3,9,14,17,19,24,25,27,29,34,93,99,120,0]),([w26,w51,w4,w2,w3,w0,w5],[2,3,9,14,17,20,23,25,29,63,93,115,166]),([w1,w8,w4,w2,w3,w290,w0],[3,7,8,17,20,28,29,30,32,38,41,89,99,100]),([w1,w8,w4,w2,w3,w0,w9],[3,4,8,9,17,25,38,41,69,87,88,89,93,94,96,98,100,166,0]),([w1,w19,w4,w23,w3,w0,w5],[2,3,4,8,14,23,25,27,87,95,98,99,166,196,0]),([w1,w47,w4,w2,w3,w7,w5],[1,3,4,5,8,14,17,23,24,25,28,32,36,37,38,81,86,89,99,0]),([w1,w54,w4,w2,w3,w0,w5],[2,3,4,5,8,14,17,20,23,25,32,37,39,47,81,86,89,90,99,120,241,248,0]),([w1,w39,w4,w2,w3,w0,w9],[3,7,8,9,10,14,19,23,25,28,32,88,89,93,115,166,0]),([w1,w4,w2,w3,w9,w43],[2,3,4,6,9,20,23,25,27,30,41,61,87,94,96,166,0]),([w18,w1,w4,w2,w3,w196,w0],[2,3,8,14,17,23,25,87,93,99,273])]
noncomputable def stop_G7x23:=[([w1,w37,w47,w4,w2,w3,w0,w5],[2,3,7,8,14,17,20,36,81,86,89,93,100,0]),([w44,w1,w4,w2,w0,w40,w5],[2,3,4,5,9,12,14,17,19,34,44,49,86,87,89,90]),([w17,w1,w47,w4,w2,w3,w0,w5],[1,2,3,8,17,20,23,32,86,87,88,89,93,100,0]),([w1,w4,w2,w23,w31,w0,w5],[1,2,3,4,8,14,17,23,27,37,93,99,134,0]),([w85,w1,w4,w2,w0,w15,w5],[2,3,6,9,14,17,19,89,90,99,103,0]),([w16,w8,w2,w3,w0,w5],[1,3,4,8,9,17,24,25,27,29,33,34,38,41,89,99,100,186,0]),([w36,w1,w4,w2,w3,w0,w22,w5],[3,4,5,17,24,31,34,88,115,116,196,0]),([w10,w1,w2,w3,w164,w0,w5],[3,4,5,8,9,14,17,23,24,25,32,33,37,43,86,87,90,188]),([w122,w1,w4,w2,w3,w0,w81,w5],[1,3,7,8,17,25,34,59,86,93,99,115]),([w1,w185,w4,w2,w3,w14,w0],[3,4,5,8,14,20,22,29,30,38,86,87,89,94,99])]
noncomputable def stop_G7x24:=[([w36,w1,w4,w2,w3,w14,w0,w5],[1,3,4,14,34,36,58,86,88,94,115,188,196,0]),([w26,w52,w1,w4,w2,w3,w5],[3,5,6,9,20,25,28,29,99,115,166,188]),([w92,w1,w8,w4,w2,w3,w14],[3,4,5,8,14,20,22,25,28,34,38,41,70,86,89,99,0]),([w1,w4,w2,w23,w0,w9,w7],[1,2,3,5,6,9,13,19,20,23,29,31,32,36,49,87,99,115,260,266,0]),([w125,w1,w4,w2,w0,w9,w7],[1,2,3,5,6,9,14,19,20,23,24,41,49,75,88,96,99,0]),([w1,w106,w58,w3,w0,w5],[2,3,4,8,14,19,20,25,27,29,32,36,87,98,99,100,196,0])]
noncomputable def stop_G7x25:=[([w16,w37,w4,w2,w3,w0,w5],[3,7,8,14,17,19,20,25,27,31,32,34,89,99,100,101,0]),([w1,w4,w2,w3,w33,w0,w297,w5],[2,3,9,17,20,23,27,37,86,87,88,89,93,167,0]),([w17,w28,w1,w8,w2,w3,w0,w5],[3,4,5,8,17,23,25,27,29,36,38,44,86,87,89,115,116,0]),([w1,w4,w2,w3,w0,w22,w203,w5],[1,3,5,17,20,23,25,27,28,34,81,88,93,99]),([w18,w1,w4,w2,w118,w0,w5],[1,3,5,9,14,17,20,29,38,41,81,88,99,100]),([w18,w1,w8,w4,w2,w0,w7,w5],[1,3,5,9,13,14,17,19,23,29,31,38,87,88,99,0]),([w1,w8,w2,w3,w110,w0,w5],[2,3,4,8,13,17,23,27,33,36,87,93,196,0]),([w18,w1,w39,w4,w2,w0,w7,w5],[1,3,5,7,8,9,13,14,17,19,20,38,39,44,75,76,87,88,99,134,0]),([w21,w1,w184,w2,w3,w0,w7],[2,3,4,6,8,14,23,25,27,29,41,87,89,99,0])]
noncomputable def stop_G7x26:=[([w28,w1,w8,w2,w3,w11,w0,w5],[1,3,5,9,17,23,25,27,29,33,38,86,87,89,90,115,0]),([w59,w1,w8,w2,w3,w11,w0,w5],[1,3,5,9,17,25,27,28,33,36,38,86,87,93,99]),([w1,w4,w2,w3,w11,w0,w9],[1,3,5,6,7,14,18,25,28,29,36,87,88,93,96,123,0]),([w211,w1,w4,w2,w3,w0,w5],[1,3,4,5,16,17,18,20,24,25,28,29,37,43,85,86,87,88,0]),([w28,w1,w4,w2,w3,w40,w5],[1,3,5,7,14,17,20,25,28,36,43,44,87,88,115,0]),([w85,w10,w1,w4,w2,w0,w5],[2,3,5,17,20,23,29,34,37,86,87,166,0]),([w73,w16,w4,w2,w3,w0,w5],[2,3,4,6,8,9,17,25,29,31,34,41,88,89,99,100,103,186]),([w340,w1,w4,w2,w3,w0,w5],[3,4,6,24,29,88,94,99,188]),([w209,w1,w4,w2,w3,w0,w5],[2,3,4,5,17,19,86,88,94,95,99,115,0]),([w313,w1,w4,w2,w3,w0,w5],[3,5,6,14,20,29,94,99,115,188]),([w30,w10,w1,w4,w3,w0,w5],[1,3,7,8,20,23,25,29,37,86,87,93,95,98,99,0]),([w337,w1,w4,w2,w3,w0,w5],[3,5,6,7,24,25,32,34,41,88,100,166]),([w332,w1,w4,w2,w3,w0,w5],[2,3,6,14,19,32,87,88,89,99,196])]
noncomputable def stop_G7x27:=[([w1,w4,w20,w3,w0,w22],[3,4,14,17,19,20,27,29,31,34,61,88,94,100,115,196,0]),([w222,w1,w4,w2,w3,w0,w5],[3,7,17,20,22,23,24,25,29,34,88,93,166]),([w1,w4,w2,w23,w3,w0,w103],[3,9,14,18,20,23,25,27,29,32,37,51,86,93,94,115,166]),([w91,w1,w4,w2,w3,w0,w103],[1,2,3,4,6,9,14,20,22,29,61,88,90,94,99,115,0]),([w26,w10,w1,w19,w3,w0,w5],[2,3,4,5,8,14,20,24,25,27,29,30,31,32,37,86,99,166]),([w331,w1,w4,w2,w3,w0,w5],[1,3,17,20,23,32,34,38,39,88,93,99]),([w28,w1,w4,w2,w3,w82,w5],[1,2,3,5,6,9,25,28,30,41,88,94,99,115]),([w223,w1,w4,w2,w3,w0,w5],[1,3,5,7,14,17,20,23,25,31,34,36,44,88,115]),([w52,w1,w8,w4,w2,w3,w5],[1,3,9,14,17,23,25,33,34,38,87,93,99]),([w1,w4,w2,w3,w14,w0,w9],[1,3,14,20,23,25,27,28,87,93,96,99,123,0])]
noncomputable def stop_G7x28:=[([w1,w37,w4,w2,w3,w0,w22],[2,3,7,8,14,17,19,25,27,28,32,35,89,93,99,100,104]),([w92,w1,w8,w2,w3,w11,w0,w5],[1,3,5,9,17,23,27,29,33,34,38,39,86,89,90]),([w1,w4,w2,w3,w102,w38,w0,w5],[1,3,4,5,17,23,25,28,29,38,48,86,87,88,93,99]),([w17,w1,w4,w2,w3,w0,w22],[3,6,14,19,23,32,34,38,88,89,100,166]),([w17,w1,w100,w2,w3,w0,w5],[1,2,3,4,6,9,17,23,24,25,27,32,34,41,58,87,88,93,115,0]),([w17,w1,w58,w2,w3,w0,w5],[2,3,6,8,14,19,25,27,32,34,36,86,87,89,100,120]),([w1,w4,w2,w31,w0,w15,w5],[2,3,6,9,14,17,19,28,88,89,99,0]),([w366,w1,w4,w2,w3,w0,w5],[2,3,4,6,8,14,23,32,36,89,94,99]),([w36,w1,w4,w20,w3,w0,w5],[3,4,5,17,24,29,31,34,88,115,196,0]),([w29,w53,w4,w2,w3,w0,w5],[2,3,6,9,14,17,28,89,94,99,217]),([w29,w1,w4,w94,w3,w0,w5],[2,3,6,9,14,23,28,30,36,89,94,99,217]),([w29,w1,w4,w2,w3,w43,w5],[2,3,6,9,17,23,25,28,30,89,94,99,217]),([w73,w1,w4,w2,w3,w0,w9],[2,3,6,8,9,14,23,25,41,87,89,93,100]),([w146,w1,w4,w2,w3,w0,w5],[1,2,3,4,5,8,14,20,23,28,32,34,36,37,40,86,87,89,95,120,0]),([w10,w53,w4,w2,w3,w0,w5],[2,3,5,16,17,20,23,25,37,86,87,89,99,120,0]),([w10,w1,w255,w2,w3,w0,w5],[1,3,8,9,17,19,20,23,36,37,38,87,89,93,155]),([w10,w1,w4,w94,w3,w0,w5],[3,5,7,9,17,20,23,25,37,87,89,95,99,120,188,0]),([w10,w1,w4,w2,w3,w43,w5],[1,2,3,16,17,20,23,25,37,87,89,93,120,0]),([w18,w45,w1,w4,w2,w3,w0,w5],[1,3,5,7,14,17,20,31,41,86,88,89,217]),([w367,w1,w4,w2,w3,w0,w5],[1,2,3,16,17,20,23,25,37,86,87,89,93,95,120]),([w363,w1,w4,w2,w3,w43,w5],[2,3,4,6,9,17,23,25,29,30,34,39,49,87,89,94,166,217,284]),([w219,w1,w58,w2,w3,w0,w5],[1,2,3,5,8,14,20,25,27,32,34,36,41,86,87,100,120])]
noncomputable def stop_G7x29:=[([w369,w1,w4,w2,w3,w0,w5],[2,3,6,7,8,14,17,19,20,25,32,34,35,85,87,89,90,93,100]),([w74,w10,w1,w2,w3,w0,w5],[2,3,4,5,8,11,14,17,20,24,25,32,36,43,86,89,120]),([w1,w4,w2,w3,w0,w299],[2,3,4,5,14,17,19,20,23,25,34,36,88,94,100,115,138]),([w170,w10,w1,w2,w3,w0,w5],[2,3,4,8,14,17,23,25,28,29,32,34,35,36,39,40,58,86,87,93,120,157]),([w18,w1,w4,w2,w3,w0,w22],[3,5,7,17,24,25,34,87,88,99,166]),([w30,w1,w8,w4,w3,w14,w0],[3,4,5,8,14,20,22,25,28,29,41,59,70,98,99,166,188,232,0]),([w1,w19,w132,w4,w3,w0,w5],[2,3,4,8,14,20,23,24,27,29,31,86,87,196,0]),([w1,w4,w2,w3,w14,w104,w5],[3,4,5,17,20,23,25,27,28,34,37,86,88,99,166,196]),([w142,w10,w1,w2,w3,w0,w5],[1,2,3,16,17,20,23,25,27,36,87,89,93,120]),([w18,w1,w4,w100,w2,w3,w0,w5],[1,2,3,4,14,17,24,25,34,44,61,87,88,99,103])]
noncomputable def stop_G7x30:=[([w1,w4,w2,w3,w88,w31,w0,w5],[1,3,7,17,23,25,27,37,88,93,99,0]),([w26,w10,w1,w2,w3,w64,w0,w5],[2,3,5,8,14,20,24,25,27,28,30,32,36,37,41,60,86,166]),([w29,w1,w4,w2,w3,w35,w0,w5],[2,3,4,6,14,17,29,33,86,88,89,90]),([w10,w1,w4,w2,w3,w35,w0,w5],[1,3,5,7,8,17,25,33,37,87,88,90,93,0]),([w1,w8,w4,w2,w3,w35,w14,w0],[3,4,5,8,14,17,23,25,29,33,38,44,59,87,88,89,93,188]),([w1,w8,w4,w261,w2,w3,w0,w5],[2,3,6,9,17,23,25,31,33,34,38,41,86,89,99]),([w27,w1,w4,w100,w2,w0,w5],[3,13,19,20,24,41,86,89,99,188])]
noncomputable def stop_G7x31:=[([w74,w1,w8,w2,w3,w11,w0,w5],[3,4,5,8,17,23,24,27,28,29,33,38,44,86,89,100]),([w17,w1,w19,w4,w3,w0,w5],[3,4,5,6,14,20,23,25,32,34,38,85,86,100,166,0]),([w1,w8,w20,w3,w0,w5],[3,4,5,8,9,17,25,27,29,33,34,38,41,44,58,85,89,99,100,195,196,0]),([w59,w57,w1,w4,w3,w0,w5],[3,5,14,20,23,27,38,87,99,166])]
noncomputable def stop_G7x32:=[([w360,w1,w4,w2,w3,w0,w5],[2,3,4,5,8,9,17,18,28,29,31,33,37,85,86,87,90,93,100]),([w36,w10,w1,w2,w3,w0,w5],[2,3,4,5,8,14,17,19,23,24,25,32,34,40,43,87,100,116,120,196]),([w26,w30,w1,w4,w3,w0,w5],[3,4,5,6,25,85,99,107,166,188]),([w1,w8,w58,w2,w3,w0],[3,4,8,14,17,19,23,25,32,33,34,38,41,86,87,89,98,100,0]),([w1,w4,w2,w3,w0,w9,w90],[1,3,6,14,20,23,25,27,29,39,87,93,99]),([w27,w1,w19,w4,w3,w0,w5],[1,2,3,4,6,8,14,20,24,28,29,34,36,37,71,85,87,95,188,196,238,0]),([w18,w1,w19,w4,w3,w0,w5],[2,3,6,7,8,9,23,24,25,29,87,98,166,0]),([w1,w106,w4,w3,w0,w5],[3,4,19,20,27,29,31,36,41,87,95,98,188,196,0])]
noncomputable def stop_G7x33:=[([w368,w1,w4,w2,w0,w5],[2,3,5,14,17,19,20,25,30,31,32,85,86,87,89,90,93,100]),([w1,w4,w2,w41,w11,w0,w5],[1,2,3,5,9,13,17,22,37,41,86,87,90,0]),([w1,w8,w2,w3,w0,w22,w15],[3,4,5,8,17,19,23,24,25,27,28,29,33,34,41,89,99,100,196,0]),([w73,w1,w4,w20,w3,w0,w5],[2,3,4,6,9,25,26,29,41,85,88,89,99,115,194,196]),([w62,w1,w4,w2,w3,w0,w22],[2,3,4,5,6,9,17,20,23,25,34,88,94,99,100,115]),([w30,w27,w1,w4,w3,w0,w5],[2,3,5,14,20,25,29,36,85,86,87,95,99,107,0]),([w30,w18,w1,w4,w3,w0,w5],[3,4,8,23,25,27,29,87,99,166]),([w1,w4,w2,w3,w287,w0,w5],[2,3,5,8,19,25,28,29,86,87,273]),([w1,w4,w2,w41,w288,w0,w5],[2,3,5,9,13,17,19,22,37,41,86,87,273,0])]
noncomputable def stop_G7x34:=[([w30,w1,w37,w4,w3,w0,w5],[1,2,3,7,8,10,18,20,23,24,25,27,85,86,87,93,107]),([w1,w8,w2,w3,w35,w11,w0,w5],[1,3,4,5,8,14,17,25,27,28,29,34,41,85,87]),([w1,w8,w2,w3,w11,w14,w0,w5],[1,3,4,5,8,17,25,27,28,29,33,86,87,93,100,0]),([w1,w4,w2,w284,w11,w0,w5],[1,3,5,9,17,18,19,28,29,34,36,38,86,87,88,0]),([w1,w133,w2,w3,w11,w0,w5],[3,5,7,14,17,25,28,29,87,88,90]),([w1,w185,w2,w3,w11,w0,w5],[3,5,7,17,28,29,31,87,88,90,100]),([w1,w4,w2,w3,w474,w0,w5],[1,2,3,5,6,7,9,28,29,30,33,34,48,87,88]),([w30,w17,w1,w4,w3,w0,w5],[2,3,4,5,6,18,20,25,27,29,36,37,55,85,86,87,99,107,166,0]),([w1,w4,w2,w3,w465,w0,w5],[2,3,4,6,9,17,32,34,37,52,87,88,89]),([w28,w1,w4,w2,w3,w0,w22],[3,4,5,6,17,28,88,94,99,115,188]),([w1,w4,w2,w23,w3,w0,w22],[3,9,14,17,20,23,25,27,34,51,93,94,100,104,115,166,0]),([w91,w1,w4,w2,w3,w0,w22],[1,3,4,6,17,20,22,25,28,33,38,61,88,93,99,100,115,0]),([w24,w1,w4,w2,w3,w0,w22],[2,3,4,5,14,17,19,20,25,86,88,94,99,100,115,0]),([w1,w4,w2,w447,w3,w0,w22],[3,9,14,17,20,23,25,27,34,51,93,94,100,104,115,166,0]),([w207,w1,w4,w2,w3,w0,w22],[1,3,7,8,17,20,22,23,25,27,28,29,32,33,34,87,88,93,115,196,204,0]),([w26,w126,w1,w2,w3,w0,w5],[3,6,9,20,24,25,41,88,99,188]),([w1,w4,w2,w3,w285,w0,w5],[1,3,4,5,6,13,28,29,30,38,87,88,90,99]),([w1,w4,w2,w3,w460,w0,w5],[3,5,9,20,41,86,87,88,94,99,188]),([w1,w54,w4,w2,w3,w0,w7,w5],[2,3,4,6,8,13,14,20,23,25,32,37,86,89,99,120,0]),([w1,w4,w2,w3,w121,w7,w5],[2,3,4,6,8,14,17,20,23,25,27,28,50,87,89,94,99,0]),([w1,w4,w2,w3,w9,w43,w5],[2,3,16,17,20,23,24,87,93,94,0]),([w21,w1,w49,w2,w3,w0,w7],[2,3,6,14,20,23,27,32,87,89,99,120,0]),([w53,w4,w2,w3,w14,w0,w5],[2,3,5,9,14,17,20,23,27,87,89,94,99,0]),([w1,w4,w94,w3,w14,w0,w5],[1,2,3,6,9,14,20,23,27,87,89,94,95,99,0]),([w1,w4,w2,w3,w14,w43,w5],[2,3,9,17,20,23,24,87,93,94,99,0]),([w30,w1,w4,w23,w3,w14,w0],[3,9,14,25,27,51,70,87,99,166,232,0]),([w1,w4,w2,w3,w475,w0,w5],[2,3,6,14,25,28,29,87,88,90,273]),([w1,w4,w2,w3,w466,w0,w5],[2,3,6,14,20,31,32,34,87,89,100,196])]
noncomputable def stop_G7x35:=[([w30,w1,w4,w3,w11,w0,w5],[1,3,5,7,8,9,10,18,25,27,28,29,33,43,85,86,87,93,99,0]),([w10,w1,w2,w3,w0,w40,w5],[2,3,4,6,8,14,17,19,24,32,34,36,43,49,87,89,93,100,120,155,156,0]),([w24,w17,w1,w8,w2,w3,w0],[3,4,8,9,14,17,19,25,26,29,30,34,38,41,87,89,0]),([w36,w16,w4,w2,w3,w0,w5],[1,3,5,7,17,18,24,31,34,41,43,88,100,115,0]),([w18,w10,w1,w2,w3,w0,w15,w5],[1,3,9,17,19,24,25,27,32,34,41,87,93,99,0]),([w175,w1,w4,w2,w3,w0,w5],[2,3,4,6,9,14,17,25,29,32,34,36,40,43,61,95,99,115,166,0]),([w26,w1,w4,w2,w41,w0,w5],[3,5,6,9,13,20,41,88,99,188]),([w1,w395,w4,w3,w0,w5],[3,4,19,23,27,29,31,34,41,95,99,100,196]),([w29,w1,w4,w2,w3,w0,w9],[2,3,4,6,9,14,23,28,36,88,89,94,99,0]),([w10,w1,w4,w2,w3,w0,w9],[2,3,4,6,8,9,14,20,23,25,30,52,87,88,89,90,93,99,120,123,166,0]),([w45,w1,w4,w2,w3,w0,w9],[2,3,4,6,9,14,18,23,25,31,49,66,73,87,88,89,93,259,260,261,0])]
noncomputable def stop_G7x36:=[([w1,w4,w2,w3,w38,w0,w7,w5],[1,3,4,5,6,9,17,23,25,29,38,87,88,93,99]),([w74,w1,w4,w2,w11,w7,w5],[2,3,5,12,17,18,20,24,28,29,36,37,48,49,86,89,0]),([w17,w10,w1,w2,w3,w0,w40,w5],[2,3,8,14,17,24,32,34,36,40,43,86,87,89,93,0]),([w1,w4,w2,w3,w0,w201],[2,3,4,9,14,20,23,25,27,37,88,90,93,94,115,159,160,0]),([w1,w4,w2,w3,w33,w0,w7,w5],[1,2,3,5,6,7,9,17,23,25,32,87,88,93,99,0]),([w214,w1,w4,w2,w3,w0,w5],[1,3,4,13,17,23,29,37,38,39,88,93,99]),([w141,w16,w4,w2,w3,w0,w5],[1,4,5,17,24,31,34,44,88,100,115,150,0]),([w1,w8,w2,w3,w14,w0,w15],[3,4,8,14,17,19,23,24,28,29,34,38,44,89,99,0]),([w1,w4,w2,w117,w0,w15,w5],[3,5,6,14,19,20,28,29,99,115,188,0]),([w335,w1,w4,w2,w3,w0,w5],[3,5,7,17,20,22,23,24,25,29,37,79,86,88,95,166]),([w24,w28,w1,w8,w4,w2,w3],[1,3,5,17,19,20,25,26,29,30,33,34,38,86,87,0]),([w336,w1,w4,w2,w3,w0,w5],[3,4,6,17,23,24,81,88,94,115,188])]
noncomputable def stop_G7x37:=[([w21,w1,w4,w2,w3,w11,w0],[1,3,5,6,7,18,20,25,26,29,87,88]),([w17,w10,w1,w47,w2,w3,w0,w5],[1,2,3,5,17,20,30,32,36,37,39,43,86,87,89,166,0]),([w30,w44,w1,w4,w3,w0,w5],[1,2,3,4,16,18,22,23,24,27,31,41,55,61,85,86,87,99]),([w1,w4,w410,w2,w3,w0,w5],[2,3,6,7,8,14,17,36,89,94,99,134]),([w16,w4,w2,w23,w3,w0,w5],[3,4,9,17,25,29,32,34,36,38,51,61,88,89,93,94,99,100,101,115,150,0]),([w1,w4,w20,w60,w3,w0,w5],[3,4,5,17,24,25,29,37,88,115,196,0]),([w1,w4,w20,w12,w3,w0,w5],[3,4,19,25,41,88,94,99,188]),([w1,w4,w20,w3,w14,w0,w5],[3,4,5,19,20,24,34,88,94,95,99,102,115,188,0]),([w24,w1,w8,w4,w2,w3,w7],[3,4,8,9,14,17,25,26,28,29,30,34,38,87,89,0]),([w1,w4,w412,w2,w3,w0,w5],[3,4,8,14,17,28,29,33,34,38,87,89]),([w21,w1,w39,w4,w2,w3,w0],[2,3,6,7,8,14,23,25,26,32,40,46,49,73,87,88,89,99,255,256,0]),([w1,w4,w411,w2,w3,w0,w5],[1,3,17,20,33,34,38,87,89,93,196]),([w24,w142,w1,w4,w2,w3,w0],[2,3,4,6,8,9,25,26,32,34,41,87,89])]
noncomputable def stop_G7x38:=[([w27,w1,w8,w2,w11,w0,w5],[1,3,5,9,13,17,19,23,28,29,33,34,38,86,87,89,0]),([w27,w140,w1,w4,w2,w0,w5],[1,2,3,5,12,13,16,18,19,20,23,29,40,41,86,87,99]),([w17,w10,w1,w2,w3,w108,w0,w5],[2,3,8,17,20,32,34,36,39,43,86,89,93,120]),([w1,w4,w2,w23,w118,w0,w5],[1,3,5,9,14,17,20,25,27,29,31,32,34,38,86,99,217]),([w52,w1,w4,w2,w7,w5],[1,3,5,9,13,14,17,19,20,23,24,29,38,81,86,99,115,0]),([w24,w1,w4,w2,w3,w9,w7],[2,3,4,6,8,14,20,23,25,27,31,87,89,93,94,96,99,0])]
noncomputable def stop_G7x39:=[([w1,w32,w4,w20,w3,w0,w5],[2,3,7,8,16,18,30,85,88,89,99,100,115,0]),([w303,w16,w4,w2,w3,w0,w5],[1,3,5,17,19,27,34,44,64,66,88,99,100,115,150,191]),([w10,w16,w2,w3,w0,w5],[3,4,5,8,9,14,17,20,24,25,32,34,43,99,100,120,186,192,0]),([w1,w8,w4,w20,w3,w0,w5],[3,4,8,16,17,24,25,29,33,34,38,44,85,88,89,100,115]),([w1,w8,w2,w3,w0,w81,w5],[1,3,4,8,17,23,24,25,27,34,93,99,196]),([w18,w10,w1,w4,w2,w0,w7,w5],[1,2,3,5,9,13,17,19,23,31,32,41,87,88,99,0]),([w18,w45,w1,w4,w2,w0,w7,w5],[1,3,5,9,14,17,19,20,22,38,39,41,86,88,99,217]),([w18,w1,w4,w2,w0,w9,w7],[1,3,5,9,13,14,17,19,20,24,31,38,39,44,75,87,88,96,99,270,0]),([w24,w1,w4,w2,w3,w43],[2,3,4,6,9,14,19,25,26,29,30,61,87,94]),([w1,w4,w2,w23,w41,w0],[1,2,3,5,6,9,13,14,19,26,27,30,41,87,99,115])]
noncomputable def stop_G7x40:=[([w24,w1,w8,w4,w2,w3,w35,w0],[3,4,5,8,17,25,26,29,30,33,34,38,44,87,89,0]),([w122,w1,w8,w4,w2,w3,w14,w0],[1,3,5,7,8,14,20,25,29,41,59,86,87,93,99,115]),([w1,w4,w100,w2,w0,w7,w5],[2,3,18,19,20,24,34,41,86,89,99])]
noncomputable def stop_G7x41:=[([w10,w1,w4,w2,w3,w0,w137,w5],[2,3,6,8,14,17,19,20,25,86,87,89,90,93,0]),([w1,w4,w2,w11,w7,w5,w111],[2,3,5,6,9,13,14,17,21,29,31,37,48,87,88,89]),([w29,w1,w4,w2,w3,w33,w0,w5],[2,3,16,17,27,32,34,40,89,93,99,0]),([w1,w4,w2,w3,w0,w483,w5],[2,3,4,14,17,20,24,25,32,34,36,59,81,86,88,93,166]),([w1,w4,w2,w3,w0,w492,w5],[1,3,4,6,19,20,25,29,32,33,34,38,61,94,99,115]),([w1,w4,w2,w3,w0,w293,w5],[2,3,4,8,17,86,93,94,99,0]),([w171,w10,w1,w4,w2,w3,w0,w5],[3,14,20,23,24,25,28,32,34,86,87,89,188,243,0]),([w10,w1,w4,w2,w3,w0,w200,w5],[2,3,6,14,20,23,25,32,86,87,89,93,120,188,241,0]),([w10,w1,w4,w2,w3,w0,w43,w5],[2,3,9,17,20,86,87,89,93,99,120,0]),([w10,w1,w4,w2,w3,w0,w42,w5],[1,3,8,17,20,23,25,41,87,88,93,99,188,0]),([w234,w1,w4,w2,w3,w0,w42,w5],[1,3,5,20,23,25,28,31,32,41,51,61,85,86,88,188,0])]
noncomputable def stop_G7x42:=[([w1,w4,w2,w3,w0,w491,w5],[1,2,3,8,17,19,20,23,27,87,93,94]),([w59,w10,w1,w2,w3,w11,w0,w5],[1,3,5,9,17,25,27,28,29,33,36,38,86,87,93,99]),([w1,w4,w2,w3,w38,w0,w61],[1,3,5,6,7,14,17,23,25,28,32,34,38,86,87,88,93,0]),([w1,w4,w2,w3,w0,w299,w5],[2,3,4,9,17,23,24,25,33,34,85,87,88,93,94,100,115,138]),([w1,w4,w2,w3,w0,w40,w5,w90],[1,2,3,8,14,17,20,34,86,87,89,93,120,0]),([w1,w4,w2,w3,w0,w482,w5],[2,3,4,14,16,17,18,20,23,25,27,34,85,87,88,93,94,115]),([w1,w4,w2,w3,w33,w0,w61],[1,3,5,6,7,14,23,25,28,29,32,37,87,88,93,0]),([w44,w1,w4,w2,w31,w0,w5],[2,3,4,9,12,13,17,18,28,29,31,37,41,61,85,86,87,90,93,99]),([w85,w1,w4,w2,w31,w0,w5],[2,3,4,6,12,13,14,17,29,61,62,90,99,134]),([w1,w4,w2,w3,w0,w202,w5],[2,3,4,14,17,20,23,24,25,28,37,41,51,86,87,88,90,93,212]),([w1,w4,w2,w3,w0,w490,w5],[3,5,6,9,20,41,88,94,99,188]),([w1,w4,w2,w3,w0,w296,w5],[1,2,3,8,17,20,23,27,87,93,94,99]),([w1,w4,w58,w2,w3,w0,w7,w5],[2,3,6,14,20,32,86,87,89,99,120,0]),([w1,w58,w2,w3,w0,w7,w5],[2,3,6,14,20,23,27,32,86,87,89,99,120,0]),([w1,w4,w49,w2,w3,w0,w7,w5],[2,3,6,14,20,32,86,87,89,99,120,241,0]),([w1,w49,w2,w3,w0,w7,w5],[2,3,6,14,20,23,27,32,86,87,89,99,120,0])]
noncomputable def stop_G7x43:=[([w29,w129,w1,w4,w2,w3,w0,w5],[2,3,8,9,14,17,20,24,25,86,89,93]),([w36,w1,w8,w2,w3,w0,w15,w5],[3,4,8,14,17,19,23,24,25,27,29,31,34,36,38,41,89,99,116,197,0]),([w26,w10,w1,w132,w2,w3,w0,w5],[2,3,4,5,8,14,20,24,25,27,29,30,31,32,37,39,57,86,166]),([w1,w8,w4,w2,w23,w0,w7,w5],[1,3,5,9,13,17,19,20,23,31,32,38,41,87,99,115,126,0]),([w10,w146,w1,w4,w2,w3,w0,w5],[1,3,5,14,20,23,28,32,34,37,86,87,89,188,0]),([w1,w39,w4,w2,w23,w0,w7,w5],[1,3,5,6,7,8,9,13,14,19,20,23,28,29,32,38,40,49,50,99,115,253,0]),([w1,w4,w2,w3,w0,w9,w7,w138],[2,3,4,6,9,12,13,14,20,23,24,25,28,31,32,61,87,88,89,93,96,0])]
noncomputable def stop_G7x44:=[([w1,w19,w32,w4,w3,w0,w5],[3,7,8,24,30,31,37,85,87,99,100,166,0]),([w57,w29,w1,w4,w3,w0,w5],[1,3,5,6,7,9,14,20,23,25,29,32,36,63,85,99,103,166,217]),([w1,w19,w8,w4,w3,w0,w5],[1,3,4,20,25,33,34,38,85,86,87,93,98,196,0]),([w57,w10,w1,w4,w3,w0,w5],[1,2,3,8,9,20,23,25,29,37,87,93,95,98,99,115,0]),([w1,w4,w2,w110,w0,w7,w5],[2,3,5,13,17,19,22,29,31,86,87,99,115,126,188,0]),([w1,w4,w2,w23,w0,w9,w7,w5],[1,2,3,6,13,17,20,23,36,87,88,99,115,0])]
noncomputable def stop_G7x45:=[([w56,w1,w4,w3,w0,w5],[3,4,8,14,16,17,20,23,25,27,29,38,87,95,166,0]),([w123,w1,w4,w2,w3,w33,w0,w5],[1,2,3,5,9,17,20,23,27,37,87,88,93,99,166,0]),([w44,w1,w4,w2,w0,w9,w7],[2,3,4,6,9,13,14,19,20,23,24,31,44,87,89,115,123,179,0]),([w27,w1,w4,w2,w31,w0,w5],[2,3,4,6,13,14,17,23,29,36,88,89,99,0]),([w18,w1,w4,w2,w31,w0,w5],[1,3,4,13,17,23,29,37,38,39,88,93,99]),([w1,w4,w2,w197,w0,w5],[2,3,4,6,9,14,17,23,25,28,29,88,90,99]),([w128,w1,w4,w2,w3,w5],[1,3,5,7,8,17,19,28,31,32,41,85,86,90,93,99,100,0]),([w53,w32,w4,w2,w3,w0,w5],[3,7,8,9,14,17,25,30,89,94,99,134,0]),([w1,w32,w4,w94,w3,w0,w5],[2,3,7,8,9,14,25,30,85,89,94,99,134,0]),([w1,w32,w4,w2,w3,w43,w5],[2,3,7,8,17,23,24,25,30,31,36,89,99,134,0]),([w16,w4,w2,w3,w0,w22],[3,5,7,14,17,19,20,24,29,31,34,88,94,100,115,189,0]),([w1,w4,w20,w3,w0,w22,w5],[3,4,5,17,19,20,24,31,34,88,94,99,100,115,194,196,0]),([w1,w4,w20,w3,w0,w5,w61],[1,3,5,9,14,20,25,29,33,38,44,51,85,88,94,99,196,0]),([w1,w8,w2,w3,w164,w0,w5],[3,4,5,8,9,17,23,24,25,28,29,33,36,37,38,41,85,87,89,90,188,207]),([w208,w1,w4,w2,w3,w0,w103,w5],[3,4,8,17,20,23,24,25,37,87,88,93,115,188,0]),([w51,w29,w4,w2,w3,w0,w5],[2,3,5,6,8,9,14,20,25,44,63,93,99,103,217]),([w237,w1,w4,w2,w3,w0],[2,3,4,5,8,14,19,20,25,31,86,87,89,90,93,98,100,0]),([w53,w8,w4,w2,w3,w0,w5],[3,4,8,9,14,17,20,23,25,28,34,38,87,89,0]),([w1,w8,w155,w2,w3,w0,w5],[3,9,20,25,28,34,36,41,87,89,100,196]),([w1,w8,w4,w94,w3,w0,w5],[3,9,14,17,23,25,34,38,44,49,85,87,89,0]),([w1,w8,w4,w2,w3,w0,w291],[1,3,9,14,17,34,38,49,87,89,93,100]),([w1,w8,w4,w2,w3,w43,w5],[1,3,9,17,23,30,34,38,49,87,89,93,0]),([w1,w8,w4,w72,w2,w3,w0],[3,4,6,8,9,17,26,30,33,34,38,41,87,89,98,0]),([w1,w4,w2,w50,w0,w5],[1,3,5,9,13,17,19,23,37,38,41,86,88,99,0]),([w51,w10,w4,w2,w3,w0,w5],[1,2,3,8,9,17,20,23,25,29,37,87,93,99,115,0]),([w1,w402,w4,w2,w3,w43,w5],[3,7,8,9,17,23,25,26,30,38,89,93,94,134,166,0]),([w1,w4,w2,w3,w14,w0,w9,w42],[1,2,3,6,14,20,23,27,87,88,96,99,273,0])]
noncomputable def stop_G7x46:=[([w1,w4,w2,w3,w11,w0,w9,w5],[1,3,5,7,17,25,27,28,86,87,88,90,93,96,0]),([w62,w1,w4,w20,w3,w0],[3,4,9,14,17,19,25,26,29,36,61,88,94,100,115,196,0]),([w51,w4,w2,w3,w0,w15,w5],[1,2,3,5,6,9,14,17,25,27,34,35,44,62,87,93,99,115,150,0]),([w52,w1,w4,w2,w3,w15,w5],[3,5,6,13,14,19,28,29,34,99,115,188,0]),([w10,w1,w47,w4,w2,w3,w7,w5],[1,2,3,5,14,20,23,25,28,30,31,32,37,86,87,89,93,99,0]),([w10,w1,w54,w4,w2,w3,w0,w5],[1,3,5,6,14,20,23,25,32,37,39,45,86,87,89,90,188,248,0])]
noncomputable def stop_G7x47:=[([w10,w1,w2,w11,w0,w7,w5],[1,2,3,5,9,12,13,14,17,20,22,23,30,43,47,86,87,89,0]),([w45,w1,w2,w11,w0,w7,w5],[2,3,6,9,10,14,17,18,20,23,33,34,36,86,88,89]),([w1,w4,w2,w38,w0,w7,w5],[1,3,5,9,12,13,17,19,20,23,29,31,33,38,50,86,87,88,99,126,127,0]),([w1,w4,w2,w3,w33,w0,w40,w5],[2,3,17,32,34,36,40,55,87,88,89,93,120,148,0]),([w1,w4,w2,w3,w33,w0,w15,w5],[2,3,16,17,23,32,34,40,87,89,93,99,0]),([w17,w10,w1,w2,w3,w0,w7,w5],[2,3,4,6,8,14,23,25,32,36,86,87,89,93,120,0]),([w1,w8,w2,w23,w3,w0,w15,w5],[1,3,9,17,19,24,25,27,32,34,41,89,93,99,0]),([w112,w26,w1,w4,w3,w0,w5],[3,4,5,18,23,25,29,38,63,85,86,107,166]),([w24,w1,w4,w2,w23,w0,w7],[1,2,3,5,6,9,14,19,20,29,30,32,87,96,99,115]),([w21,w1,w4,w2,w23,w0,w7],[1,2,3,5,6,12,14,20,23,29,32,87,96,99,115,0]),([w1,w4,w2,w23,w0,w42,w5],[1,2,3,8,14,17,20,23,27,87,93,99])]
noncomputable def stop_G7x48:=[([w24,w1,w8,w2,w3,w11,w0],[1,3,5,9,17,19,25,26,27,29,30,33,34,38,41,86,87,0]),([w1,w4,w2,w3,w38,w0,w300,w5],[1,2,3,6,9,17,23,27,33,34,38,86,88,93,0]),([w57,w1,w4,w3,w0,w15,w5],[3,5,6,7,9,14,19,25,27,29,34,58,62,87,95,99,115,166,199,0]),([w233,w10,w1,w4,w2,w0,w5],[3,5,9,14,20,23,28,29,34,37,86,87,188,0]),([w21,w1,w4,w49,w2,w3,w0,w7],[2,3,6,14,20,32,87,88,89,99,120,0])]
noncomputable def stop_G7x49:=[([w62,w16,w4,w2,w3,w0,w5],[1,3,4,6,9,17,19,24,25,34,88,94,99,100,115,186,0]),([w21,w10,w1,w4,w2,w3,w0,w7],[2,3,6,14,20,23,32,87,88,89,93,99,120,0]),([w24,w45,w1,w4,w2,w3,w7,w5],[2,3,5,6,14,20,23,25,34,37,50,86,89,94,188,217,0]),([w21,w45,w1,w4,w2,w3,w0,w5],[2,3,4,6,8,9,17,22,23,24,25,31,33,34,39,86,87,89,0])]
noncomputable def stop_G7x50:=[([w1,w4,w2,w3,w0,w40,w5,w168],[1,2,3,17,24,32,34,36,40,87,88,89,93,120,0]),([w56,w17,w1,w4,w3,w0,w5],[1,3,4,8,9,14,17,20,25,27,32,34,35,36,38,55,85,87,93,0]),([w214,w1,w4,w2,w31,w0,w5],[1,3,4,13,17,23,29,37,38,39,88,93,99]),([w28,w16,w4,w2,w3,w0,w5],[1,3,5,17,19,29,34,86,94,99,115]),([w91,w16,w4,w2,w3,w0,w5],[3,4,5,8,9,14,17,20,22,25,29,32,33,34,89,99,100,115,0]),([w24,w16,w4,w2,w3,w0,w5],[1,3,4,5,17,19,25,86,88,94,99,100,115,0]),([w1,w4,w2,w3,w0,w22,w203],[1,3,5,6,7,14,17,20,23,25,27,28,33,34,44,51,86,88,115,166,203]),([w1,w47,w8,w4,w2,w3,w0],[3,4,8,17,26,29,30,32,38,41,89,99,100]),([w1,w132,w47,w4,w2,w3,w0,w5],[2,3,4,5,8,14,20,23,30,32,36,37,39,86,115,196,241,0]),([w28,w1,w4,w2,w3,w104,w5],[3,5,6,20,28,40,41,99,115,188])]
noncomputable def stop_G7x51:=[([w1,w4,w2,w3,w14,w40,w5],[1,3,4,14,18,20,25,28,34,35,36,37,58,85,88,93,94,115,0]),([w17,w28,w10,w1,w2,w3,w0,w5],[1,2,3,4,5,6,8,14,25,27,32,36,86,87,89,93,100,115,0]),([w1,w4,w418,w2,w0,w7,w5],[2,3,6,14,17,19,20,23,24,31,40,44,87,89,115,0]),([w16,w8,w2,w3,w0,w15,w5],[1,3,4,8,17,19,24,25,27,29,31,34,41,44,89,99,100,186,0]),([w26,w1,w19,w4,w3,w0,w5],[3,4,5,14,20,23,28,29,31,38,85,86,166,196]),([w1,w4,w2,w3,w14,w82,w5],[2,3,4,9,17,20,23,24,25,28,34,37,88,93,94,99,0]),([w30,w1,w8,w4,w3,w0,w5],[1,3,7,8,9,14,17,20,23,25,33,38,87,93,98,99,0])]
noncomputable def stop_G7x52:=[([w1,w4,w2,w31,w11,w0,w5],[2,3,5,9,13,17,18,23,28,29,33,85,86,88,90,93,99]),([w1,w4,w2,w102,w11,w7,w5],[1,3,4,5,17,18,20,23,28,29,34,36,37,38,43,48,86,88,99,0]),([w1,w4,w2,w448,w3,w0,w5],[3,4,5,6,19,29,88,94,99,188]),([w62,w36,w1,w4,w2,w3,w0,w5],[3,4,5,17,25,34,36,88,115,116,196,0]),([w1,w4,w2,w3,w456,w0,w5],[3,4,5,6,17,25,28,29,33,87,88,90,93,188]),([w1,w4,w2,w3,w472,w0,w5],[2,3,5,9,13,14,17,28,29,87,88,90,99])]
noncomputable def stop_G7x53:=[([w1,w4,w2,w3,w469,w0,w5],[2,3,4,5,9,17,18,28,29,31,33,86,88,90,100]),([w1,w8,w2,w3,w102,w11,w0,w5],[1,2,3,4,5,8,9,17,27,28,29,33,39,41,86,89,90,100,0]),([w1,w4,w2,w3,w473,w0,w5],[2,3,5,9,17,25,31,33,38,86,87,89,90,100]),([w1,w4,w2,w3,w102,w7,w5],[1,2,3,5,6,7,13,14,23,28,32,34,86,88,89,99]),([w1,w4,w2,w3,w197,w0,w5],[2,3,4,6,14,17,23,25,28,29,81,88,90,99]),([w1,w32,w4,w2,w3,w64,w0,w5],[1,3,7,8,17,28,31,32,41,86,87,88,93,100]),([w1,w4,w2,w3,w450,w0,w5],[3,14,17,23,25,34,36,37,40,87,93,95,115,166,0]),([w24,w36,w1,w4,w2,w3,w0,w5],[1,3,4,5,17,25,36,38,86,88,94,100,115,0]),([w1,w4,w2,w3,w455,w0,w5],[2,3,4,6,14,17,18,23,24,25,28,37,88,90,115]),([w1,w4,w2,w3,w279,w0,w5],[1,3,4,8,14,17,23,25,27,34,81,93,95,99]),([w1,w8,w4,w2,w3,w64,w0,w5],[1,3,8,17,20,25,34,38,87,88,93,196]),([w1,w8,w4,w2,w3,w285,w0,w5],[1,3,5,9,17,23,28,29,33,34,38,86,87,89,99]),([w1,w8,w4,w2,w3,w14,w0,w42],[3,8,17,20,25,38,41,44,72,87,88,93,96,99,188,0]),([w1,w4,w2,w3,w50,w0,w5],[1,2,3,4,5,6,13,14,23,29,32,37,41,85,86,87,88,99,0]),([w52,w10,w1,w4,w2,w3,w5],[2,3,5,17,23,25,29,37,40,86,87,166,0])]
noncomputable def stop_G7x54:=[([w1,w4,w2,w3,w0,w199,w5],[2,3,16,17,20,23,24,87,93,94,95]),([w129,w1,w4,w2,w3,w0,w15,w5],[2,3,8,9,14,17,19,20,23,25,86,87,89,93,0]),([w1,w4,w2,w3,w38,w14,w0],[1,3,7,8,9,14,17,23,25,28,29,33,51,86,87,88,93,94,100,127]),([w10,w1,w4,w2,w3,w0,w40,w5],[2,3,8,17,20,24,34,86,87,89,93,148,0]),([w1,w4,w2,w3,w108,w33,w0,w5],[2,3,17,23,32,34,40,88,89,93,99,0]),([w1,w4,w2,w3,w33,w14,w0],[2,3,4,6,9,14,18,20,23,25,27,32,87,88,93,94,166,0]),([w1,w4,w2,w3,w0,w486,w5],[3,5,17,20,23,25,27,29,86,87,95,166]),([w358,w1,w4,w3,w0,w5],[2,3,4,9,18,23,25,27,28,29,90,95,99]),([w1,w4,w2,w3,w35,w14,w0,w5],[1,3,5,7,17,23,25,27,28,33,87,88,93,115,0]),([w1,w4,w2,w3,w64,w14,w0,w5],[1,3,17,20,23,27,87,88,93,94,115,188,0]),([w1,w4,w2,w3,w0,w121,w5],[1,2,3,5,14,17,20,23,27,86,87,89,94,95,96,99,0]),([w25,w1,w4,w3,w0,w5],[1,3,4,6,14,16,17,20,23,25,27,29,38,87,93,95,99,107,0]),([w1,w4,w2,w3,w0,w9,w42],[2,3,6,14,23,25,36,41,87,88,93,96,273,0])]
noncomputable def stop_G7x55:=[([w1,w4,w2,w11,w0,w9,w7],[2,3,6,9,10,13,14,20,22,29,36,48,88,89,96,123,0]),([w1,w4,w2,w3,w196,w11,w0,w5],[1,3,5,9,17,25,28,29,33,38,86,87,90,93,99]),([w10,w1,w4,w2,w3,w0,w82,w5],[2,3,6,9,17,20,34,86,89,93,99,0]),([w127,w1,w4,w2,w3,w0,w7,w5],[2,3,4,6,8,9,13,14,17,20,23,25,28,32,86,89,93,99,120,241,0]),([w27,w1,w4,w2,w3,w0,w81,w5],[2,3,4,5,8,14,24,25,32,81,86,88,89,93,99,0]),([w105,w30,w1,w4,w3,w0,w5],[3,4,5,6,25,37,85,99,166,188])]
noncomputable def stop_G7x56:=[([w1,w37,w4,w20,w3,w0,w5],[2,3,7,8,17,18,19,20,25,27,29,34,85,89,99,100,0]),([w17,w1,w4,w93,w3,w0,w5],[1,3,5,6,9,17,19,20,24,25,27,32,34,38,55,85,88,0]),([w17,w1,w4,w20,w3,w0,w5],[1,3,5,17,19,20,24,25,32,34,38,85,88,99,100,0]),([w17,w126,w1,w2,w3,w0,w5],[1,2,3,4,6,27,31,32,34,41,87,88,100]),([w17,w236,w1,w2,w3,w0,w5],[2,3,6,8,14,19,32,34,37,87,89,100]),([w36,w1,w4,w2,w3,w0,w22],[3,4,5,17,24,29,31,34,88,115,196,0])]
noncomputable def stop_G7x57:=[([w1,w4,w269,w3,w0,w5],[2,3,4,5,16,17,18,20,25,29,34,43,88,94,95,100,115,0]),([w1,w4,w93,w3,w0,w5],[2,3,4,5,6,9,14,17,25,29,36,37,49,88,89,94,95,115,0]),([w18,w1,w4,w20,w3,w0,w5],[1,3,5,7,9,14,16,17,22,24,25,37,44,58,85,88,99,115,166,188,0]),([w222,w1,w4,w2,w3,w0,w22],[3,7,17,20,22,23,24,25,29,34,88,93,166]),([w1,w4,w430,w3,w0,w5],[3,4,14,19,23,25,27,29,34,94,95,99,166,196]),([w1,w19,w4,w3,w64,w0,w5],[2,3,4,20,23,27,31,32,34,41,61,86,87,100,166,196,0]),([w1,w19,w4,w12,w3,w0,w5],[3,4,8,9,13,20,25,27,41,87,99,188]),([w1,w19,w4,w3,w14,w0,w5],[3,4,8,20,23,24,25,29,70,87,95,99,166,188,196,0]),([w28,w1,w4,w2,w3,w0,w9],[1,2,3,6,9,14,23,27,28,89,94,99,115,0]),([w24,w1,w4,w2,w3,w0,w9],[1,2,3,5,6,9,14,23,27,87,89,94,96,99,0]),([w21,w1,w4,w2,w3,w0,w9],[1,3,5,6,7,8,9,23,25,27,31,87,89,99,0]),([w125,w1,w4,w2,w3,w0,w9],[2,3,9,14,20,23,24,25,28,87,93,99,123,273,0])]
noncomputable def stop_G7x58:=[([w1,w4,w2,w38,w11,w0,w7,w5],[1,3,5,13,17,29,33,36,38,48,86,87,88,89,93,0]),([w21,w1,w4,w2,w11,w0,w7,w5],[1,2,3,5,6,9,13,17,31,33,47,86,87,88,89,99,0]),([w1,w152,w2,w3,w11,w0,w5],[1,3,5,12,17,18,23,29,36,38,85,86,88,93,99,115]),([w1,w80,w2,w3,w11,w0,w5],[1,2,3,5,8,9,17,19,27,28,29,31,34,41,86,87]),([w17,w1,w4,w2,w41,w0,w5],[1,3,5,6,9,14,19,20,25,31,34,38,44,87,88,0]),([w112,w1,w4,w3,w0,w5],[3,4,6,8,16,18,23,25,27,29,37,38,86,95,99,107,166]),([w24,w26,w1,w8,w2,w3,w0],[3,4,5,8,14,24,28,29,30,34,38,41,86,89,99,0]),([w219,w1,w4,w2,w3,w0,w5],[1,3,4,5,17,31,32,34,41,87,88,196]),([w1,w80,w2,w3,w287,w0,w5],[3,5,9,19,27,28,29,31,34,41,86,87,188]),([w330,w1,w4,w2,w41,w0,w5],[1,3,5,6,9,13,14,19,20,31,34,38,44,87,88,0])]
noncomputable def stop_G7x59:=[([w1,w19,w37,w4,w3,w0,w5],[1,2,3,6,7,8,18,20,25,27,29,85,86,87,100,0]),([w10,w1,w2,w3,w11,w0,w7,w5],[1,2,3,4,5,6,8,14,23,25,27,32,36,86,87,89,90,120,0]),([w1,w39,w2,w3,w11,w0,w5],[3,5,7,10,11,17,18,23,24,25,27,28,29,37,39,47,85,87,88,90,0]),([w169,w1,w4,w2,w11,w0,w7,w5],[1,2,3,5,6,9,10,12,13,17,20,29,31,86,87,89,99,126]),([w28,w1,w4,w2,w3,w38,w0,w5],[1,3,4,5,17,23,25,29,38,86,87,88,93,100,115,126]),([w18,w1,w4,w2,w3,w38,w0],[1,3,4,14,17,25,33,38,87,88,93]),([w28,w1,w4,w2,w3,w33,w0,w5],[1,3,5,7,17,20,23,25,32,86,87,88,93,115,0]),([w18,w1,w4,w2,w3,w33,w0],[3,5,7,14,17,20,25,87,88,166]),([w355,w4,w2,w3,w0,w5],[2,3,4,6,8,9,14,17,23,25,27,28,29,90,99]),([w1,w4,w2,w60,w3,w0,w22,w5],[3,4,5,17,23,24,25,34,88,115,196]),([w27,w1,w4,w2,w35,w0,w5],[2,3,4,6,9,14,17,25,29,33,36,87,88,89,99,0]),([w18,w1,w4,w2,w35,w0,w5],[3,5,7,17,23,25,28,29,87,88,166]),([w1,w8,w2,w3,w109,w0,w5],[1,3,5,17,19,23,25,27,28,33,34,38,87,99,100]),([w18,w1,w4,w2,w64,w0,w5],[2,3,5,17,23,25,28,32,87,88,166]),([w1,w39,w4,w2,w3,w0,w5,w61],[1,3,7,14,23,25,28,44,54,88,93,134,0]),([w59,w51,w4,w2,w3,w0,w5],[1,3,8,13,14,17,23,27,87,93,99])]
noncomputable def stop_G7x60:=[([w74,w1,w8,w2,w3,w0,w5],[3,4,8,9,17,23,24,28,29,33,37,38,43,44,85,87,89,90,100,117,0]),([w62,w17,w1,w4,w2,w3,w0],[2,3,6,8,14,19,26,32,34,87,89,100]),([w1,w19,w4,w3,w0,w104,w5],[2,3,4,5,8,17,20,23,27,29,37,41,86,87,93,196,0]),([w30,w1,w4,w3,w0,w81,w5],[1,3,7,8,17,25,28,52,59,86,93,99,0])]
noncomputable def stop_G7x61:=[([w74,w28,w1,w4,w2,w3,w5],[1,3,4,5,17,18,29,34,36,38,43,86,88,94,115,0]),([w21,w17,w1,w4,w2,w3,w0],[2,3,4,5,6,22,25,26,32,34,87,88,89]),([w10,w1,w19,w4,w3,w0,w7,w5],[2,3,5,6,14,20,23,25,29,31,32,45,86,87,93,98,188,0]),([w25,w1,w4,w3,w0,w9,w5],[2,3,4,8,9,17,20,23,25,27,52,87,107,166,232,267,0]),([w98,w1,w4,w2,w3,w0,w9,w7],[2,3,4,6,8,9,13,14,20,23,24,25,28,32,88,89,96,120,123,0]),([w25,w1,w4,w3,w0,w9,w7],[2,3,4,6,9,13,14,20,23,25,27,29,61,73,93,107,232,267,272,0])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BN (BL stop_G7x6) (BL stop_G7x7)))) (BN (BN (BN (BL stop_G7x8) (BL stop_G7x9)) (BN (BL stop_G7x10) (BL stop_G7x11))) (BN (BN (BL stop_G7x12) (BL stop_G7x13)) (BN (BL stop_G7x14) (BL stop_G7x15))))) (BN (BN (BN (BN (BL stop_G7x16) (BL stop_G7x17)) (BN (BL stop_G7x18) (BL stop_G7x19))) (BN (BN (BL stop_G7x20) (BL stop_G7x21)) (BN (BL stop_G7x22) (BL stop_G7x23)))) (BN (BN (BN (BL stop_G7x24) (BL stop_G7x25)) (BN (BL stop_G7x26) (BL stop_G7x27))) (BN (BN (BL stop_G7x28) (BL stop_G7x29)) (BL stop_G7x30))))) (BN (BN (BN (BN (BN (BL stop_G7x31) (BL stop_G7x32)) (BN (BL stop_G7x33) (BL stop_G7x34))) (BN (BN (BL stop_G7x35) (BL stop_G7x36)) (BN (BL stop_G7x37) (BL stop_G7x38)))) (BN (BN (BN (BL stop_G7x39) (BL stop_G7x40)) (BN (BL stop_G7x41) (BL stop_G7x42))) (BN (BN (BL stop_G7x43) (BL stop_G7x44)) (BN (BL stop_G7x45) (BL stop_G7x46))))) (BN (BN (BN (BN (BL stop_G7x47) (BL stop_G7x48)) (BN (BL stop_G7x49) (BL stop_G7x50))) (BN (BL stop_G7x51) (BN (BL stop_G7x52) (BL stop_G7x53)))) (BN (BN (BN (BL stop_G7x54) (BL stop_G7x55)) (BN (BL stop_G7x56) (BL stop_G7x57))) (BN (BN (BL stop_G7x58) (BL stop_G7x59)) (BN (BL stop_G7x60) (BL stop_G7x61)))))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x22 : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x23 : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x24 : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x25 : K true stop_T stop_t 6 stop_D6 stop_G7x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x26 : K true stop_T stop_t 6 stop_D6 stop_G7x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x27 : K true stop_T stop_t 6 stop_D6 stop_G7x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x28 : K true stop_T stop_t 6 stop_D6 stop_G7x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x29 : K true stop_T stop_t 6 stop_D6 stop_G7x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x30 : K true stop_T stop_t 6 stop_D6 stop_G7x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x31 : K true stop_T stop_t 6 stop_D6 stop_G7x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x32 : K true stop_T stop_t 6 stop_D6 stop_G7x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x33 : K true stop_T stop_t 6 stop_D6 stop_G7x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x34 : K true stop_T stop_t 6 stop_D6 stop_G7x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x35 : K true stop_T stop_t 6 stop_D6 stop_G7x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x36 : K true stop_T stop_t 6 stop_D6 stop_G7x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x37 : K true stop_T stop_t 6 stop_D6 stop_G7x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x38 : K true stop_T stop_t 6 stop_D6 stop_G7x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x39 : K true stop_T stop_t 6 stop_D6 stop_G7x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x40 : K true stop_T stop_t 6 stop_D6 stop_G7x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x41 : K true stop_T stop_t 6 stop_D6 stop_G7x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x42 : K true stop_T stop_t 6 stop_D6 stop_G7x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x43 : K true stop_T stop_t 6 stop_D6 stop_G7x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x44 : K true stop_T stop_t 6 stop_D6 stop_G7x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x45 : K true stop_T stop_t 6 stop_D6 stop_G7x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x46 : K true stop_T stop_t 6 stop_D6 stop_G7x46 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x47 : K true stop_T stop_t 6 stop_D6 stop_G7x47 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x48 : K true stop_T stop_t 6 stop_D6 stop_G7x48 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x49 : K true stop_T stop_t 6 stop_D6 stop_G7x49 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x50 : K true stop_T stop_t 6 stop_D6 stop_G7x50 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x51 : K true stop_T stop_t 6 stop_D6 stop_G7x51 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x52 : K true stop_T stop_t 6 stop_D6 stop_G7x52 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x53 : K true stop_T stop_t 6 stop_D6 stop_G7x53 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x54 : K true stop_T stop_t 6 stop_D6 stop_G7x54 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x55 : K true stop_T stop_t 6 stop_D6 stop_G7x55 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x56 : K true stop_T stop_t 6 stop_D6 stop_G7x56 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x57 : K true stop_T stop_t 6 stop_D6 stop_G7x57 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x58 : K true stop_T stop_t 6 stop_D6 stop_G7x58 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x59 : K true stop_T stop_t 6 stop_D6 stop_G7x59 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x60 : K true stop_T stop_t 6 stop_D6 stop_G7x60 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x61 : K true stop_T stop_t 6 stop_D6 stop_G7x61 = true := by decide +kernel
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x4) (LL stop_B stop_W stop_I6 stop_C7x5)) (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LL stop_B stop_W stop_I6 stop_C7x7)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LL stop_B stop_W stop_I6 stop_C7x9)) (LN (LL stop_B stop_W stop_I6 stop_C7x10) (LL stop_B stop_W stop_I6 stop_C7x11))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LL stop_B stop_W stop_I6 stop_C7x13)) (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LL stop_B stop_W stop_I6 stop_C7x15))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x16) (LL stop_B stop_W stop_I6 stop_C7x17)) (LN (LL stop_B stop_W stop_I6 stop_C7x18) (LL stop_B stop_W stop_I6 stop_C7x19))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x20) (LL stop_B stop_W stop_I6 stop_C7x21)) (LN (LL stop_B stop_W stop_I6 stop_C7x22) (LL stop_B stop_W stop_I6 stop_C7x23)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x24) (LL stop_B stop_W stop_I6 stop_C7x25)) (LN (LL stop_B stop_W stop_I6 stop_C7x26) (LL stop_B stop_W stop_I6 stop_C7x27))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x28) (LL stop_B stop_W stop_I6 stop_C7x29)) (LL stop_B stop_W stop_I6 stop_C7x30))))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x31) (LL stop_B stop_W stop_I6 stop_C7x32)) (LN (LL stop_B stop_W stop_I6 stop_C7x33) (LL stop_B stop_W stop_I6 stop_C7x34))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x35) (LL stop_B stop_W stop_I6 stop_C7x36)) (LN (LL stop_B stop_W stop_I6 stop_C7x37) (LL stop_B stop_W stop_I6 stop_C7x38)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x39) (LL stop_B stop_W stop_I6 stop_C7x40)) (LN (LL stop_B stop_W stop_I6 stop_C7x41) (LL stop_B stop_W stop_I6 stop_C7x42))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x43) (LL stop_B stop_W stop_I6 stop_C7x44)) (LN (LL stop_B stop_W stop_I6 stop_C7x45) (LL stop_B stop_W stop_I6 stop_C7x46))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x47) (LL stop_B stop_W stop_I6 stop_C7x48)) (LN (LL stop_B stop_W stop_I6 stop_C7x49) (LL stop_B stop_W stop_I6 stop_C7x50))) (LN (LL stop_B stop_W stop_I6 stop_C7x51) (LN (LL stop_B stop_W stop_I6 stop_C7x52) (LL stop_B stop_W stop_I6 stop_C7x53)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x54) (LL stop_B stop_W stop_I6 stop_C7x55)) (LN (LL stop_B stop_W stop_I6 stop_C7x56) (LL stop_B stop_W stop_I6 stop_C7x57))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x58) (LL stop_B stop_W stop_I6 stop_C7x59)) (LN (LL stop_B stop_W stop_I6 stop_C7x60) (LL stop_B stop_W stop_I6 stop_C7x61)))))))
noncomputable def stop_G8x0:=[([w73,w1,w4,w2,w3,w14,w0],[1,3,5,7,8,9,14,20,25,27,28,30,41,44,86,87,89,96,99,100,230]),([w10,w1,w19,w4,w3,w0,w5],[2,3,4,5,8,14,20,23,29,31,32,37,45,86,93,98,100,196,0])]
noncomputable def stop_G8x1:=[([w17,w28,w1,w4,w2,w3,w0,w5],[1,2,3,5,6,7,9,14,17,20,25,31,32,36,41,81,85,87,88,90,93,99,100,137,175,0]),([w319,w1,w4,w2,w3,w0,w5],[2,3,4,6,9,12,14,17,27,29,87,88,89,94,99])]
noncomputable def stop_G8x2:=[([w10,w1,w2,w3,w11,w0,w5],[1,2,3,4,5,8,9,14,17,23,25,27,32,33,36,37,81,86,87,98,100,106,112,119,0]),([w24,w1,w4,w2,w3,w7,w5],[1,3,4,5,8,14,17,20,23,25,27,28,31,34,37,38,50,81,87,94,99,0]),([w21,w1,w4,w2,w3,w0,w7],[2,3,4,6,13,14,20,23,25,29,31,32,36,61,87,88,89,94,99,271,274,275,0]),([w206,w1,w4,w2,w3,w0,w5],[3,4,9,14,17,23,25,29,36,38,39,61,87,90,93,94,95,99,100,166,271,273,276]),([w125,w1,w4,w2,w3,w0,w5],[1,3,5,6,7,9,14,19,24,25,28,29,44,79,87,88,90,96,99,100,268,0]),([w51,w4,w2,w3,w0,w5],[1,2,3,4,5,8,9,14,17,23,25,27,28,44,49,81,87,281,0]),([w52,w1,w4,w2,w3,w5],[1,2,3,4,5,8,9,14,17,18,19,23,24,25,27,28,29,34,81,99,285,0]),([w320,w1,w4,w2,w3,w0,w5],[3,4,8,14,17,23,27,32,33,38,87,88,89,94,99])]
noncomputable def stop_G8x3:=[([w238,w1,w4,w2,w3,w0,w5],[2,3,4,5,8,9,14,16,17,18,20,23,24,25,29,81,86,87,89,90,91,92,95,98,99]),([w17,w1,w4,w2,w3,w108,w0,w5],[2,3,4,6,9,14,17,19,23,32,34,36,43,49,55,85,87,88,89,90,93,94,99,162,0]),([w180,w1,w4,w2,w3,w0,w5],[1,3,4,5,8,9,17,23,25,30,32,36,37,38,81,90,98,99,0]),([w92,w1,w4,w2,w3,w0,w5],[1,2,3,4,5,8,9,14,17,20,23,29,34,36,68,81,86,90,91,98,99,0]),([w1,w4,w2,w3,w110,w0,w5],[2,3,5,14,17,19,27,29,31,33,36,81,87,94,99,100,142,166,196,0])]
noncomputable def stop_G8x4:=[([w1,w4,w2,w3,w108,w0,w5],[1,2,3,4,5,8,14,17,20,23,27,29,34,86,90,94,99,141,0]),([w1,w32,w4,w2,w3,w0,w7,w5],[2,3,6,7,8,14,23,25,28,32,36,81,88,89,94,99,0]),([w1,w4,w2,w3,w118,w0,w5],[2,3,4,6,8,14,17,20,23,27,31,32,34,81,88,89,95,99,141,196,217,218,0]),([w1,w8,w4,w2,w3,w0,w7,w5],[3,4,8,13,14,17,20,23,25,29,31,38,44,59,81,85,87,88,89,90,93,94,98,99,225,226,229,0]),([w1,w4,w2,w3,w478,w0,w5],[2,3,4,5,8,9,14,17,20,25,27,29,86,87,90,91,98,99,0]),([w1,w39,w4,w2,w3,w0,w7,w5],[2,3,6,7,8,13,14,17,19,20,23,25,32,39,49,73,81,85,87,88,89,94,100,134,166,253,254,0]),([w1,w4,w2,w3,w0,w9],[2,3,4,6,9,14,20,23,25,27,28,29,61,94,96,271,272,0])]
noncomputable def stop_G8x5:=[([w1,w4,w416,w2,w3,w0,w5],[1,2,3,5,8,9,14,17,19,24,29,31,81,94,99,100]),([w1,w4,w413,w2,w3,w0,w5],[1,3,4,5,8,9,17,23,25,28,29,34,36,38,41,81,89,90,99,100,0])]
noncomputable def stop_G8x6:=[([w1,w37,w4,w2,w3,w0,w15,w5],[2,3,6,7,8,14,17,19,20,23,25,27,32,34,85,87,89,90,93,99,100,102,103,0]),([w17,w1,w4,w2,w3,w0,w40,w5],[2,3,4,6,14,17,19,24,32,34,36,43,49,55,81,85,87,88,89,90,93,99,110,148,0]),([w17,w1,w4,w2,w3,w0,w15,w5],[3,6,14,17,19,20,24,25,32,34,36,38,81,85,87,88,89,90,99,100,110,166,168,0]),([w26,w1,w4,w2,w3,w0,w5,w500],[2,3,4,8,17,34,37,86,90,93,94,99,185,210]),([w1,w4,w2,w3,w0,w103,w5],[3,4,5,8,14,16,17,20,23,25,27,37,81,90,94,95,98,99,166,188,210,211,0]),([w1,w4,w2,w3,w0,w82,w5],[2,3,4,6,9,14,17,23,27,32,34,41,70,81,88,90,94,99,115,201,222,223,0])]
noncomputable def stop_G8x7:=[([w1,w4,w2,w3,w0,w301,w5],[2,3,4,6,9,14,17,19,23,25,28,34,36,43,44,49,78,88,94,95,98,100,103,136,137,0]),([w1,w4,w2,w3,w0,w40,w5],[2,3,4,6,14,17,19,20,24,29,34,36,87,88,90,92,94,103,137,148,151,0]),([w18,w1,w4,w2,w3,w0,w15,w5],[1,3,4,5,9,14,17,19,22,24,25,34,38,44,62,87,88,89,93,99,100,103,200,0]),([w73,w1,w4,w2,w3,w0,w7,w5],[2,3,6,14,17,20,23,25,27,29,39,41,45,81,87,89,94,99,0])]
noncomputable def stop_G8x8:=[([w169,w1,w4,w2,w3,w11,w0,w5],[1,2,3,5,6,9,17,20,27,28,29,31,33,36,86,87,88,99,100,112,142,0]),([w17,w10,w1,w2,w3,w0,w5],[2,3,4,5,8,14,17,20,23,25,27,32,34,35,37,43,87,90,100,106,166,172,0]),([w1,w4,w2,w3,w0,w15,w5,w61],[1,3,5,6,9,14,20,25,28,29,33,38,40,44,51,88,89,94,99,100,0]),([w18,w1,w4,w2,w0,w7,w5],[1,3,5,9,13,14,17,19,20,23,24,31,38,44,75,81,87,88,98,99,265,269,0]),([w27,w28,w1,w4,w2,w0,w5],[2,3,5,6,9,14,17,19,20,24,25,28,29,94,99,0]),([w28,w1,w152,w4,w2,w3,w0,w5],[3,5,6,19,20,25,28,31,41,71,99,100,115,188]),([w1,w4,w2,w23,w3,w14,w0,w5],[1,3,9,14,17,23,25,27,29,87,93,99,271,0]),([w122,w1,w4,w2,w3,w14,w0,w5],[1,3,7,8,14,17,20,23,25,27,29,36,86,87,93,96,99,268,0]),([w1,w4,w2,w117,w0,w5],[2,3,5,9,14,17,20,23,27,28,29,33,34,81,98,99,0])]
noncomputable def stop_G8x9:=[([w28,w1,w4,w2,w3,w11,w0,w5],[1,3,4,5,17,18,19,25,29,36,38,81,86,87,88,99,100,121,130,131,0]),([w24,w1,w4,w2,w3,w11,w0,w5],[1,3,5,9,17,19,25,26,27,29,33,34,37,38,81,86,87,100,0]),([w59,w1,w4,w2,w3,w11,w0,w5],[1,3,5,9,10,17,25,26,28,29,30,33,36,38,86,87,88,90,93,94,99,146,0]),([w17,w1,w4,w2,w3,w0,w5,w90],[1,3,8,17,19,20,32,34,38,86,87,90,93,100,106,0]),([w91,w26,w1,w4,w2,w3,w0,w5],[1,3,4,6,9,14,20,22,25,26,28,29,31,32,33,38,61,86,90,99,115,0]),([w24,w26,w1,w4,w2,w3,w0,w5],[2,3,4,5,17,19,28,34,86,88,90,94,99,115,0]),([w28,w1,w8,w4,w2,w3,w0,w5],[1,3,4,5,8,9,17,19,23,25,29,31,33,38,41,71,86,87,88,89,90,99,100,0]),([w59,w1,w8,w4,w2,w3,w0,w5],[3,4,8,17,23,25,26,30,33,38,87,88,89,93,94,99,230,0])]
noncomputable def stop_G8x10:=[([w1,w4,w2,w3,w11,w0,w7,w5],[1,2,3,5,6,7,9,14,17,20,25,29,31,36,44,81,87,88,90,94,100,121,122,0]),([w1,w4,w20,w3,w0,w15,w5],[3,4,14,17,19,20,25,27,29,31,34,36,61,62,79,88,94,100,115,190,196,0])]
noncomputable def stop_G8x11:=[([w29,w1,w37,w4,w2,w3,w0,w5],[2,3,6,7,8,14,17,19,20,24,25,32,34,35,36,89,90,99,100,105,0]),([w10,w1,w37,w4,w2,w3,w0,w5],[1,2,3,7,8,14,17,20,25,37,86,87,89,90,93,100,106,0]),([w44,w1,w4,w2,w0,w7,w5],[2,3,4,6,9,14,15,17,19,20,23,24,31,33,44,81,86,87,89,90,99,121,178,0]),([w26,w29,w1,w4,w2,w3,w0,w5],[2,3,4,8,9,14,28,86,89,99,115,196,0]),([w26,w10,w1,w4,w2,w3,w0,w5],[3,4,5,8,14,20,31,32,37,38,86,88,90,99,115,161,166,196,0]),([w29,w1,w153,w4,w2,w3,w0,w5],[3,7,8,14,24,25,28,36,63,89,99,141,196,217]),([w1,w8,w4,w2,w3,w14,w0],[3,4,9,14,17,20,23,25,28,29,33,38,44,59,61,70,86,89,93,94,96,98,99,100,166,201,230,231,0]),([w1,w4,w2,w3,w14,w0,w7,w5],[2,3,4,6,14,17,20,23,27,86,87,88,89,93,94,96,99,121,0]),([w1,w4,w2,w3,w14,w0,w42,w5],[1,3,5,8,14,17,20,23,25,27,28,52,87,93,96,99,188,273,296,0])]
noncomputable def stop_G8x12:=[([w16,w4,w2,w3,w0,w5],[2,3,4,5,8,14,17,19,20,24,31,32,34,36,41,91,94,100,187,0]),([w92,w1,w8,w4,w2,w3,w0,w5],[3,4,8,9,14,17,23,29,33,34,38,41,89,90,94,98,99,100,191,0])]
noncomputable def stop_G8x13:=[([w59,w1,w37,w4,w2,w3,w0,w5],[3,7,8,9,10,14,17,20,23,25,27,30,38,39,40,87,89,90,93,94,99]),([w24,w17,w1,w4,w2,w3,w0,w5],[1,3,4,5,14,17,19,26,27,34,36,37,38,49,81,86,87,89,90,93,94,100,0]),([w59,w17,w1,w4,w2,w3,w0,w5],[3,9,14,17,26,32,36,38,40,55,87,88,89,93,94,99,166]),([w1,w32,w2,w3,w0,w15,w5],[2,3,6,7,8,14,23,24,25,27,28,32,36,94,99,0]),([w1,w8,w2,w3,w0,w15,w5],[3,4,8,17,19,23,24,25,27,29,33,34,38,41,89,90,98,99,100,191,194,0]),([w26,w1,w4,w2,w3,w0,w5,w90],[1,2,3,4,8,17,20,31,37,86,90,93,99,185,196,0]),([w26,w28,w1,w4,w2,w3,w0,w5],[3,5,6,19,25,28,41,94,99,115,188,0])]
noncomputable def stop_G8x14:=[([w26,w1,w4,w2,w23,w3,w0,w5],[3,9,14,17,25,27,29,31,32,37,38,51,63,87,93,94,99,115,131,161,166,0]),([w28,w18,w1,w4,w2,w3,w0,w5],[1,3,5,9,14,17,24,25,29,38,41,87,88,93,94,99,265,0]),([w125,w18,w1,w4,w2,w3,w0,w5],[2,3,4,5,13,17,23,24,87,88,94,96,99,166,0]),([w206,w18,w1,w4,w2,w3,w0,w5],[3,4,17,22,23,25,29,38,39,87,88,93,99,166,0]),([w59,w18,w1,w4,w2,w3,w0,w5],[1,3,8,13,14,17,23,29,38,87,93,94,99,273])]
noncomputable def stop_G8x15:=[([w1,w4,w2,w11,w0,w7,w5],[2,3,5,9,10,12,13,14,17,20,29,31,33,36,48,81,86,88,89,90,99,121,122,125,0]),([w17,w1,w4,w2,w3,w33,w0,w5],[1,3,4,9,17,20,25,32,34,35,36,37,38,55,85,87,88,90,93,106,110,165,0]),([w17,w1,w4,w2,w3,w0,w7,w5],[2,3,4,6,14,17,19,25,32,36,81,85,87,88,89,90,93,94,121,141,173,0]),([w26,w1,w4,w2,w3,w0,w103,w5],[3,4,5,17,20,25,37,38,63,86,88,90,94,99,115,161,166,185,0]),([w1,w4,w2,w3,w0,w479,w5],[3,4,9,12,14,17,25,27,30,38,41,88,90,94,98,99,115]),([w10,w1,w4,w2,w3,w0,w104,w5],[2,3,4,5,8,17,20,23,30,32,37,45,86,87,88,89,93,99,115,185,196,244,0]),([w57,w1,w4,w3,w0,w5],[1,2,3,4,5,6,8,9,14,20,23,25,27,28,29,81,87,95,282,0])]
noncomputable def stop_G8x16:=[([w1,w4,w2,w3,w0,w137,w5],[1,2,3,4,5,6,8,9,10,14,17,19,20,23,24,25,79,81,84,87,89,90,91,92,94,98,0]),([w1,w4,w2,w3,w38,w0,w5],[3,4,8,9,17,23,25,27,29,33,34,38,87,90,93,94,99,100,132,142,143,0]),([w17,w1,w4,w2,w3,w0,w5,w168],[1,3,8,17,19,20,25,27,32,33,34,36,38,87,90,93,99,106,164,0]),([w1,w4,w2,w3,w33,w0,w5],[2,3,4,8,9,17,20,23,25,27,32,37,87,90,93,94,99,100,144,164,165,0]),([w1,w4,w2,w3,w0,w488,w5],[2,3,6,9,14,17,18,23,27,31,33,81,87,89,90,94,95,100,0]),([w73,w1,w4,w2,w3,w0,w15,w5],[2,3,4,6,8,9,17,19,25,29,34,41,87,88,89,90,99,100,103,191,0]),([w1,w4,w2,w12,w0,w7,w5],[2,3,4,6,9,12,14,19,20,25,28,44,61,94,99,0]),([w18,w1,w4,w2,w3,w0,w7,w5],[1,3,4,5,14,17,23,25,31,38,41,81,87,88,93,94,99,0]),([w1,w4,w2,w3,w0,w291,w5],[2,3,4,8,9,14,17,23,24,25,36,81,87,90,93,94,99,100,0]),([w1,w4,w2,w3,w0,w43,w5],[2,3,4,6,8,9,14,17,23,30,36,41,70,81,87,89,90,94,95,99,100,271,283,0]),([w1,w4,w2,w3,w136,w0,w5],[2,3,5,6,8,9,14,20,27,28,44,90,96,98,99,100,268,273,0]),([w1,w4,w2,w3,w0,w480,w5],[2,3,5,6,14,20,25,30,33,41,81,94,98,99]),([w1,w4,w2,w3,w0,w42,w5],[2,3,4,6,14,17,20,23,25,27,28,41,51,61,87,88,90,94,96,99,100,268,271,296,0]),([w1,w4,w2,w3,w458,w0,w5],[1,3,5,7,8,14,17,24,25,27,28,29,33,40,87,88,90,94,99,100])]
noncomputable def stop_G8x17:=[([w1,w4,w2,w3,w38,w11,w0,w5],[1,3,4,5,9,10,17,28,29,31,33,34,36,38,86,87,88,93,100,112,127,142,0]),([w1,w4,w2,w3,w0,w9,w7,w5],[2,3,4,6,8,13,17,20,23,25,27,31,87,88,89,93,94,96,99,123,264,271,272,0])]
noncomputable def stop_G8x18:=[([w59,w44,w1,w4,w2,w3,w0,w5],[1,3,4,9,17,23,25,31,33,38,39,41,55,61,86,87,88,89,90,94,99,115]),([w10,w1,w32,w4,w2,w3,w0,w5],[1,3,7,8,17,20,30,31,37,86,87,90,93,99,100,134,185,0]),([w1,w4,w2,w12,w3,w0,w15,w5],[3,4,5,6,19,25,28,29,88,94,99,103,188,0]),([w1,w4,w2,w60,w3,w0,w15,w5],[3,4,5,17,19,23,24,25,28,29,34,62,87,88,103,137,196,0]),([w1,w4,w2,w3,w14,w0,w15,w5],[2,3,4,5,17,19,20,24,28,34,86,87,88,94,99,102,115,0]),([w29,w1,w8,w4,w2,w3,w0,w5],[3,4,8,9,17,25,29,33,34,38,41,89,90,99,100,191,217,0]),([w10,w1,w8,w4,w2,w3,w0,w5],[2,3,4,8,17,20,25,33,34,37,38,87,89,93,98,99,196,0]),([w1,w47,w4,w2,w3,w0,w5],[1,2,3,4,5,6,8,14,20,23,32,36,37,67,81,94,98,99,100,0])]
noncomputable def stop_G8x19:=[([w1,w4,w2,w3,w0,w22,w15,w5],[3,4,5,17,19,20,24,25,28,34,62,88,94,99,100,115,191,196,201,202,0]),([w24,w28,w1,w4,w2,w3,w5],[1,3,5,9,14,17,19,20,23,24,25,26,29,31,34,37,38,81,87,99,0]),([w24,w1,w4,w2,w23,w3,w0],[1,2,3,4,5,6,9,14,18,26,27,29,30,32,34,35,50,87,94,96,99,115,233,0]),([w24,w59,w1,w4,w2,w3,w0],[3,4,9,10,17,25,27,29,30,38,87,88,89,94,99,0])]
noncomputable def stop_G8x20:=[([w322,w1,w4,w2,w3,w0,w5],[1,3,5,7,18,19,20,23,24,28,29,31,34,88,99,100,141]),([w1,w32,w4,w2,w23,w3,w0,w5],[1,3,6,7,8,14,24,25,26,29,31,32,36,62,93,99,134,0]),([w36,w1,w4,w2,w3,w0,w5],[2,3,5,7,8,14,17,19,24,29,31,34,36,40,81,88,94,99,100,103,115,137,198,0]),([w62,w1,w4,w2,w3,w0,w15],[3,4,9,14,17,19,25,26,27,29,34,36,61,62,87,88,94,98,100,115,196,201,205,0]),([w310,w1,w4,w2,w3,w0,w5],[2,3,4,9,14,17,23,25,27,34,36,37,40,79,81,88,93,94,100,115,196,201,0]),([w1,w8,w4,w2,w23,w3,w0,w5],[1,3,5,9,17,23,25,32,34,38,41,87,89,90,93,98,99,113,115,142,0]),([w1,w4,w2,w3,w14,w0,w111],[2,3,4,6,8,9,14,23,25,27,29,30,34,86,89,94,96,99,0])]
noncomputable def stop_G8x21:=[([w129,w1,w4,w2,w3,w0,w5],[2,3,4,8,9,14,17,20,23,24,25,30,81,87,90,94,98,99,0]),([w1,w32,w4,w2,w3,w0,w15,w5],[2,3,7,8,14,19,25,30,86,88,89,90,99,115,134,0]),([w1,w8,w4,w2,w3,w0,w15,w5],[3,4,8,17,19,25,29,33,34,38,41,44,85,87,88,89,90,93,98,99,100,103,113,194,0]),([w27,w29,w1,w4,w2,w3,w0,w5],[2,3,6,14,17,20,25,28,36,89,94,99,217,0]),([w18,w29,w1,w4,w2,w3,w0,w5],[1,3,4,5,9,14,17,19,23,25,34,38,39,41,63,86,87,88,89,93,99,217,0]),([w27,w10,w1,w4,w2,w3,w0,w5],[1,3,4,5,8,14,20,23,28,30,32,34,37,38,71,86,87,89,90,99,100,120,247,0]),([w18,w10,w1,w4,w2,w3,w0,w5],[1,3,5,9,17,23,25,32,37,38,41,87,88,90,93,98,99,100,0]),([w45,w1,w4,w2,w3,w0,w5],[2,3,4,9,17,20,23,31,34,39,41,61,86,94,99,100,141,217,258,0])]
noncomputable def stop_G8x22:=[([w17,w29,w1,w4,w2,w3,w0,w5],[2,3,4,6,14,17,19,23,25,32,34,49,88,89,90,99,100,169,0]),([w17,w10,w1,w4,w2,w3,w0,w5],[2,3,4,8,14,17,20,25,32,34,37,86,87,88,90,93,100,110,166,0]),([w1,w4,w2,w3,w0,w22],[2,3,4,5,8,9,14,17,20,23,27,29,31,34,94,100,201,202,0]),([w26,w29,w1,w2,w3,w0,w5],[2,3,4,6,9,14,17,23,24,25,27,28,29,36,61,94,99,0]),([w26,w10,w1,w2,w3,w0,w5],[2,3,4,5,8,14,16,17,20,23,27,31,32,37,58,86,90,99,100,120,166,185,215,0]),([w1,w8,w4,w2,w3,w0,w82,w5],[2,3,4,6,8,9,17,23,29,30,33,34,38,44,59,85,87,88,89,90,93,98,99,115,191,222,223,0]),([w1,w4,w2,w3,w0,w7,w5,w61],[1,3,4,5,6,14,23,38,44,81,87,88,89,94,99,265,268,0]),([w1,w4,w100,w2,w3,w0,w5],[2,3,4,17,19,22,31,34,41,61,86,90,99,100,103,115,137,196,0]),([w1,w4,w154,w2,w3,w0,w5],[1,2,3,5,6,18,20,28,29,31,81,94,98,99,100,0]),([w1,w154,w2,w3,w0,w5],[2,3,4,5,8,14,17,20,25,27,28,29,81,98,99,100,0]),([w1,w4,w58,w2,w3,w0,w5],[1,2,3,4,5,8,14,19,20,25,30,32,37,86,87,90,98,99,100,0]),([w1,w58,w2,w3,w0,w5],[1,2,3,4,5,6,8,14,19,20,23,25,27,32,37,87,98,99,100,301,0]),([w1,w4,w414,w2,w3,w0,w5],[3,4,5,8,19,23,29,31,34,36,39,41,81,99,100,196,0])]
noncomputable def stop_G8x23:=[([w10,w1,w4,w2,w3,w64,w0,w5],[2,3,4,5,8,14,17,20,23,28,31,32,37,41,45,86,87,88,100,106,166,196,239,0]),([w10,w1,w4,w2,w12,w3,w0,w5],[3,4,9,13,14,20,23,25,28,29,30,34,37,40,61,86,87,100,188,0]),([w10,w1,w4,w2,w3,w14,w0,w5],[3,4,8,17,20,23,25,30,70,87,93,99,188,196,210,230,0])]
noncomputable def stop_G8x24:=[([w1,w19,w4,w3,w0,w5],[1,2,3,4,5,6,8,14,19,20,23,27,31,32,34,41,95,98,100,196,237,0])]
noncomputable def stop_G8x25:=[([w1,w37,w4,w2,w3,w14,w0,w5],[1,2,3,7,8,10,14,17,20,23,24,25,27,29,86,87,93,94,96,99,0]),([w18,w1,w4,w2,w3,w11,w0,w5],[1,3,4,5,14,17,19,25,28,33,38,41,81,87,88,90,100,0]),([w17,w44,w1,w4,w2,w0,w5],[3,4,6,9,17,18,20,22,27,31,34,35,38,41,85,87,89,90,100,166,0]),([w17,w1,w4,w2,w3,w14,w0,w5],[2,3,4,14,17,19,20,25,27,36,52,55,86,87,88,90,93,94,96,99,110,166,0]),([w16,w4,w2,w3,w0,w15,w5],[2,3,4,5,14,17,19,24,25,29,31,33,34,36,62,78,88,94,100,101,115,187,0]),([w1,w4,w2,w3,w277,w0,w5],[2,3,4,5,6,9,14,17,25,27,28,29,81,87,88,90,94,98,99,0]),([w1,w4,w2,w3,w109,w0,w5],[2,3,5,17,19,25,27,29,37,41,81,86,90,99,100,196,0]),([w105,w1,w4,w2,w3,w14,w0,w5],[3,4,8,17,20,24,25,28,29,37,52,93,94,99,100,188,293,0])]
noncomputable def stop_G8x26:=[([w17,w1,w4,w2,w3,w11,w0,w5],[2,3,4,5,6,14,17,25,28,29,32,34,81,85,87,88,90,93,100,110,0]),([w1,w32,w4,w2,w3,w31,w0,w5],[3,7,8,17,23,25,27,29,30,31,36,37,62,90,99,134,0]),([w85,w1,w4,w2,w0,w5],[1,3,4,9,14,17,20,23,24,31,34,38,44,61,81,90,99,184,0]),([w26,w29,w1,w4,w2,w3,w5],[3,4,5,8,9,14,17,24,25,28,29,31,34,37,90,99,100,166,196,0]),([w1,w4,w2,w3,w35,w0,w5],[2,3,4,6,8,14,17,23,25,28,29,33,36,87,88,90,94,99,100,132,142,221,0]),([w73,w10,w1,w4,w2,w3,w0],[2,3,4,6,8,9,23,25,29,30,32,37,41,86,89,90,98,99,100,0]),([w1,w4,w2,w3,w64,w0,w5],[2,3,4,5,8,14,17,20,23,25,28,32,36,40,41,87,88,90,94,99,100,144,164,239,0]),([w27,w1,w4,w2,w3,w14,w0,w5],[2,3,6,14,17,20,23,25,27,36,86,87,89,93,94,96,99,0]),([w1,w4,w2,w3,w196,w0,w5],[1,3,4,5,8,9,14,17,23,25,26,27,28,29,32,38,81,87,90,93,94,99,100,0]),([w1,w4,w2,w3,w477,w0,w5],[1,3,5,7,8,9,14,17,20,25,27,29,31,81,90,99,100]),([w1,w4,w2,w444,w3,w0,w5],[1,3,5,6,9,14,19,20,25,27,34,37,38,44,75,87,90,98,99,100]),([w18,w1,w4,w2,w3,w14,w0,w5],[1,3,9,17,23,25,27,30,87,93,94,96,99,0]),([w1,w4,w2,w3,w41,w0,w5],[1,2,3,4,5,8,14,17,25,27,31,41,81,87,88,90,98,99,100,0])]
noncomputable def stop_G8x27:=[([w74,w1,w4,w2,w3,w0,w5],[2,3,4,6,9,14,17,20,28,29,36,37,88,89,94,99,100,115,131,139,140,0]),([w170,w1,w4,w2,w3,w0,w5],[2,3,4,6,17,18,20,23,25,28,34,35,36,37,58,85,87,88,90,93,94,95,98,115,131,158,161,0]),([w29,w1,w2,w3,w0,w15,w5],[2,3,4,6,14,17,19,23,24,27,29,36,61,62,63,78,94,99]),([w10,w1,w2,w3,w0,w15,w5],[2,3,4,6,8,9,14,17,23,24,25,27,32,34,40,67,98,99,100,120,185,194,196,0]),([w142,w1,w4,w2,w3,w0,w5],[2,3,4,8,9,17,25,26,27,32,36,49,81,85,87,90,93,94,95,99,164,0])]
noncomputable def stop_G8x28:=[([w329,w1,w4,w2,w3,w0,w5],[2,3,4,6,9,14,23,24,25,28,32,34,53,54,79,88,90,99,122]),([w44,w1,w4,w2,w3,w14,w0,w5],[1,2,3,4,9,17,19,23,24,27,29,31,33,55,61,86,87,99,0]),([w311,w1,w4,w2,w3,w0,w5],[3,4,8,9,14,17,23,25,27,28,29,30,33,34,37,38,41,81,88,90,94,95,99,115,209,210,0]),([w30,w1,w4,w3,w14,w0,w5],[1,3,5,7,8,9,14,17,20,23,25,27,28,29,52,86,93,98,99,0])]
noncomputable def stop_G8x29:=[([w1,w4,w156,w2,w3,w0,w5],[1,3,8,9,17,19,23,24,25,33,38,41,81,87,90,93,94,99,100,0]),([w24,w1,w8,w4,w2,w3,w0],[3,4,9,14,17,20,23,26,29,30,33,34,38,44,61,86,87,89,94,98,100,230,233,0])]
noncomputable def stop_G8x30:=[([w17,w1,w8,w2,w3,w0,w5],[3,4,8,17,19,23,25,27,29,34,36,38,44,49,81,85,87,89,90,93,98,106,112,170,171,0]),([w27,w18,w1,w4,w2,w0,w5],[1,3,5,9,14,17,20,28,29,34,35,36,38,44,87,88,99,265,0]),([w1,w4,w2,w23,w3,w14,w0],[2,3,5,6,7,8,9,14,18,23,25,27,29,32,51,70,87,94,96,99,115,166,230,271,287,0]),([w1,w71,w2,w3,w0,w5],[2,3,8,17,20,25,27,32,33,34,41,81,90,98,99,0]),([w91,w1,w4,w2,w3,w14,w0],[1,3,5,7,8,9,14,20,22,25,27,28,29,30,32,96,98,99,0]),([w59,w1,w4,w2,w3,w14,w0],[3,4,8,17,20,23,27,29,30,38,86,89,94,98,99]),([w1,w80,w2,w3,w0,w5],[2,3,4,6,8,9,14,17,20,23,27,29,31,34,87,90,98,99,302,0])]
noncomputable def stop_G8x31:=[([w1,w4,w2,w3,w102,w11,w0,w5],[1,3,4,5,9,10,17,18,19,23,28,29,33,36,38,43,81,86,88,94,99,100,133,0]),([w44,w1,w32,w4,w2,w3,w0,w5],[1,3,4,7,8,17,24,30,31,33,36,37,41,61,85,86,87,90,99,100,134,166,177,0]),([w26,w44,w1,w4,w2,w3,w0,w5],[2,3,4,17,18,23,27,28,31,33,41,61,85,86,90,99,100,115,166,0]),([w44,w1,w8,w4,w2,w3,w0,w5],[3,4,9,17,31,33,34,38,41,61,86,87,89,90,99,100,112,115,0]),([w85,w1,w32,w4,w2,w3,w0,w5],[3,4,6,7,8,14,24,30,31,34,36,61,62,90,99,122,134,0]),([w62,w1,w4,w2,w3,w0],[2,3,4,6,9,14,17,20,25,26,29,36,61,87,94,98,99,100,205,0]),([w21,w1,w4,w2,w3,w0],[2,3,4,6,14,22,25,26,27,29,40,61,87,94,98,99,274,0])]
noncomputable def stop_G8x32:=[([w17,w1,w4,w2,w3,w0,w5,w61],[1,2,3,5,6,7,14,19,25,28,33,34,44,81,87,88,90,100,144,0]),([w17,w1,w4,w2,w3,w0,w5,w111],[2,3,4,6,9,14,17,19,25,32,34,37,52,87,88,89,90,0]),([w1,w4,w2,w3,w0,w22,w5],[2,3,4,8,9,17,20,23,25,27,34,81,90,93,94,99,100,201,202,0]),([w29,w1,w4,w2,w3,w0,w7,w5],[2,3,4,6,8,14,23,31,32,34,36,89,94,99,0]),([w1,w4,w2,w3,w0,w104,w5],[2,3,4,6,14,17,19,20,23,27,37,81,88,89,94,99,100,115,210,244,246,0]),([w10,w1,w4,w2,w3,w0,w7,w5],[2,3,4,6,13,14,17,20,23,25,31,32,45,61,81,87,88,89,93,94,98,99,100,120,121,188,229,247,0]),([w45,w1,w4,w2,w3,w0,w7,w5],[2,3,4,6,8,13,14,17,20,23,25,29,31,39,81,86,88,89,90,94,99,174,217,257,258,0]),([w1,w4,w2,w3,w7,w5,w111],[2,3,4,6,9,12,14,20,23,25,29,30,31,34,37,52,61,81,87,94,0])]
noncomputable def stop_G8x33:=[([w26,w1,w4,w2,w3,w164,w0,w5],[3,4,5,17,25,28,31,36,63,81,86,88,90,94,115,188]),([w26,w18,w1,w4,w2,w3,w0,w5],[3,9,14,17,22,24,25,29,31,37,38,41,63,87,88,90,93,99,166,0]),([w59,w1,w4,w2,w23,w3,w0,w5],[1,3,4,8,13,17,23,27,30,38,87,93,94,96,99,0])]
noncomputable def stop_G8x34:=[([w1,w4,w2,w31,w0,w5],[2,3,4,6,8,9,12,13,14,17,20,23,29,37,90,99,122,183,0]),([w27,w1,w32,w4,w2,w3,w0,w5],[2,3,7,8,14,17,30,31,34,36,89,94,99,134,0]),([w18,w1,w32,w4,w2,w3,w0,w5],[1,3,7,8,9,14,17,23,25,29,30,31,37,38,39,62,87,88,93,99,0]),([w62,w1,w4,w2,w3,w0,w15,w5],[2,3,4,5,6,9,17,19,25,34,37,87,88,94,99,100,115,191,201,0]),([w27,w1,w8,w4,w2,w3,w0,w5],[3,4,8,9,14,17,20,23,28,29,34,38,41,71,87,89,90,98,225,0]),([w18,w1,w8,w4,w2,w3,w0,w5],[1,3,5,9,14,17,23,25,29,34,38,87,88,90,93,98,99,100,0]),([w1,w39,w4,w2,w3,w0,w5],[2,3,7,8,9,10,14,17,19,20,23,25,37,39,90,93,94,99,122,134,253,254,0])]
noncomputable def stop_G8x35:=[([w28,w1,w4,w2,w3,w0,w15,w5],[3,5,6,19,31,34,41,94,99,115,188,0]),([w1,w4,w2,w23,w3,w0,w15,w5],[1,3,5,7,8,9,17,19,25,27,29,32,34,51,62,87,88,89,93,94,99,100,102,115,199,0]),([w91,w1,w4,w2,w3,w0,w15,w5],[1,3,4,6,9,14,20,22,25,28,29,32,33,34,38,40,61,89,99,100,115,0]),([w24,w1,w4,w2,w3,w0,w15,w5],[2,3,4,5,17,19,25,37,86,87,88,94,99,100,115,0]),([w10,w1,w47,w4,w2,w3,w0,w5],[2,3,4,5,8,14,20,23,30,32,37,86,87,94,99,185,196,0]),([w1,w152,w4,w2,w3,w0,w5],[2,3,4,6,8,9,14,17,20,24,25,28,32,37,85,90,93,95,99,100,115,131,279,0]),([w1,w71,w4,w2,w3,w0,w5],[2,3,6,17,19,25,32,33,34,81,89,90,94,98,99,0]),([w1,w4,w2,w3,w14,w0,w81,w5],[3,4,8,17,20,24,25,28,30,34,52,90,93,99,188,196,0]),([w1,w80,w4,w2,w3,w0,w5],[2,3,4,6,8,9,14,17,29,31,34,86,87,89,90,91,98,99,302,0]),([w1,w400,w4,w2,w3,w0,w5],[2,3,4,6,8,9,23,25,26,28,29,30,36,39,81,90,99,0])]
noncomputable def stop_G8x36:=[([w26,w1,w4,w2,w3,w15,w5],[3,4,6,8,14,17,25,31,32,34,37,38,40,62,63,88,90,100,115,161,166]),([w26,w1,w4,w2,w3,w0,w5,w61],[1,3,5,6,9,14,20,25,28,29,31,33,38,44,51,86,88,90,99,0]),([w29,w1,w4,w2,w23,w3,w0,w5],[1,3,5,7,8,9,14,25,29,32,34,36,63,86,89,93,99,199,217,0]),([w10,w1,w4,w2,w23,w3,w0,w5],[1,2,3,5,9,14,17,23,25,29,37,87,93,98,99,100,115,164,0]),([w28,w1,w4,w2,w0,w7,w5],[2,3,5,6,9,14,17,19,20,24,29,81,94,99,0]),([w1,w4,w2,w23,w0,w7,w5],[1,3,5,9,13,14,17,19,20,23,27,29,32,38,49,50,73,81,87,98,99,115,125,264,265,0]),([w28,w1,w4,w100,w2,w3,w0,w5],[3,4,6,19,25,31,34,41,61,71,90,99,115,188,0])]
noncomputable def stop_G8x37:=[([w1,w4,w2,w3,w0,w22,w15],[3,4,14,17,19,20,23,25,27,28,29,34,61,62,88,94,98,100,115,196,201,202,0]),([w28,w10,w1,w4,w2,w3,w0,w5],[1,3,4,5,8,14,23,25,29,31,32,38,40,71,86,87,88,99,100,229,0]),([w59,w10,w1,w4,w2,w3,w0,w5],[1,3,4,8,9,14,17,20,23,25,29,38,87,88,93,94,98,99,0])]
noncomputable def stop_G8x38:=[([w1,w4,w2,w3,w11,w0,w5,w61],[1,3,5,7,9,14,17,20,25,28,41,81,87,88,90,100,132,0]),([w1,w4,w2,w3,w11,w0,w5,w111],[1,2,3,5,6,9,14,19,25,29,30,33,34,37,52,87,88,90,100,0])]
noncomputable def stop_G8x39:=[([w1,w32,w4,w2,w3,w11,w0,w5],[3,5,7,8,9,17,23,28,29,30,31,33,37,81,85,86,87,88,90,93,99,100,111,0]),([w1,w8,w4,w2,w3,w11,w0,w5],[1,3,4,5,8,9,17,25,28,29,33,34,38,41,85,86,87,88,89,90,93,99,100,112]),([w85,w1,w32,w4,w2,w0,w5],[3,4,7,8,9,14,23,24,28,30,31,34,36,61,62,90,99,122,0]),([w1,w4,w2,w3,w164,w0,w5],[3,4,5,6,9,14,17,25,28,29,33,36,37,58,87,88,90,94,95,115,130,131,188,208,0])]
noncomputable def stop_G8x40:=[([w1,w4,w2,w3,w102,w0,w5],[1,2,3,5,6,7,8,14,19,23,27,28,29,32,48,88,94,99,100,122,134,0]),([w1,w4,w2,w3,w31,w0,w5],[2,3,4,6,8,14,17,18,23,25,27,28,29,37,81,88,90,95,99,122,134,183,0]),([w1,w8,w4,w2,w3,w35,w0,w5],[3,4,5,8,14,17,23,25,29,33,34,37,38,41,44,59,85,87,88,89,90,99,112,132,166,221,0]),([w1,w8,w4,w2,w3,w0,w90],[1,2,3,4,5,8,14,19,20,23,29,31,32,41,86,87,89,90,100,196,0]),([w1,w8,w4,w2,w12,w3,w0,w5],[1,3,4,5,8,9,13,17,19,23,25,28,29,33,34,38,41,86,87,89,90,98,99,100,0]),([w1,w8,w4,w2,w3,w14,w0,w5],[1,3,7,8,14,17,20,23,25,29,33,38,87,90,93,98,99,201,0]),([w1,w4,w2,w3,w290,w0,w5],[2,3,4,5,8,14,20,23,27,31,32,87,90,93,98,99,100,0])]
noncomputable def stop_G8x41:=[([w362,w1,w4,w2,w3,w0,w5],[3,4,5,8,14,20,23,24,28,29,31,32,36,37,79,81,99,100,196,0]),([w1,w4,w2,w3,w0,w9,w5],[2,3,4,8,9,17,20,23,25,27,52,81,87,90,93,94,96,99,100,268,271,272,0]),([w1,w4,w2,w3,w0,w9,w7],[2,3,4,6,9,13,14,20,23,25,29,31,36,88,89,94,96,98,271,272,0]),([w126,w1,w4,w2,w3,w0,w5],[2,3,4,5,9,20,31,32,41,61,86,87,94,98,99,100,144,196,0]),([w1,w4,w2,w3,w0,w485,w5],[2,3,4,6,8,9,14,17,25,29,34,36,37,87,89,90,94,100]),([w30,w1,w4,w3,w0,w5],[1,3,4,6,9,14,20,23,25,27,29,37,38,61,95,99,292,295,0]),([w236,w1,w4,w2,w3,w0,w5],[2,3,4,5,8,18,19,20,23,25,29,37,81,86,90,94,98,100,0])]
noncomputable def stop_G8x42:=[([w1,w4,w2,w3,w11,w14,w0,w5],[1,3,5,7,9,10,14,17,18,25,27,28,33,36,52,81,86,87,88,93,96,99,100,109,145,0]),([w29,w1,w4,w2,w3,w118,w0,w5],[2,3,4,6,8,14,23,25,27,31,32,34,36,63,81,89,99,100]),([w97,w1,w8,w4,w2,w3,w0,w5],[3,4,8,17,23,25,29,32,33,34,38,41,87,89,90,99,112,115,132,0]),([w1,w4,w2,w3,w0,w81,w5],[1,2,3,4,5,8,14,17,19,20,24,27,31,32,34,59,81,90,93,99,100,196,201,0])]
noncomputable def stop_G8x43:=[([w29,w1,w32,w4,w2,w3,w5],[3,5,7,8,20,25,28,31,32,34,41,62,63,78,90,99,100]),([w1,w4,w20,w3,w0,w5],[2,3,4,6,8,14,17,19,24,31,32,33,34,36,41,94,95,190,193,196,0]),([w10,w1,w8,w4,w2,w3,w0],[2,3,4,5,8,14,20,25,29,32,37,44,86,89,90,98,100,196,0]),([w28,w1,w4,w2,w3,w5,w111],[1,2,3,5,6,9,14,19,20,23,24,25,28,29,30,31,34,37,87,99])]
noncomputable def stop_G8x44:=[([w27,w1,w4,w2,w11,w0,w5],[1,3,5,9,17,18,19,20,28,29,33,34,36,37,38,81,86,87,88,89,90,99,121,129,0]),([w17,w18,w1,w4,w2,w3,w0,w5],[3,4,9,14,17,20,25,34,38,41,81,87,88,90,93,100,166,0]),([w1,w399,w4,w2,w3,w0,w5],[2,3,4,6,8,9,14,17,23,24,25,28,29,30,34,36,79,81,90,99,0]),([w1,w32,w4,w2,w3,w15,w5],[3,7,8,17,24,25,28,29,30,31,34,37,40,85,90,99,100,166,0]),([w1,w4,w2,w3,w0,w7,w5,w90],[1,3,5,14,17,20,25,27,31,32,38,39,59,81,86,87,89,90,94,99,229,0]),([w224,w1,w4,w2,w3,w0,w5],[1,2,3,4,5,14,17,19,25,27,28,41,81,87,88,94,98,99,100,0]),([w221,w1,w4,w2,w3,w0,w5],[2,3,6,9,14,17,18,27,31,33,34,81,89,90,91,95,99,0]),([w1,w133,w4,w2,w3,w0,w5],[2,3,7,8,14,17,19,20,25,29,33,87,89,90,94,98,99,132,289,0]),([w105,w1,w4,w2,w3,w0,w5],[2,3,4,6,8,9,14,17,24,25,27,29,37,81,89,90,91,93,99,210,293,294,0]),([w1,w185,w4,w2,w3,w0,w5],[2,3,7,8,9,17,29,30,31,33,34,41,87,90,94,98,99,299,0])]
noncomputable def stop_G8x45:=[([w1,w37,w4,w2,w11,w0,w5],[2,3,5,7,8,9,10,12,14,16,17,18,19,25,27,28,29,33,81,85,86,87,89,90,93,100,0]),([w17,w1,w4,w2,w11,w0,w5],[2,3,9,14,17,19,20,29,33,34,37,81,86,88,90,93,100,110,0]),([w1,w8,w2,w3,w11,w0,w5],[2,3,4,5,8,9,17,23,25,27,28,29,33,34,36,38,41,87,90,100,112,113,0]),([w140,w1,w4,w2,w3,w0,w5],[1,2,3,4,5,17,18,19,20,23,27,31,32,33,37,41,86,87,88,94,95,99,100,142,144,0]),([w218,w1,w4,w2,w3,w0,w5],[3,4,9,14,17,23,25,29,30,32,34,36,38,49,85,87,88,90,93,94,95,99,132,163,164]),([w1,w32,w4,w2,w31,w0,w5],[3,5,7,8,9,12,13,14,23,28,29,30,31,36,62,81,90,99,0]),([w36,w1,w4,w2,w3,w0,w15,w5],[3,4,5,17,19,24,25,29,31,34,36,62,81,88,115,137,196,198,0]),([w10,w1,w132,w4,w2,w3,w0,w5],[2,3,4,5,8,14,20,23,29,31,32,37,86,87,100,106,115,144,196,0]),([w342,w1,w4,w2,w3,w0,w5],[1,3,5,9,14,17,19,23,25,28,30,38,41,87,90,99,100]),([w28,w1,w4,w2,w3,w0,w7,w5],[1,2,3,4,5,6,14,23,44,81,86,88,99,115,0]),([w24,w1,w4,w2,w3,w0,w7,w5],[2,3,4,6,14,17,23,25,27,61,81,86,87,89,94,99,0]),([w21,w1,w4,w2,w3,w0,w7,w5],[2,3,4,6,17,23,25,27,61,81,87,89,94,99,271,0]),([w53,w4,w2,w3,w0,w5],[1,2,3,4,5,8,9,14,17,23,25,27,28,44,49,81,87,94,277,0]),([w1,w4,w155,w2,w3,w0,w5],[2,3,5,9,17,20,25,36,37,41,81,86,94,99,100,196,0]),([w1,w255,w4,w2,w3,w0,w5],[2,3,4,8,14,17,19,30,31,34,36,49,81,85,87,90,93,94,95,100,0]),([w1,w4,w94,w3,w0,w5],[1,2,3,4,5,8,9,14,17,20,23,25,27,28,44,81,87,94,95,278,0]),([w1,w4,w2,w3,w43,w5],[2,3,4,5,6,9,17,20,23,25,27,30,37,41,81,87,94,283,0]),([w52,w1,w4,w2,w3,w0,w5],[1,2,3,5,8,9,14,17,19,20,24,27,29,81,90,99,100,0]),([w218,w18,w1,w4,w2,w3,w0,w5],[3,8,17,20,22,23,25,29,34,38,87,93,100,166,273,0]),([w1,w4,w187,w2,w3,w0,w5],[1,2,3,5,19,22,23,24,31,39,41,86,87,94,99,100,196,0]),([w140,w18,w1,w4,w2,w3,w0,w5],[2,3,8,17,22,23,25,32,33,37,87,90,93,273,0]),([w1,w397,w4,w2,w3,w0,w5],[2,3,4,6,9,14,17,23,24,25,39,49,87,89,90,94,99]),([w339,w1,w4,w2,w3,w0,w5],[1,2,3,4,5,6,9,14,17,19,25,27,29,31,87,90,94,98,99,100]),([w1,w4,w2,w41,w0,w5],[1,2,3,5,9,13,14,17,20,27,31,65,87,98,99,303,0])]
noncomputable def stop_G8x46:=[([w26,w1,w4,w2,w3,w11,w0,w5],[2,3,5,9,17,18,24,28,29,31,33,36,85,86,88,90,93,99,100,0]),([w73,w1,w4,w2,w3,w11,w0,w5],[2,3,5,6,9,17,25,28,29,33,86,87,88,89,90,99,100,112,0]),([w74,w1,w4,w2,w3,w11,w0,w5],[1,3,5,9,10,17,18,20,24,28,29,33,36,38,43,81,86,88,90,99,100,139,0]),([w26,w1,w32,w2,w3,w0,w5],[2,3,6,7,8,9,14,23,24,27,32,36,62,63,78,94,99]),([w26,w1,w4,w2,w446,w3,w0,w5],[3,4,5,17,23,28,31,34,63,86,88,90,94,115,131,188]),([w26,w1,w8,w2,w3,w0,w5],[3,4,8,9,17,23,24,27,28,29,31,37,38,44,68,85,89,90,93,98,99,185,191,213,214,0]),([w26,w1,w4,w2,w12,w3,w0,w5],[3,4,5,6,19,31,34,41,88,94,99,188,0]),([w26,w1,w4,w2,w3,w14,w0,w5],[3,4,17,20,24,25,37,88,93,94,99,115,161,188,0])]
noncomputable def stop_D8:=(BN (BN (BN (BN (BN (BL stop_G8x0) (BN (BL stop_G8x1) (BL stop_G8x2))) (BN (BN (BL stop_G8x3) (BL stop_G8x4)) (BL stop_G8x5))) (BN (BN (BN (BL stop_G8x6) (BL stop_G8x7)) (BN (BL stop_G8x8) (BL stop_G8x9))) (BN (BN (BL stop_G8x10) (BL stop_G8x11)) (BL stop_G8x12)))) (BN (BN (BN (BN (BL stop_G8x13) (BL stop_G8x14)) (BN (BL stop_G8x15) (BL stop_G8x16))) (BN (BL stop_G8x17) (BL stop_G8x18))) (BN (BN (BL stop_G8x19) (BL stop_G8x20)) (BN (BN (BL stop_G8x21) (BL stop_G8x22)) (BL stop_G8x23))))) (BN (BN (BN (BN (BL stop_G8x24) (BN (BL stop_G8x25) (BL stop_G8x26))) (BN (BN (BL stop_G8x27) (BL stop_G8x28)) (BN (BL stop_G8x29) (BL stop_G8x30)))) (BN (BN (BL stop_G8x31) (BL stop_G8x32)) (BN (BL stop_G8x33) (BN (BL stop_G8x34) (BL stop_G8x35))))) (BN (BN (BN (BL stop_G8x36) (BL stop_G8x37)) (BN (BL stop_G8x38) (BN (BL stop_G8x39) (BL stop_G8x40)))) (BN (BN (BN (BL stop_G8x41) (BL stop_G8x42)) (BL stop_G8x43)) (BN (BN (BL stop_G8x44) (BL stop_G8x45)) (BL stop_G8x46))))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x15 : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x16 : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x17 : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x18 : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x19 : K true stop_T stop_t 7 stop_D7 stop_G8x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x20 : K true stop_T stop_t 7 stop_D7 stop_G8x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x21 : K true stop_T stop_t 7 stop_D7 stop_G8x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x22 : K true stop_T stop_t 7 stop_D7 stop_G8x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x23 : K true stop_T stop_t 7 stop_D7 stop_G8x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x24 : K true stop_T stop_t 7 stop_D7 stop_G8x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x25 : K true stop_T stop_t 7 stop_D7 stop_G8x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x26 : K true stop_T stop_t 7 stop_D7 stop_G8x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x27 : K true stop_T stop_t 7 stop_D7 stop_G8x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x28 : K true stop_T stop_t 7 stop_D7 stop_G8x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x29 : K true stop_T stop_t 7 stop_D7 stop_G8x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x30 : K true stop_T stop_t 7 stop_D7 stop_G8x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x31 : K true stop_T stop_t 7 stop_D7 stop_G8x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x32 : K true stop_T stop_t 7 stop_D7 stop_G8x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x33 : K true stop_T stop_t 7 stop_D7 stop_G8x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x34 : K true stop_T stop_t 7 stop_D7 stop_G8x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x35 : K true stop_T stop_t 7 stop_D7 stop_G8x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x36 : K true stop_T stop_t 7 stop_D7 stop_G8x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x37 : K true stop_T stop_t 7 stop_D7 stop_G8x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x38 : K true stop_T stop_t 7 stop_D7 stop_G8x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x39 : K true stop_T stop_t 7 stop_D7 stop_G8x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x40 : K true stop_T stop_t 7 stop_D7 stop_G8x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x41 : K true stop_T stop_t 7 stop_D7 stop_G8x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x42 : K true stop_T stop_t 7 stop_D7 stop_G8x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x43 : K true stop_T stop_t 7 stop_D7 stop_G8x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x44 : K true stop_T stop_t 7 stop_D7 stop_G8x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x45 : K true stop_T stop_t 7 stop_D7 stop_G8x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x46 : K true stop_T stop_t 7 stop_D7 stop_G8x46 = true := by decide +kernel
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LN (LL stop_B stop_W stop_I7 stop_C8x1) (LL stop_B stop_W stop_I7 stop_C8x2))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x3) (LL stop_B stop_W stop_I7 stop_C8x4)) (LL stop_B stop_W stop_I7 stop_C8x5))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x6) (LL stop_B stop_W stop_I7 stop_C8x7)) (LN (LL stop_B stop_W stop_I7 stop_C8x8) (LL stop_B stop_W stop_I7 stop_C8x9))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x10) (LL stop_B stop_W stop_I7 stop_C8x11)) (LL stop_B stop_W stop_I7 stop_C8x12)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x13) (LL stop_B stop_W stop_I7 stop_C8x14)) (LN (LL stop_B stop_W stop_I7 stop_C8x15) (LL stop_B stop_W stop_I7 stop_C8x16))) (LN (LL stop_B stop_W stop_I7 stop_C8x17) (LL stop_B stop_W stop_I7 stop_C8x18))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x19) (LL stop_B stop_W stop_I7 stop_C8x20)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x21) (LL stop_B stop_W stop_I7 stop_C8x22)) (LL stop_B stop_W stop_I7 stop_C8x23))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x24) (LN (LL stop_B stop_W stop_I7 stop_C8x25) (LL stop_B stop_W stop_I7 stop_C8x26))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x27) (LL stop_B stop_W stop_I7 stop_C8x28)) (LN (LL stop_B stop_W stop_I7 stop_C8x29) (LL stop_B stop_W stop_I7 stop_C8x30)))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x31) (LL stop_B stop_W stop_I7 stop_C8x32)) (LN (LL stop_B stop_W stop_I7 stop_C8x33) (LN (LL stop_B stop_W stop_I7 stop_C8x34) (LL stop_B stop_W stop_I7 stop_C8x35))))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x36) (LL stop_B stop_W stop_I7 stop_C8x37)) (LN (LL stop_B stop_W stop_I7 stop_C8x38) (LN (LL stop_B stop_W stop_I7 stop_C8x39) (LL stop_B stop_W stop_I7 stop_C8x40)))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x41) (LL stop_B stop_W stop_I7 stop_C8x42)) (LL stop_B stop_W stop_I7 stop_C8x43)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x44) (LL stop_B stop_W stop_I7 stop_C8x45)) (LL stop_B stop_W stop_I7 stop_C8x46))))))
noncomputable def stop_G9x0:=[([w1,w4,w2,w3,w0,w15,w5],[2,3,4,6,14,17,19,24,25,27,29,33,34,61,62,79,81,91,92,94,98,100,102,181,193,0]),([w1,w4,w2,w3,w0,w5,w90],[1,2,3,4,5,8,14,17,19,20,24,29,31,32,36,59,81,87,98,99,100,224,234,0]),([w28,w1,w4,w2,w3,w0,w5],[1,3,4,5,8,9,14,17,19,23,24,25,29,31,36,38,71,81,98,99,130,250,251,280,0]),([w1,w4,w2,w23,w3,w0,w5],[1,2,3,4,5,8,9,14,17,19,23,25,27,29,32,37,51,78,79,81,98,282,286,0]),([w91,w1,w4,w2,w3,w0,w5],[2,3,4,5,8,9,14,17,20,22,23,25,27,28,29,32,33,81,98,99,0]),([w24,w1,w4,w2,w3,w0,w5],[1,2,3,4,5,8,9,14,17,20,23,26,27,29,34,37,81,87,98,99,233,291,300,0]),([w59,w1,w4,w2,w3,w0,w5],[2,3,4,9,17,23,25,26,27,28,32,36,38,40,41,61,81,94,98,99,291,297,304,0])]
noncomputable def stop_G9x1:=[([w29,w1,w4,w2,w3,w0,w5],[2,3,4,5,8,14,16,17,20,23,25,29,34,36,63,81,91,92,98,99,180,196,216,0]),([w10,w1,w4,w2,w3,w0,w5],[2,3,4,5,8,14,16,17,20,23,25,31,32,37,45,81,98,196,220,224,236,0]),([w1,w4,w2,w3,w0,w7,w5],[2,3,4,6,13,14,17,20,23,25,29,31,36,61,81,94,98,121,125,250,251,252,0])]
noncomputable def stop_G9x2:=[([w1,w4,w2,w3,w11,w0,w5],[1,3,4,5,8,9,10,14,17,18,27,28,29,31,33,34,36,38,81,82,98,100,108,109,0]),([w26,w1,w4,w2,w3,w0,w5],[2,3,4,6,9,14,17,24,27,29,31,37,49,61,63,81,90,91,94,98,161,180,181,206,0]),([w73,w1,w4,w2,w3,w0,w5],[2,3,4,6,9,14,20,25,27,28,29,44,45,61,81,87,90,98,99,219,235,0]),([w1,w4,w2,w12,w3,w0,w5],[1,2,3,5,7,8,9,13,17,18,19,20,23,25,27,28,34,37,41,81,98,99,249,250,0]),([w1,w4,w2,w3,w14,w0,w5],[1,2,3,5,7,8,14,16,17,18,20,23,25,27,28,29,52,79,81,98,99,230,291,292,297,0])]
noncomputable def stop_G9x3:=[([w1,w32,w4,w2,w3,w0,w5],[1,2,3,5,7,8,9,14,17,20,23,24,28,31,32,36,37,62,81,90,92,98,99,180,181,182,0]),([w1,w8,w4,w2,w3,w0,w5],[2,3,4,9,14,17,20,23,25,28,29,33,34,38,41,44,59,61,81,90,98,113,219,220,224,0]),([w1,w4,w2,w3,w0,w5,w61],[1,2,3,5,6,7,8,14,20,23,25,27,28,33,44,51,81,98,99,286,288,0]),([w1,w4,w2,w3,w0,w5,w111],[2,3,4,5,6,8,9,14,20,23,27,29,30,34,37,41,52,81,87,94,98,99,297,298,0])]
noncomputable def stop_G9x4:=[([w1,w37,w4,w2,w3,w0,w5],[1,2,3,4,5,6,7,8,9,10,14,17,19,20,23,24,25,29,78,79,80,81,82,83,87,90,98,0]),([w17,w1,w4,w2,w3,w0,w5],[2,3,4,6,8,14,17,19,20,25,27,29,32,34,43,55,81,82,90,98,108,110,147,0]),([w44,w1,w4,w2,w3,w0,w5],[1,3,4,5,8,9,17,18,19,23,24,31,33,38,41,55,61,81,87,98,100,109,176,0]),([w27,w1,w4,w2,w3,w0,w5],[1,3,4,5,8,9,14,17,20,23,28,34,36,37,38,44,49,71,78,81,87,94,98,252,278,0]),([w18,w1,w4,w2,w3,w0,w5],[1,2,3,4,5,8,9,14,17,19,22,23,24,25,27,37,44,81,87,98,286,290,0])]
noncomputable def stop_D9:=(BN (BN (BL stop_G9x0) (BL stop_G9x1)) (BN (BN (BL stop_G9x2) (BL stop_G9x3)) (BL stop_G9x4)))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x2 : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x3 : K true stop_T stop_t 8 stop_D8 stop_G9x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x4 : K true stop_T stop_t 8 stop_D8 stop_G9x4 = true := by decide +kernel
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LL stop_B stop_W stop_I8 stop_C9x1)) (LN (LN (LL stop_B stop_W stop_I8 stop_C9x2) (LL stop_B stop_W stop_I8 stop_C9x3)) (LL stop_B stop_W stop_I8 stop_C9x4)))
noncomputable def stop_G10x0:=[([w1,w4,w2,w3,w0,w5],[1,2,3,4,5,6,9,14,17,19,20,23,24,25,28,29,36,37,61,78,79,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
set_option maxHeartbeats 0 in theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := by decide +kernel
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (14762180001023328383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 272314156448910745474009088267879645311
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨8, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨8, by omega⟩ ⟨24, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨24, by omega⟩ ⟨56, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨8, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨24, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨56, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [11, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 12]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_128496__k13

theorem PEqualNP.Outside.V_meta_128496__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14762180001023328383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14762180001023328383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128496__k13.Main.upper, PEqualNP.Outside.V_meta_128496__k13.LB.lower⟩
