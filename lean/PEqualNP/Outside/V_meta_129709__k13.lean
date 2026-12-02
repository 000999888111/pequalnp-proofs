import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129709__k13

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
def w0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w1:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w2:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w3:=0xcccccccccccccccccccccccccccccccc
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xcccc0000cccc0000cccc0000cccc0000
def w7:=0x55005500550055005500550055005500
def w8:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w9:=0xffffccccffffccccffffccccffffcccc
def w10:=0xf000f000f000f000f000f000f000f00
def w11:=0xcccc0000cccc0000cccc0000cccc
def w12:=0xf0f00000f0f00000f0f00000f0f00000
def w13:=0xf000f000f000f000f000f000f000f000
def w14:=0x33330000333300003333000033330000
def w15:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w16:=0xf000f000f000f000f000f000f000f0
def w17:=0xff000000ff000000ff000000ff0000
def w18:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w19:=0xf0f00000f0f00000f0f00000f0f0
def w20:=0xff000000ff000000ff000000ff000000
def w21:=0xffffff00ffffff00ffffff00ffffff00
def w22:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w23:=0xf0f0f0f000000000f0f0f0f0
def w24:=0xcccccc00cccccc00cccccc00cccccc
def w25:=0xf0f00000f0f00000f0f00000f0f0000
def w26:=0xff00ff0000000000ff00ff00
def w27:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w28:=0xcccccccc00000000cccccccc
def w29:=0xffff000000000000ffff0000
def w30:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w31:=0xfff00000fff00000fff00000fff0000
def w32:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w33:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w34:=0xff000000ff000000ff000000ff00
def w35:=0xc000c000c000c000c000c000c000c0
def w36:=0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w37:=0x33ff000033ff000033ff000033ff0000
def w38:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w39:=0xf030f030f030f030f030f030f030f030
def w40:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w41:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w42:=0xcccccc00cccccc00cccccc00cccccc00
def w43:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w44:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w45:=0xc0c0ccccc0c0ccccc0c0ccccc0c0cccc
def w46:=0xf3f30000f3f30000f3f30000f3f30000
def w47:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w48:=0xff330000ff330000ff330000ff330000
def w49:=0xcc000000cc000000cc000000cc0000
def w50:=0xf0000000f0000000f0000000f00000
def w51:=0x50505050505050505050505050505050
def w52:=0x88888888888888888888888888888888
def w53:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w54:=0xffff5500ffff5500ffff5500ffff5500
def w55:=0xffffffff0c0c0c0cffffffff0c0c0c0c
def w56:=0xffffffff0f0f0000ffffffff0f0f0000
def w57:=0x3f3f00003f3f00003f3f00003f3f0000
def w58:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w59:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w60:=0x3333cccc3333cccc3333cccc3333cccc
def w61:=0x55555500555555005555550055555500
def w62:=0xc0c00000c0c00000c0c00000c0c00000
def w63:=0xffccffccffccffccffccffccffccffcc
def w64:=0xfffff000fffff000fffff000fffff000
def w65:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w66:=0xffffffffccccccccffffffffcccccccc
def w67:=0xffffffffffff0000ffffffffffff0000
def w68:=0xf000f00000000000f000f00
def w69:=0xf000f00000000000f000f000
def w70:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w71:=0xccc00000ccc00000ccc00000ccc0000
def w72:=0x30303030303030303030303030303030
def w73:=0x3030f0f03030f0f03030f0f03030f0f0
def w74:=0x33003300330033003300330033003300
def w75:=0xf0f0f0f000f000f0f0f0f0f000f000f0
def w76:=0xf0f0f0f0fff0fff0f0f0f0f0fff0fff0
def w77:=0xff003300ff003300ff003300ff003300
def w78:=0xff00ff000f000f00ff00ff000f000f00
def w79:=0xff00ff00f000f000ff00ff00f000f000
def w80:=0xffff00f0ffff00f0ffff00f0ffff00f0
def w81:=0xffffffff0f000f00ffffffff0f000f00
def w82:=0xfffffffff000f000fffffffff000f000
def w83:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w84:=0x30f030f030f030f030f030f030f030f0
def w85:=0x33333300333333003333330033333300
def w86:=0x44444444444444444444444444444444
def w87:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w88:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w89:=0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa
def w90:=0xc000ccccc000ccccc000ccccc000cccc
def w91:=0xcc000000cc000000cc000000cc000000
def w92:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w93:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w94:=0xcccc4400cccc4400cccc4400cccc4400
def w95:=0xf000fcccf000fcccf000fcccf000fccc
def w96:=0xf0f03030f0f03030f0f03030f0f03030
def w97:=0xf0f05000f0f05000f0f05000f0f05000
def w98:=0xf3330000f3330000f3330000f3330000
def w99:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w100:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w101:=0xffff00ccffff00ccffff00ccffff00cc
def w102:=0xffffffff0c0c0000ffffffff0c0c0000
def w103:=0xcccc000000000000cccc0000
def w104:=0xfff00000fff00000fff00000fff0
def w105:=0x22222222222222222222222222222222
def w106:=0x55505550555055505550555055505550
def w107:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w108:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w109:=0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w110:=0xf333f000f333f000f333f000f333f000
def w111:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w112:=0xff00ffccff00ffccff00ffccff00ffcc
def w113:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w114:=0xffccff00ffccff00ffccff00ffccff00
def w115:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w116:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w117:=0xc0c00000c0c00000c0c00000c0c0
def w118:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w119:=0xc0c0c000c0c0c000c0c0c000c0c0c0
def w120:=0xc0c00000c0c00000c0c00000c0c0000
def w121:=0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0
def w122:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc
def w123:=0x33303330333033303330333033303330
def w124:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w125:=0x3f3fcccc3f3fcccc3f3fcccc3f3fcccc
def w126:=0x54545454545454545454545454545454
def w127:=0xaaff0000aaff0000aaff0000aaff0000
def w128:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w129:=0xf0303030f0303030f0303030f0303030
def w130:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w131:=0xf3f3ccccf3f3ccccf3f3ccccf3f3cccc
def w132:=0xff000f00ff000f00ff000f00ff000f00
def w133:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w134:=0xffffffffc0c0c0c0ffffffffc0c0c0c0
def w135:=0xffffffffcc00cc00ffffffffcc00cc00
def w136:=0xfffffffff0f00000fffffffff0f00000
def w137:=0xffffffffff000000ffffffffff000000
def w138:=0xcc000000cc000000cc000000cc
def w139:=0xf0000000f0000000f0000000f0
def w140:=0xfafa0000fafa0000fafa0000fafa
def w141:=0xffaa0000ffaa0000ffaa0000ffaa
def w142:=0xee00ee00ee00ee00ee00ee00ee00ee
def w143:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w144:=0xccccccc0ccccccc0ccccccc0ccccccc
def w145:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w146:=0xf000f00cf000f000f000f00cf000f00
def w147:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w148:=0xf0f05000f0f05000f0f05000f0f0500
def w149:=0xfcf00000fcf00000fcf00000fcf0000
def w150:=0x30f0f0f030f0f0f030f0f0f030f0f0f0
def w151:=0x33331100333311003333110033331100
def w152:=0x33f3000033f3000033f3000033f30000
def w153:=0x33ffcccc33ffcccc33ffcccc33ffcccc
def w154:=0x3fff00003fff00003fff00003fff0000
def w155:=0x4c0c4c0c4c0c4c0c4c0c4c0c4c0c4c0c
def w156:=0x55005544550055445500554455005544
def w157:=0x55005550550055505500555055005550
def w158:=0x55445544554455445544554455445544
def w159:=0x55550000555500005555000055550000
def w160:=0x5f5f00005f5f00005f5f00005f5f0000
def w161:=0x70307030703070307030703070307030
def w162:=0x77770000777700007777000077770000
def w163:=0x80c080c080c080c080c080c080c080c0
def w164:=0x8888cccc8888cccc8888cccc8888cccc
def w165:=0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
def w166:=0xaa2a2a2aaa2a2a2aaa2a2a2aaa2a2a2a
def w167:=0xaaaafffaaaaafffaaaaafffaaaaafffa
def w168:=0xaaeeaaaaaaeeaaaaaaeeaaaaaaeeaaaa
def w169:=0xaafaaaaaaafaaaaaaafaaaaaaafaaaaa
def w170:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w171:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w172:=0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
def w173:=0xcc00cccccc00cccccc00cccccc00cccc
def w174:=0xcc00fcf0cc00fcf0cc00fcf0cc00fcf0
def w175:=0xcc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0c
def w176:=0xcccc00cccccc00cccccc00cccccc00cc
def w177:=0xcccccc0ccccccc0ccccccc0ccccccc0c
def w178:=0xcccccccc0000cccccccccccc0000cccc
def w179:=0xcccccccc0ccc0ccccccccccc0ccc0ccc
def w180:=0xcccccccccccc0000cccccccccccc0000
def w181:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w182:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w183:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w184:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w185:=0xf0f000f0f0f000f0f0f000f0f0f000f0
def w186:=0xf0f0f030f0f0f030f0f0f030f0f0f030
def w187:=0xf0f0f0f00000f0f0f0f0f0f00000f0f0
def w188:=0xf0f0f0f030303030f0f0f0f030303030
def w189:=0xf0f0f0f03030f0f0f0f0f0f03030f0f0
def w190:=0xf0f0f0f0fcfcf0f0f0f0f0f0fcfcf0f0
def w191:=0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w192:=0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0
def w193:=0xf0f0ffff00000000f0f0ffff00000000
def w194:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w195:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w196:=0xf3f3f3f300000000f3f3f3f300000000
def w197:=0xfafafafafafafafafafafafafafafafa
def w198:=0xfcccf000fcccf000fcccf000fcccf000
def w199:=0xfcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0
def w200:=0xff0cffccff0cffccff0cffccff0cffcc
def w201:=0xff30fff0ff30fff0ff30fff0ff30fff0
def w202:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w203:=0xffff00000fff0000ffff00000fff0000
def w204:=0xffff000033330000ffff000033330000
def w205:=0xffff0000cccc0000ffff0000cccc0000
def w206:=0xffff0c0cffff0c0cffff0c0cffff0c0c
def w207:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w208:=0xffffffff0000ccccffffffff0000cccc
def w209:=0xffffffff33330000ffffffff33330000
def w210:=0xffffffffc0c00000ffffffffc0c00000
def w211:=0xffffffffcc000000ffffffffcc000000
def w212:=0xc0c0c0c000000000c0c0c0c
def w213:=0xf0f0000000000000f0f0000
def w214:=0xc0c0c0c000000000c0c0c0c0
def w215:=0xcc00cc0000000000cc00cc00
def w216:=0xf0f0000000000000f0f00000
def w217:=0xf0f0fff000000000f0f0fff0
def w218:=0xf3f0f3f000000000f3f0f3f0
def w219:=0xfcfcfcfc00000000fcfcfcfc
def w220:=0xff00000000000000ff000000
def w221:=0xffffcccc00000000ffffcccc
def w222:=0xfffff0f000000000fffff0f0
def w223:=0x88cc000088cc000088cc000088cc
def w224:=0xa0f00000a0f00000a0f00000a0f0
def w225:=0xcccc0c0ccccc0000cccc0c0ccccc
def w226:=0xccccc0c0cccc0000ccccc0c0cccc
def w227:=0xcccccc00cccc0000cccccc00cccc
def w228:=0xccccf000fccc0000ccccf000fccc
def w229:=0xfaaa0000faaa0000faaa0000faaa
def w230:=0xfcfc0000fcfc0000fcfc0000fcfc
def w231:=0xffcc0000ffcc0000ffcc0000ffcc
def w232:=0xa000a000a000a000a000a000a000a
def w233:=0xc000c000c000c000c000c000c000c
def w234:=0x44cccc0044cccc0044cccc0044cccc
def w235:=0x50f0f00050f0f00050f0f00050f0f0
def w236:=0x5f0000005f0000005f0000005f0000
def w237:=0x770000007700000077000000770000
def w238:=0x880088008800880088008800880088
def w239:=0xc0000000c0000000c0000000c00000
def w240:=0xc0cccc00c0cccc00c0cccc00c0cccc
def w241:=0xc0f0f000c0f0f000c0f0f000c0f0f0
def w242:=0xcc00cc00cccccc00cc00cc00cccccc
def w243:=0xcc00cc0ccc0ccc00cc00cc0ccc0ccc
def w244:=0xcc00cccccc00cc00cc00cccccc00cc
def w245:=0xcc0ccc00cc0ccc00cc0ccc00cc0ccc
def w246:=0xccf0fc00ccf0fc00ccf0fc00ccf0fc
def w247:=0xee00fe00ee00fe00ee00fe00ee00fe
def w248:=0xf0ccfc00f0ccfc00f0ccfc00f0ccfc
def w249:=0xfe00fe00fe00fe00fe00fe00fe00fe
def w250:=0xff00000fff000000ff00000fff0000
def w251:=0xff000033ff000000ff000033ff0000
def w252:=0xff0000ccff000000ff0000ccff0000
def w253:=0xff00cc0fff0ccc00ff00cc0fff0ccc
def w254:=0xffffff00cccccc00ffffff00cccccc
def w255:=0x3ff000003ff000003ff000003ff0000
def w256:=0x8080808080808080808080808080808
def w257:=0xc000c000c000c000c000c000c000c00
def w258:=0xc000f000c000f000c000f000c000f00
def w259:=0xc00cccc0c00cccc0c00cccc0c00cccc
def w260:=0xc0c0c0c0c0ccccc0c0c0c0c0c0ccccc
def w261:=0xc0c0c0ccccc0c0c0c0c0c0ccccc0c0c
def w262:=0xc0cc0c00c0cc0c00c0cc0c00c0cc0c0
def w263:=0xc0cfcfc0c0cfcfc0c0cfcfc0c0cfcfc
def w264:=0xc4c0c4c0c4c0c4c0c4c0c4c0c4c0c4c
def w265:=0xccc00cc0ccc00cc0ccc00cc0ccc00cc
def w266:=0xcff00000cff00000cff00000cff0000
def w267:=0xe0e0f0e0e0e0f0e0e0e0f0e0e0e0f0e
def w268:=0xeee0eee0eee0eee0eee0eee0eee0eee
def w269:=0xf0000000f0000000f0000000f000000
def w270:=0xf0003000f0003000f0003000f000300
def w271:=0xf000f00cf00cf000f000f00cf00cf00
def w272:=0xf000f00ff000f000f000f00ff000f00
def w273:=0xf00ff000f00ff000f00ff000f00ff00
def w274:=0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e
def w275:=0xf0f00003f3f00000f0f00003f3f0000
def w276:=0xf0f0000cfcf00000f0f0000cfcf0000
def w277:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w278:=0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
def w279:=0xf0f0f0f0f0f00000f0f0f0f0f0f0000
def w280:=0xf5f00000f5f00000f5f00000f5f0000
def w281:=0xfcccfcc0fcccfcc0fcccfcc0fcccfcc
def w282:=0x30703070307030703070307030703070
def w283:=0x32323232323232323232323232323232
def w284:=0x3300ff003300ff003300ff003300ff00
def w285:=0x333300003f3f0000333300003f3f0000
def w286:=0x33330000f333f00033330000f333f000
def w287:=0x33330000f3f3000033330000f3f30000
def w288:=0x33330000ff33000033330000ff330000
def w289:=0x33770000337700003377000033770000
def w290:=0x33ff33ff33ff000033ff33ff33ff0000
def w291:=0x3c3c00003c3c00003c3c00003c3c0000
def w292:=0x3f003f003f003f003f003f003f003f00
def w293:=0x3f3300003f3300003f3300003f330000
def w294:=0x3f3f30303f3f30303f3f30303f3f3030
def w295:=0x3fff0f003fff0f003fff0f003fff0f00
def w296:=0x4400cccc4400cccc4400cccc4400cccc
def w297:=0x44440000444400004444000044440000
def w298:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w299:=0x4c4c0c0c4c4c0c0c4c4c0c0c4c4c0c0c
def w300:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w301:=0x5000f0f05000f0f05000f0f05000f0f0
def w302:=0x50500000505000005050000050500000
def w303:=0x50f050f050f050f050f050f050f050f0
def w304:=0x54445444544454445444544454445444
def w305:=0x5500d5c05500d5c05500d5c05500d5c0
def w306:=0x5500ddcc5500ddcc5500ddcc5500ddcc
def w307:=0x5500f5f05500f5f05500f5f05500f5f0
def w308:=0x55545554555455545554555455545554
def w309:=0x55ff000055ff000055ff000055ff0000
def w310:=0x70703030707030307070303070703030
def w311:=0x70707070707070707070707070707070
def w312:=0x8080c0c08080c0c08080c0c08080c0c0
def w313:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w314:=0xa8fca8fca8fca8fca8fca8fca8fca8fc
def w315:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w316:=0xaa0aaaaaaa0aaaaaaa0aaaaaaa0aaaaa
def w317:=0xaa22aaaaaa22aaaaaa22aaaaaa22aaaa
def w318:=0xaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa2a
def w319:=0xaaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa2
def w320:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w321:=0xaaaa000aaaaa000aaaaa000aaaaa000a
def w322:=0xaaaafefeaaaafefeaaaafefeaaaafefe
def w323:=0xaaaaffeeaaaaffeeaaaaffeeaaaaffee
def w324:=0xaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaea
def w325:=0xaafeaafeaafeaafeaafeaafeaafeaafe
def w326:=0xaf8caf8caf8caf8caf8caf8caf8caf8c
def w327:=0xafaeafaeafaeafaeafaeafaeafaeafae
def w328:=0xc000c000c000c000c000c000c000c000
def w329:=0xc000f0f0c000f0f0c000f0f0c000f0f0
def w330:=0xc080c080c080c080c080c080c080c080
def w331:=0xc0c00c0cc0c00c0cc0c00c0cc0c00c0c
def w332:=0xc0c0ccc0c0c0ccc0c0c0ccc0c0c0ccc0
def w333:=0xc0c0ffc0c0c0ffc0c0c0ffc0c0c0ffc0
def w334:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w335:=0xc0ccccccc0ccccccc0ccccccc0cccccc
def w336:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w337:=0xc3c30000c3c30000c3c30000c3c30000
def w338:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w339:=0xcc0c0000cc0c0000cc0c0000cc0c0000
def w340:=0xcc0ccccccc0ccccccc0ccccccc0ccccc
def w341:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w342:=0xcc880000cc880000cc880000cc880000
def w343:=0xccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0
def w344:=0xccc0cc00ccc0cc00ccc0cc00ccc0cc00
def w345:=0xccc0f0f0ccc0f0f0ccc0f0f0ccc0f0f0
def w346:=0xccc4ccc4ccc4ccc4ccc4ccc4ccc4ccc4
def w347:=0xcccc4c0ccccc4c0ccccc4c0ccccc4c0c
def w348:=0xccccc000ccccc000ccccc000ccccc000
def w349:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w350:=0xcccccccc00cc00cccccccccc00cc00cc
def w351:=0xcccccccc00cccccccccccccc00cccccc
def w352:=0xcccccccc0c0c0c0ccccccccc0c0c0c0c
def w353:=0xcccccccc0c0ccccccccccccc0c0ccccc
def w354:=0xccccccccc0c0c0c0ccccccccc0c0c0c0
def w355:=0xccccccccc0c0ccccccccccccc0c0cccc
def w356:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w357:=0xccccffccccccffccccccffccccccffcc
def w358:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w359:=0xccff0000ccff0000ccff0000ccff0000
def w360:=0xcf000f00cf000f00cf000f00cf000f00
def w361:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w362:=0xcfcf0000cfcf0000cfcf0000cfcf0000
def w363:=0xcfffcccccfffcccccfffcccccfffcccc
def w364:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w365:=0xddcc5500ddcc5500ddcc5500ddcc5500
def w366:=0xddccddccddccddccddccddccddccddcc
def w367:=0xeeeefefeeeeefefeeeeefefeeeeefefe
def w368:=0xeeeeffeeeeeeffeeeeeeffeeeeeeffee
def w369:=0xf0000000f0000000f0000000f0000000
def w370:=0xf000ccccf000ccccf000ccccf000cccc
def w371:=0xf000ff00f000ff00f000ff00f000ff00
def w372:=0xf0300000f0300000f0300000f0300000
def w373:=0xf030f0f0f030f0f0f030f0f0f030f0f0
def w374:=0xf0a00000f0a00000f0a00000f0a00000
def w375:=0xf0c0f000f0c0f000f0c0f000f0c0f000
def w376:=0xf0f07030f0f07030f0f07030f0f07030
def w377:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w378:=0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
def w379:=0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w380:=0xf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfc
def w381:=0xf0f0f0f0fffff0f0f0f0f0f0fffff0f0
def w382:=0xf0f0ffffc0c0ccccf0f0ffffc0c0cccc
def w383:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w384:=0xf0fcccccf0fcccccf0fcccccf0fccccc
def w385:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w386:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w387:=0xf300f300f300f300f300f300f300f300
def w388:=0xf333c000f333c000f333c000f333c000
def w389:=0xf3f00000f3f00000f3f00000f3f00000
def w390:=0xf3f03300f3f03300f3f03300f3f03300
def w391:=0xf3f3f3f3f3f30000f3f3f3f3f3f30000
def w392:=0xf3ff0000f3ff0000f3ff0000f3ff0000
def w393:=0xf3ffc0c0f3ffc0c0f3ffc0c0f3ffc0c0
def w394:=0xf5f05500f5f05500f5f05500f5f05500
def w395:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w396:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w397:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w398:=0xfccc0000fccc0000fccc0000fccc0000
def w399:=0xfcf00000fcf00000fcf00000fcf00000
def w400:=0xfcf03030fcf03030fcf03030fcf03030
def w401:=0xfcf0cc00fcf0cc00fcf0cc00fcf0cc00
def w402:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w403:=0xfcfc00fcfcfc00fcfcfc00fcfcfc00fc
def w404:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w405:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w406:=0xfefefefefefefefefefefefefefefefe
def w407:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w408:=0xff00f000ff00f000ff00f000ff00f000
def w409:=0xff00ff000000ff00ff00ff000000ff00
def w410:=0xff00ff0033003300ff00ff0033003300
def w411:=0xff00ff00cc00cc00ff00ff00cc00cc00
def w412:=0xff00ff00ff000000ff00ff00ff000000
def w413:=0xff00ffc0ff00ffc0ff00ffc0ff00ffc0
def w414:=0xff00ffccf000fcccff00ffccf000fccc
def w415:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w416:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w417:=0xff303030ff303030ff303030ff303030
def w418:=0xff33ff00f333f000ff33ff00f333f000
def w419:=0xff3f0000ff3f0000ff3f0000ff3f0000
def w420:=0xff5fff00ff5fff00ff5fff00ff5fff00
def w421:=0xff77ff00ff77ff00ff77ff00ff77ff00
def w422:=0xff880000ff880000ff880000ff880000
def w423:=0xffa00000ffa00000ffa00000ffa00000
def w424:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w425:=0xffaaff00ffaaff00ffaaff00ffaaff00
def w426:=0xffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0
def w427:=0xffc0ff00ffc0ff00ffc0ff00ffc0ff00
def w428:=0xffcc0f0cffcc0f0cffcc0f0cffcc0f0c
def w429:=0xffccccccffccccccffccccccffcccccc
def w430:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w431:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w432:=0xffff000000ff0000ffff000000ff0000
def w433:=0xffff00000f0f0000ffff00000f0f0000
def w434:=0xffff000033ff0000ffff000033ff0000
def w435:=0xffff00003f3f0000ffff00003f3f0000
def w436:=0xffff0000f0f00000ffff0000f0f00000
def w437:=0xffff0000f3f30000ffff0000f3f30000
def w438:=0xffff0cccffff0cccffff0cccffff0ccc
def w439:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w440:=0xffff88ccffff88ccffff88ccffff88cc
def w441:=0xffffa0f0ffffa0f0ffffa0f0ffffa0f0
def w442:=0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w443:=0xffffcccc0fff0cccffffcccc0fff0ccc
def w444:=0xffffcccc3333ccccffffcccc3333cccc
def w445:=0xffffffff0000f0f0ffffffff0000f0f0
def w446:=0xffffffff0000ff00ffffffff0000ff00
def w447:=0xffffffff00ccccccffffffff00cccccc
def w448:=0xffffffff0c000c00ffffffff0c000c00
def w449:=0xffffffff0f000000ffffffff0f000000
def w450:=0xffffffff0f0f0c0cffffffff0f0f0c0c
def w451:=0xffffffff30303030ffffffff30303030
def w452:=0xffffffff33003300ffffffff33003300
def w453:=0xffffffff33ff0000ffffffff33ff0000
def w454:=0xffffffffc0c0ccccffffffffc0c0cccc
def w455:=0xffffffffcccc0000ffffffffcccc0000
def w456:=0xfffffffff3f30000fffffffff3f30000
def s1_T : Nat := 0x82828282828282828282828282828282
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,7,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (1,5))) (RN (RL (1,3)) (RL (7,3)))) (RN (RN (RL (7,6)) (RL (1,4))) (RL (7,5)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w105,w58],[1,4]),([w70,w52],[1,3,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w58,w2,w3],[3,4,2,1,0]),([w70,w2,w3],[4,3,1,2,0]),([w52,w2,w0],[3,4,1,2,6,0]),([w105,w2,w0],[5,1,3,4,2,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w2,w3,w0],[1,2,3,5,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x28282828282828282828282828282828
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (5,4)) (RL (5,2))) (RN (RL (3,1)) (RL (5,1)))) (RN (RN (RL (3,2)) (RL (3,4))) (RN (RL (5,7)) (RL (3,7))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w52,w58],[1,4,2]),([w70,w105],[1,3])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w58,w2,w3],[3,4,1,2,0]),([w70,w2,w3],[4,3,2,1,0]),([w52,w2,w0],[3,4,1,2,5,0]),([w105,w2,w0],[3,4,2,1,6,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w2,w3,w0],[1,2,3,7,4,8,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x19901990199019901990199019901990
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,1]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[2,0,1])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s3_B s1_B s1_L rfl,mkSlice (w:=2) s3_B s2_B s2_L rfl,mkSlice (w:=1) s3_B s2_B s2_L rfl,mkSlice (w:=0) s3_B s1_B s1_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (1,[])) (RL (2,[(2,0,1)]))) (RN (RL (0,[(0,0,1)])) (RL (0,[(2,0,1)])))) (RN (RN (RL (3,[])) (RL (0,[(0,0,1),(2,0,2)]))) (RL (1,[(2,0,1)])))) (RN (RN (RN (RL (0,[])) (RL (2,[(2,0,2)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(2,0,2)])))) (RN (RN (RL (2,[])) (RL (0,[(2,0,1),(0,0,2)]))) (RL (1,[(2,0,2)])))))
def s3_t : Tabs := (14,20,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RN (RL (4,6)) (RL (11,13))) (RL (8,0))) (RN (RL (8,10)) (RL (11,3)))) (RN (RN (RN (RL (4,0)) (RL (11,14))) (RL (7,3))) (RN (RL (7,15)) (RL (12,13))))) (RN (RN (RN (RN (RL (4,5)) (RL (7,13))) (RL (7,5))) (RN (RL (8,9)) (RL (11,9)))) (RN (RN (RN (RL (11,15)) (RL (7,14))) (RL (11,10))) (RN (RL (7,6)) (RL (12,14)))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0:=[([w106,w93,w0,w1],[1,6,2,5,4,7,24,32]),([w123,w106,w0,w1],[2,11,1,5,6,4,21]),([w87,w93,w0,w1],[2,3,4,1,6,5,8]),([w2,w346,w0,w1],[2,1,3,4,6,5,21]),([w319,w3,w0,w1],[2,3,4,1,6,5,21]),([w123,w87,w0,w1],[2,5,1,6,4,7,21,31])]
noncomputable def s3_D3:=(BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
noncomputable def s3_G4x0:=[([w87,w3,w0,w1],[2,1,3,4,9,7,5,10,22,21]),([w232,w2,w3,w0,w1],[1,8,6,5,3,4,11,13,25,21,0]),([w87,w2,w3,w0,w1],[1,3,4,9,7,10,2]),([w15,w2,w3,w0,w33],[2,7,5,9,4,8,6,16,23,22,30,21]),([w2,w3,w0,w395,w1],[2,5,6,1,9,13,8,3,11,4]),([w70,w2,w3,w1,w33],[1,14,3,7,4,2,15,22,23,24,27]),([w118,w2,w3,w0,w33],[1,7,6,4,9,10,15,5,23,22,24,28]),([w2,w3,w0,w1,w415],[2,3,4,1,6,5,8,9]),([w2,w3,w0,w385,w1],[2,5,6,1,7,9,8,3]),([w106,w3,w0,w1,w33],[1,2,5,33,8,7,11,25,0]),([w2,w93,w0,w1,w33],[2,6,7,26,8,3,23,21,0])]
noncomputable def s3_G4x1:=[([w256,w2,w3,w0,w1],[9,13,3,2,8,12,14,11,6,1,5,7]),([w313,w2,w3,w0,w1],[7,9,1,3,10,2,19,12,5,22,21]),([w238,w2,w3,w0,w1],[11,3,2,12,1,5,4,8,10,13]),([w2,w341,w3,w0,w1],[2,12,4,3,9,10,1,18,23,24]),([w53,w2,w3,w0,w1],[4,3,1,14,9,2,8,20,23,21]),([w123,w2,w0,w1,w33],[2,1,6,34,8,7,11,26,0]),([w2,w338,w3,w0,w1],[2,3,7,9,8,6,1,17,14,22,24]),([w22,w2,w3,w1,w33],[2,12,3,7,4,1,16,22,23,29,21]),([w2,w3,w0,w383,w1],[2,5,6,1,7,9,8,3]),([w87,w3,w0,w1,w33],[5,2,1,25,8,7,3,24,0]),([w2,w3,w0,w1,w416],[2,3,4,1,6,5,8,9])]
noncomputable def s3_G4x2:=[([w2,w93,w3,w0,w1],[2,3,4,9,7,8,1]),([w233,w2,w3,w0,w1],[2,3,4,1,6,5,11,13,8,24,26,0]),([w2,w3,w0,w1,w202],[2,12,3,4,1,5,9]),([w2,w93,w0,w1],[2,1,3,4,9,7,6,8,22,24])]
noncomputable def s3_D4:=(BN (BL s3_G4x0) (BN (BL s3_G4x1) (BL s3_G4x2)))
set_option maxHeartbeats 0 in theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x1 : K true s3_T s3_t 3 s3_D3 s3_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x2 : K true s3_T s3_t 3 s3_D3 s3_G4x2 = true := rfl
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LN (LL s3_B s3_W s3_I3 s3_C4x0) (LN (LL s3_B s3_W s3_I3 s3_C4x1) (LL s3_B s3_W s3_I3 s3_C4x2)))
noncomputable def s3_G5x0:=[([w52,w2,w3,w0,w1],[3,4,9,7,6,5,2,1,21,10,24,22,23,0]),([w2,w3,w0,w1,w33],[2,1,4,7,6,5,22,8,10,23,24,21,0]),([w22,w2,w3,w0,w1],[2,12,9,13,3,1,22,10,16,21,29,7,23,0]),([w118,w2,w3,w0,w1],[1,3,11,10,9,6,5,23,12,15,24,28,4,22,0]),([w70,w2,w3,w0,w1],[1,14,9,13,3,2,22,8,15,24,27,7,23,0]),([w15,w2,w3,w0,w1],[2,3,11,8,9,5,6,23,14,16,21,30,4,22,0])]
noncomputable def s3_D5:=(BL s3_G5x0)
set_option maxHeartbeats 0 in theorem s3_C5x0 : K true s3_T s3_t 4 s3_D4 s3_G5x0 = true := rfl
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := (LL s3_B s3_W s3_I4 s3_C5x0)
noncomputable def s3_G6x0:=[([w2,w3,w0,w1],[2,1,3,4,9,7,6,5,8,24,21,22,23,0])]
noncomputable def s3_D6:=(BL s3_G6x0)
theorem s3_C6x0 : K true s3_T s3_t 5 s3_D5 s3_G6x0 = true := rfl
theorem s3_I6 : LevelNT true s3_T 6 s3_D6 := (LL s3_B s3_W s3_I5 s3_C6x0)
theorem s3_L : LowN true s3_R s3_T 7 := lowSearchT s3_B s3_I6 5 (rfl)
def s4_T : Nat := 0xbcbcbcbcbcbcbcbcbcbcbcbcbcbcbcbc
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,10,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (2,1)) (RL (2,0))) (RL (5,6))) (RN (RL (3,6)) (RL (5,1)))) (RN (RN (RN (RL (4,1)) (RL (7,6))) (RL (2,6))) (RN (RL (3,1)) (RL (4,6))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D0 : BTree StP := BL []
theorem s4_I0 : LevelNT true s4_T 0 s4_D0 := levelEmpty
noncomputable def s4_G1x0:=[([w311,w3],[1,3,2]),([w300,w0],[1,3,2])]
noncomputable def s4_D1:=(BL s4_G1x0)
theorem s4_C1x0 : K true s4_T s4_t 0 s4_D0 s4_G1x0 = true := rfl
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := (LL s4_B s4_W s4_I0 s4_C1x0)
noncomputable def s4_G2x0:=[([w58,w3,w0],[1,5,7,3,2,0]),([w51,w3,w0],[1,8,2]),([w52,w3,w0],[2,4,3,5,1,0]),([w86,w3,w0],[2,6,1])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w2,w3,w0],[9,10,6,7,4,8,0])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0xacacacacacacacacacacacacacacacac
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,6,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0:=[([w2,w3,w0],[2,4,5,1,3,6])]
noncomputable def s5_D2:=(BL s5_G2x0)
theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 63 (rfl)
def s6_T : Nat := 0xace0ace0ace0ace0ace0ace0ace0ace0
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x55555555555555555555555555555555,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[0,1,2])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s6_B s4_B s4_L rfl,mkSlice (w:=0) s6_B s2_B s2_L rfl,mkSlice (w:=8) s6_B s5_B s5_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (2,[]))) (RN (RL (0,[])) (RL (0,[(3,0,1)]))))
def s6_t : Tabs := (4,13,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (5,4)) (RL (10,2))) (RN (RL (15,14)) (RL (5,9)))) (RN (RN (RL (5,1)) (RL (10,3))) (RL (13,9)))) (RN (RN (RN (RL (6,4)) (RL (6,3))) (RL (6,14))) (RN (RN (RL (10,9)) (RL (7,3))) (RL (10,8))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0:=[([w27,w2,w0,w1],[1,3,2,5,7,4,12,10,15]),([w171,w3,w0,w1],[1,4,2,3,6,11,14])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
noncomputable def s6_G4x0:=[([w2,w3,w13,w0,w1],[1,2,5,8,3,10,7,6,13,9,15,0]),([w51,w3,w0,w1],[4,2,11,6,1,5,3,12,7,14,17]),([w10,w2,w3,w0,w1],[1,2,8,3,16,9,4,10,14,0])]
noncomputable def s6_D4:=(BL s6_G4x0)
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
noncomputable def s6_G5x0:=[([w2,w3,w0,w1],[1,15,3,14,7,2,8,5,9,6,16,0])]
noncomputable def s6_D5:=(BL s6_G5x0)
theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_C5x0)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 5 (rfl)
def s7_T : Nat := 0xeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaae
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s1_B s1_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s7_t : Tabs := (1,0,s7_C.map (mkCut true s7_Z),RE,RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w2,w3,w0,w1],[1])]
noncomputable def s7_D4:=(BL s7_G4x0)
theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0xa88aa88aa88aa88aa88aa88aa88aa88a
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s8_B s1_B s1_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,0,s8_C.map (mkCut true s8_Z),RE,RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D3 : BTree StP := BL []
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := levelEmpty
noncomputable def s8_G4x0:=[([w2,w3,w0,w1],[1])]
noncomputable def s8_D4:=(BL s8_G4x0)
theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
theorem s8_L : LowN true s8_R s8_T 5 := lowSearchT s8_B s8_I4 5 (rfl)
def s9_T : Nat := 0x88fa88fa88fa88fa88fa88fa88fa88fa
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,7,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (4,0)) (RL (6,14)))) (RN (RN (RL (11,14)) (RL (1,9))) (RL (11,10)))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0:=[([w2,w3,w0,w1],[1,3,4,6,7,5,2])]
noncomputable def s9_D3:=(BL s9_G3x0)
theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearchT s9_B s9_I3 5 (rfl)
def s10_T : Nat := 0xabc3eb00abc3eb00abc3eb00abc3eb00
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,0,8),(4,0,16)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x55555555555555555555555555555555,7,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,1,3,4]),(0x550055005500550055005500550055,4,[4,1,2]),(0xcccccccccccccccccccccccccccccccc,6,[0,2,3,4]),(0x5555000055550000555500005555,4,[3,1,2]),(0xaa00aa00aa00aa00aa00aa00aa00aa,4,[4,1,2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[3,4,1,2]),(0xffff0000ffff0000ffff0000ffff,5,[3,0,1,2]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,4,[0,3,4]),(0x33333333333333333333333333333333,4,[3,0,4,2]),(0xcccc0000cccc0000cccc0000cccc0000,3,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,4,1]),(0xf0f00000f0f00000f0f00000f0f00000,3,[0,1,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s3_B s3_L rfl,mkSlice (w:=4) s10_B s6_B s6_L rfl,mkSlice (w:=0) s10_B s1_B s1_L rfl,mkSlice (w:=2) s10_B s6_B s6_L rfl,mkSlice (w:=0) s10_B s1_B s1_L rfl,mkSlice (w:=1) s10_B s1_B s1_L rfl,mkSlice (w:=1) s10_B s7_B s7_L rfl,mkSlice (w:=0) s10_B s8_B s8_L rfl,mkSlice (w:=6) s10_B s4_B s4_L rfl,mkSlice (w:=0) s10_B s9_B s9_L rfl,mkSlice (w:=18) s10_B s5_B s5_L rfl,mkSlice (w:=0) s10_B s9_B s9_L rfl,mkSlice (w:=20) s10_B s5_B s5_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(2,1,3),(3,2,3)]))) (RL (0,[(2,0,2),(3,4,1)]))) (RN (RL (0,[])) (RL (0,[(2,1,2),(2,4,3),(2,0,5)])))) (RN (RN (RN (RL (5,[])) (RL (0,[(0,0,3)]))) (RL (3,[(0,0,2)]))) (RN (RL (0,[(2,0,3),(1,4,2)])) (RL (2,[(2,0,2)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (6,[(3,0,1)]))) (RL (0,[(2,1,2),(1,4,3)]))) (RN (RL (2,[(0,0,1)])) (RL (0,[(2,1,3),(3,4,0)])))) (RN (RN (RN (RL (3,[])) (RL (5,[(0,0,2)]))) (RL (0,[(2,1,2),(2,4,3)]))) (RN (RL (3,[(3,2,3)])) (RL (2,[(2,0,1),(0,0,2)])))))) (RN (RN (RN (RN (RN (RL (12,[])) (RL (0,[(2,1,2),(0,4,0)]))) (RL (3,[(3,2,3),(1,4,0)]))) (RN (RL (7,[(2,0,1)])) (RL (5,[(0,0,1)])))) (RN (RN (RN (RL (3,[(3,0,2)])) (RL (0,[(2,0,2),(2,4,3),(2,1,5)]))) (RL (0,[(2,0,3),(1,2,3)]))) (RN (RL (0,[(0,0,1)])) (RL (1,[(3,2,3),(1,4,0)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (0,[(0,1,3)]))) (RL (1,[(3,2,3)]))) (RN (RL (0,[(2,1,3),(1,4,2)])) (RL (0,[(1,2,3),(0,4,0),(0,1,4)])))) (RN (RN (RN (RL (0,[(1,2,3),(0,4,1)])) (RL (0,[(2,0,3),(3,4,1)]))) (RL (2,[(0,0,1),(2,0,2)]))) (RN (RL (1,[(3,0,2),(2,1,3)])) (RL (0,[(1,2,3),(3,1,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,1,3),(3,2,3)]))) (RL (0,[(2,0,2),(1,4,3)]))) (RN (RL (8,[(3,0,1)])) (RL (0,[(2,1,2),(1,2,3)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(2,0,2),(0,4,3)]))) (RL (0,[(2,0,2),(2,4,3)]))) (RN (RL (3,[(0,2,3)])) (RL (0,[(1,2,3),(3,0,4)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (0,[(0,1,3),(2,4,2)]))) (RL (4,[(2,0,2)]))) (RN (RL (4,[(0,0,1)])) (RL (0,[(0,0,1),(1,4,2)])))) (RN (RN (RN (RL (1,[(3,0,2)])) (RL (0,[(2,0,3)]))) (RL (4,[(2,0,1)]))) (RN (RL (1,[(0,2,3)])) (RL (2,[(2,0,1)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(0,0,1),(2,4,3)]))) (RL (0,[(2,1,2),(3,4,0)]))) (RN (RL (2,[(0,0,2)])) (RL (0,[(2,1,3)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,2),(1,2,3)]))) (RL (1,[(0,0,2)]))) (RN (RL (0,[(1,2,3)])) (RL (0,[(1,2,3),(2,4,0),(0,1,4)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(2,0,3),(3,2,3)]))) (RL (0,[(2,1,3),(1,2,3)]))) (RN (RL (4,[(0,0,2)])) (RL (0,[(1,2,3),(0,4,0),(3,1,4)])))) (RN (RN (RN (RL (0,[(1,2,3),(0,4,0)])) (RL (0,[(2,1,2)]))) (RL (0,[(2,0,2)]))) (RN (RL (1,[(3,0,2),(0,1,3)])) (RL (0,[(0,0,3),(3,2,3)]))))))))
def s10_t : Tabs := (80,55,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RN (RN (RL (8,12)) (RL (9,10))) (RN (RL (11,3)) (RL (22,2)))) (RN (RN (RL (8,1)) (RL (27,26))) (RL (24,28)))) (RN (RN (RN (RL (11,10)) (RL (22,5))) (RN (RL (22,6)) (RL (31,26)))) (RN (RN (RL (17,18)) (RL (17,20))) (RL (14,7))))) (RN (RN (RN (RN (RL (8,10)) (RL (17,1))) (RN (RL (17,19)) (RL (9,12)))) (RN (RN (RL (27,19)) (RL (22,3))) (RL (22,21)))) (RN (RN (RN (RL (14,12)) (RL (24,0))) (RN (RL (11,18)) (RL (13,1)))) (RN (RN (RL (13,5)) (RL (25,19))) (RL (22,18)))))) (RN (RN (RN (RN (RN (RL (9,1)) (RL (11,19))) (RN (RL (17,21)) (RL (23,7)))) (RN (RN (RL (22,19)) (RL (27,10))) (RL (23,30)))) (RN (RN (RN (RL (14,30)) (RL (14,26))) (RN (RL (24,26)) (RL (11,1)))) (RN (RN (RL (16,0)) (RL (25,21))) (RL (22,20))))) (RN (RN (RN (RN (RL (13,12)) (RL (22,30))) (RN (RL (14,10)) (RL (31,28)))) (RN (RN (RL (29,28)) (RL (27,30))) (RL (31,30)))) (RN (RN (RN (RL (16,1)) (RL (14,28))) (RL (29,21))) (RN (RN (RL (22,7)) (RL (22,4))) (RL (15,7))))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D3 : BTree StP := BL []
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := levelEmpty
noncomputable def s10_G4x0:=[([w148,w7,w94,w1,w4],[10,1,7,13,6,4,26,12,2,11]),([w83,w7,w42,w1,w4],[7,13,1,10,4,15,12,11,26]),([w7,w3,w376,w1,w4],[3,8,10,13,4,2,5,9,12,7,15,16,23]),([w7,w347,w0,w1,w4],[3,8,10,1,13,5,9,12,2,23]),([w305,w3,w0,w1,w4],[4,3,2,8,10,1,13,23,72,60]),([w7,w3,w186,w1,w4],[3,8,10,13,4,2,5,9,12,7,15,16,23]),([w7,w177,w0,w1,w4],[3,8,10,1,13,5,9,12,2,23]),([w151,w7,w97,w1,w4],[3,1,10,13,33,12,2,11,26]),([w85,w7,w43,w1,w4],[3,1,10,13,4,12,17,11,26]),([w7,w94,w97,w1,w4],[13,7,10,1,8,6,9]),([w7,w42,w43,w1,w4],[3,1,10,13,8,4,9,12,2,23])]
noncomputable def s10_D4:=(BL s10_G4x0)
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
noncomputable def s10_G5x0:=[([w7,w3,w184,w0,w1,w4],[3,8,4,2,5,7,15,13,63,12,16,10,23]),([w17,w2,w109,w3,w0,w1],[4,1,14,2,56,8,5,9,15,60,58]),([w170,w8,w3,w0,w1,w4],[2,4,16,32,8,1,90,9,7,23,65,63,62,56]),([w2,w3,w186,w1,w4],[56,4,2,3,58,130,14,6,62,59,0]),([w2,w177,w0,w1,w4],[58,2,4,1,56,104,14,6,59,62,0]),([w7,w3,w97,w1,w4],[13,7,1,10,8,6,12,5,2,24,17,9,70]),([w7,w3,w43,w1,w4],[13,7,8,6,1,10,4,2,5,24,12,17,9,70]),([w224,w7,w3,w0,w1,w4],[3,15,8,10,1,13,2,4,16,5,12,9,23,66,70,0]),([w19,w7,w3,w0,w1,w54],[3,6,10,8,13,15,7,12,2,1,44,26,73,23,65,61]),([w301,w7,w3,w0,w1,w4],[3,8,6,4,5,15,7,2,1,9,13]),([w139,w7,w3,w0,w1,w4],[3,1,10,13,8,16,4,9,12,2,23,78,66,70,0]),([w19,w7,w3,w0,w1,w21],[3,6,25,10,13,8,57,7,1,26,120,73])]
noncomputable def s10_G5x1:=[([w11,w17,w7,w3,w0,w1],[1,10,13,22,6,57,16,3,20,9,98]),([w7,w307,w3,w0,w1,w4],[3,10,1,13,6,8,15,2,5,29]),([w246,w2,w3,w0,w1,w4],[4,2,3,14,5,21,7,15,56,9,59,61]),([w19,w157,w3,w0,w1,w4],[4,3,15,7,2,13,8,10,63,1,16,43,23,56]),([w19,w7,w127,w3,w0,w1],[3,15,10,25,13,4,5,7,2,16,1,12,9,8,23]),([w117,w7,w3,w0,w1,w4],[4,32,2,8,5,3,27,7,20,16,9,12,10,1,23,65,0]),([w19,w32,w3,w0,w1,w4],[4,7,13,15,2,14,10,62,1,16,43,23,63,56]),([w30,w3,w0,w1,w47,w4],[3,4,2,1,11,22,16,62,33,58,7,15,10,63]),([w61,w42,w0,w1,w4],[56,1,2,5,18,35,6,71,58,57,63])]
noncomputable def s10_G5x2:=[([w7,w109,w3,w0,w1,w4],[1,10,8,5,12,17,2,9,3,16,40,7,23,69]),([w61,w8,w3,w0,w1,w4],[5,2,6,32,1,3,56,60,9,7,22,59,63]),([w2,w174,w3,w0,w1,w4],[4,2,25,7,19,6,15,20,56,5,9,72,65,59]),([w15,w2,w3,w43,w1,w4],[4,6,1,132,3,60,9,2,22,56,79]),([w30,w6,w3,w0,w1,w4],[5,10,1,11,2,14,3,56,27,16,40,59,63]),([w11,w30,w3,w0,w1,w4],[5,20,17,10,2,14,27,59,3,1,16,37,11,63,56]),([w30,w38,w3,w0,w1,w4],[2,4,16,1,17,6,27,14,62,60,9,10,15]),([w11,w156,w3,w0,w1,w4],[5,1,17,10,2,8,20,13,63,3,16,37,11,56])]
noncomputable def s10_G5x3:=[([w7,w3,w0,w1,w112,w4],[3,1,10,13,6,8,29,97]),([w151,w7,w0,w1,w4,w54],[10,1,3,15,11,12,6,57,26,42,33,16,71,73,0]),([w85,w7,w0,w1,w4,w21],[10,1,3,6,5,12,11,26,23,16,57,101,71,73,0]),([w2,w3,w0,w1,w200,w4],[3,5,1,6,17,58,59,29,25,72,65,68,62,61]),([w7,w3,w0,w1,w114,w4],[3,6,8,1,45,4,33,26,7,47,11,129,71,57])]
noncomputable def s10_G5x4:=[([w7,w3,w365,w0,w1,w4],[3,10,8,6,2,45,11,28,52,44,26,15,61,71,65]),([w157,w3,w0,w1,w113,w4],[3,10,1,13,6,8,4,15,29,2,72]),([w61,w3,w43,w1,w4],[56,4,2,19,35,6,70,58,3,57,63]),([w11,w7,w127,w3,w0,w1],[1,10,13,22,6,11,2,5,4,16,3,20,12,9,57]),([w2,w3,w95,w0,w1,w4],[4,2,22,20,18,6,17,7,5,9,58,72,65,61])]
noncomputable def s10_G5x5:=[([w296,w7,w3,w0,w1,w4],[1,8,6,5,4,17,15,20,3,9]),([w36,w7,w3,w0,w1,w4],[1,8,5,17,12,15,20,3,16,9,27,37,25,23,69]),([w2,w42,w43,w1,w4],[56,4,1,2,18,3,19,14,5,6,110,58,0]),([w223,w7,w3,w0,w1,w4],[1,10,17,3,13,6,8,2,5,16,9,71,69,0]),([w155,w7,w3,w0,w1,w4],[1,16,5,17,4,15,6,20,8,3,9]),([w11,w7,w3,w0,w1,w54],[1,6,13,10,8,17,28,2,3,20,12,26,37,11,65,61,86]),([w35,w7,w3,w0,w1,w4],[8,3,16,4,2,5,7,15,27,10,9,12,13,23,109]),([w138,w7,w3,w0,w1,w4],[1,10,3,13,8,16,4,9,12,2,23,80,71,69,0]),([w11,w7,w3,w0,w1,w21],[1,6,13,10,22,8,57,3,20,26,37,127,86])]
noncomputable def s10_G5x6:=[([w7,w3,w0,w1,w113,w4],[3,10,1,13,6,8,29,100]),([w7,w94,w0,w1,w4],[3,10,1,8,6,4,41,2,11,7,57,15,9,71]),([w148,w7,w3,w1,w4,w54],[7,13,1,2,11,12,6,26,42,4,16,65,70,73,0]),([w7,w42,w0,w1,w4],[10,1,8,6,3,4,2,5,11,12,7,57,15,9,71]),([w83,w7,w3,w1,w4,w21],[7,13,6,4,11,93,57,12,23,16,63,70,73,0]),([w2,w3,w0,w1,w413,w4],[5,6,18,1,32,59,56,29,72,65,61])]
noncomputable def s10_G5x7:=[([w7,w173,w3,w0,w1,w4],[1,8,6,10,5,4,17,2,20,63]),([w117,w17,w2,w3,w0,w1],[4,32,3,1,2,14,5,21,7,20,56,8,9,57,124,60]),([w7,w306,w3,w0,w1,w4],[13,1,10,3,6,8,17,2,4,29]),([w19,w17,w7,w3,w0,w1],[3,10,25,13,4,5,7,15,2,16,1,9,95]),([w156,w3,w0,w1,w112,w4],[3,1,10,13,6,8,5,17,29,2,72]),([w7,w163,w3,w0,w1,w4],[8,3,32,2,16,4,5,7,28,9,12,27,10,23]),([w7,w6,w3,w0,w1,w54],[10,1,2,11,28,12,8,26,13,16,3,61,66,87]),([w7,w94,w3,w0,w1,w4],[10,1,8,6,28,4,11,2,9,3]),([w7,w6,w3,w0,w1,w21],[1,10,3,6,28,4,24,11,8,26,13,16,119,66,87]),([w7,w38,w3,w0,w1,w4],[1,16,4,17,5,15,6,20,8,9,3]),([w7,w42,w3,w0,w1,w4],[1,10,8,6,4,5,2,11,9,3])]
noncomputable def s10_G5x8:=[([w7,w3,w0,w1,w4,w440],[3,10,1,13,4,12,2,17,9,23,16,8]),([w7,w3,w0,w1,w4,w101],[3,1,10,13,4,12,2,11,9,8]),([w83,w61,w3,w1,w4],[58,3,4,15,19,36,50,56,6,63,65,57,69,99]),([w30,w3,w0,w1,w4,w80],[4,2,7,1,10,27,11,56,9,62]),([w7,w161,w3,w0,w1,w4],[3,16,4,2,5,7,15,6,8,9,1,13]),([w7,w94,w0,w1,w4,w54],[10,1,3,15,11,12,6,26,42,4,8,65,66,0]),([w7,w42,w0,w1,w4,w21],[10,1,3,6,5,12,11,26,23,8,57,77,66,0]),([w83,w2,w42,w1,w4],[58,5,3,15,18,19,1,6,56,111,102,0]),([w85,w2,w43,w1,w4],[56,4,1,17,19,18,3,6,58,115,116,0]),([w32,w3,w0,w1,w4,w101],[5,2,7,13,1,10,11,56,9,59])]
noncomputable def s10_G5x9:=[([w32,w3,w12,w0,w1,w4],[4,27,3,24,2,14,1,58,10,16,38,63,62]),([w2,w3,w0,w1,w201,w4],[4,7,6,15,62,56,29,22,67,72,65,59,61]),([w7,w3,w96,w0,w1,w4],[3,27,8,4,15,5,2,9,12,1,16,38,20,23,66]),([w7,w3,w0,w394,w1,w4],[13,7,1,8,6,2,24,53,12,26,61,70,65]),([w7,w3,w12,w0,w1,w54],[13,2,12,41,27,8,15,3,6,26,73,10,16,23,61,57]),([w7,w3,w97,w0,w1,w4],[13,7,8,6,12,5,24,2,9,1]),([w7,w3,w12,w0,w1,w21],[3,27,1,6,4,8,23,24,12,5,26,10,16,121,73]),([w7,w3,w43,w0,w1,w4],[3,8,6,4,5,2,7,24,9,13,1]),([w32,w3,w0,w1,w48,w4],[5,7,17,1,24,25,4,16,59,56,3,13,63]),([w17,w2,w3,w0,w1,w80],[4,3,19,2,58,5,16,21,14,9,62,56,57,61])]
noncomputable def s10_G5x10:=[([w73,w7,w3,w0,w1,w4],[3,8,4,15,5,7,2,13,1,16,9,12,10,43,23,66]),([w7,w3,w39,w0,w1,w4],[7,13,16,6,4,5,2,15,8,9,1]),([w248,w2,w3,w0,w1,w4],[4,2,1,22,14,5,21,17,58,9,62,61]),([w17,w2,w3,w0,w1,w101],[4,1,18,2,56,16,21,14,9,59,57,61]),([w16,w2,w42,w0,w1,w4],[4,6,3,106,1,60,9,2,25,58,77]),([w32,w3,w39,w0,w1,w4],[2,4,16,7,13,15,6,14,62,9,59]),([w17,w2,w3,w96,w0,w1],[4,3,14,2,5,58,8,9,17,60,56]),([w85,w61,w0,w1,w4],[56,1,5,17,3,18,36,50,6,58,65,57,66,96])]
noncomputable def s10_G5x11:=[([w7,w3,w0,w1,w4,w441],[13,7,1,10,5,12,2,11,9,8]),([w7,w3,w97,w1,w4,w54],[13,7,1,2,11,12,6,26,42,5,57,8,69,0]),([w7,w3,w0,w1,w4,w80],[3,1,10,13,4,12,2,11,9,8]),([w7,w3,w43,w1,w4,w21],[3,13,6,4,11,7,79,57,12,23,8,63,69,0]),([w7,w3,w0,w1,w116,w4],[3,1,13,6,8,4,5,26,7,46,24,125,70,57]),([w107,w108,w3,w0,w1,w4],[2,16,8,4,51,17,5,15,7,44,33,23,66,65])]
noncomputable def s10_D5:=(BN (BN (BN (BN (BL s10_G5x0) (BN (BL s10_G5x1) (BL s10_G5x2))) (BL s10_G5x3)) (BN (BN (BL s10_G5x4) (BN (BL s10_G5x5) (BL s10_G5x6))) (BL s10_G5x7))) (BN (BN (BL s10_G5x8) (BL s10_G5x9)) (BN (BL s10_G5x10) (BL s10_G5x11))))
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x1 : K true s10_T s10_t 4 s10_D4 s10_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x2 : K true s10_T s10_t 4 s10_D4 s10_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x3 : K true s10_T s10_t 4 s10_D4 s10_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x4 : K true s10_T s10_t 4 s10_D4 s10_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x5 : K true s10_T s10_t 4 s10_D4 s10_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x6 : K true s10_T s10_t 4 s10_D4 s10_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x7 : K true s10_T s10_t 4 s10_D4 s10_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x8 : K true s10_T s10_t 4 s10_D4 s10_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x9 : K true s10_T s10_t 4 s10_D4 s10_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x10 : K true s10_T s10_t 4 s10_D4 s10_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x11 : K true s10_T s10_t 4 s10_D4 s10_G5x11 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LN (LN (LN (LN (LL s10_B s10_W s10_I4 s10_C5x0) (LN (LL s10_B s10_W s10_I4 s10_C5x1) (LL s10_B s10_W s10_I4 s10_C5x2))) (LL s10_B s10_W s10_I4 s10_C5x3)) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x4) (LN (LL s10_B s10_W s10_I4 s10_C5x5) (LL s10_B s10_W s10_I4 s10_C5x6))) (LL s10_B s10_W s10_I4 s10_C5x7))) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x8) (LL s10_B s10_W s10_I4 s10_C5x9)) (LN (LL s10_B s10_W s10_I4 s10_C5x10) (LL s10_B s10_W s10_I4 s10_C5x11))))
noncomputable def s10_G6x0:=[([w11,w2,w3,w0,w77,w1,w4],[20,5,17,4,1,56,59,21,29,48,58,61,76,80]),([w11,w17,w2,w3,w0,w1],[63,18,17,20,19,5,2,6,4,14,58,22,21,8,81,57,0]),([w117,w2,w3,w0,w1,w4],[56,32,1,5,18,14,123,60,59,7,20,65,57,0]),([w32,w3,w0,w1,w4],[64,3,1,66,14,10,2,5,12,11,73,7,13,72,0]),([w16,w2,w3,w0,w1,w4,w80],[30,4,3,21,2,58,62,18,33,92,67,61,0]),([w2,w109,w3,w0,w1,w4],[56,1,2,5,14,18,59,60,108,62,0]),([w24,w2,w3,w0,w1,w4],[57,59,20,21,4,63,24,14,64,81,2,67,62]),([w19,w7,w3,w0,w1,w4],[3,5,2,4,8,10,13,25,7,15,11,12,73,74,57,9,78,69,0]),([w15,w32,w3,w0,w1,w4],[10,1,16,14,64,7,5,2,22,12,24,59,9,73,72,0]),([w27,w2,w3,w0,w1,w4],[60,64,1,6,31,4,21,2,59,9,11,57,56,61]),([w2,w176,w3,w0,w1,w4],[56,64,1,4,2,21,14,59,9,15,57])]
noncomputable def s10_G6x1:=[([w139,w2,w3,w0,w1,w4],[58,3,2,4,19,1,14,100,6,56,15,21,62,65,68,70,78,0]),([w19,w2,w3,w0,w1,w21],[58,7,19,4,35,11,6,18,95,56,57,61,25,60,0]),([w2,w3,w184,w0,w1,w4],[63,19,2,7,18,6,15,5,14,12,62,17,94,68,59,0]),([w7,w107,w3,w0,w1,w4],[57,1,10,8,16,3,2,11,4,12,7,22,66,9,15,69,74,0]),([w19,w2,w18,w3,w0,w1,w4],[4,15,5,14,25,56,60,59,1,9,3,2,62,61,0]),([w19,w15,w2,w3,w0,w1,w4],[4,15,3,14,5,7,2,56,60,1,19,9,62,63,59,0]),([w15,w7,w3,w0,w1,w4],[1,10,8,6,57,3,16,5,12,7,22,15,96,66,2,24,69,74,0]),([w16,w2,w3,w0,w1,w4,w21],[3,4,30,1,6,64,58,61,105,11,25,2,60,62,0]),([w2,w3,w13,w12,w1,w4],[75,7,4,30,2,1,60,18,58,14,33,9,8,38,46,11,62,70]),([w2,w3,w43,w1,w4],[70,2,19,7,14,6,56,4,79,58,75,8,62,59,61,65,67,0])]
noncomputable def s10_G6x2:=[([w2,w3,w0,w1,w112,w4],[3,5,1,6,19,18,14,17,58,80,59,56,8,7,62,61,65,0]),([w2,w8,w3,w0,w20,w1,w4],[28,4,2,21,32,14,1,25,81,59,5,9,7,6,34,60,56]),([w2,w3,w0,w1,w114,w4],[56,63,18,22,4,11,1,36,5,7,47,76,6,65,71,62,67,0]),([w85,w2,w0,w1,w4,w21],[56,1,5,3,18,11,6,113,58,64,34,17,117,71,60,101,0])]
noncomputable def s10_G6x3:=[([w2,w18,w6,w0,w1,w4],[76,5,1,7,2,18,19,60,56,3,14,4,9,8,40,30,47,24,71]),([w170,w3,w0,w1,w4],[63,64,3,1,10,2,8,7,90,114,13,23,61,72,0]),([w35,w2,w3,w0,w1,w4],[60,4,21,2,59,1,18,122,6,12,11,30,31,7,3,65,56,61,0]),([w138,w2,w3,w0,w1,w4],[56,1,2,5,18,3,14,97,6,58,17,21,59,65,71,67,80,0]),([w2,w6,w3,w13,w0,w1,w4],[4,2,3,14,5,11,7,60,62,9,8,1,63,56,57,64,58]),([w11,w2,w3,w0,w1,w21],[56,20,18,4,35,6,19,11,5,22,98,58,57,61,60,0]),([w2,w3,w0,w1,w113,w4],[4,3,1,14,19,18,6,15,56,78,7,62,8,59,67,61,65,0]),([w19,w2,w3,w0,w132,w1,w4],[7,4,15,5,3,58,62,21,29,49,56,61,75,78]),([w83,w2,w3,w1,w4,w21],[58,3,4,11,19,6,118,56,34,112,15,61,64,70,60,93,0]),([w2,w42,w0,w1,w4],[71,2,18,3,14,6,58,5,1,56,4,76,8,59,67,68,77,0]),([w36,w2,w3,w0,w1,w4],[58,17,5,63,18,20,59,60,57,0])]
noncomputable def s10_G6x4:=[([w30,w3,w0,w1,w4],[64,3,1,6,69,14,5,12,10,17,27,2,11,73,72,0]),([w19,w2,w3,w0,w1,w113,w4],[4,7,19,15,62,56,1,6,29,63,49,67,57,0]),([w61,w3,w0,w1,w4],[64,3,1,6,35,56,2,5,7,58,12,72,0]),([w11,w7,w3,w0,w1,w4],[1,10,4,2,5,8,13,17,20,22,66,12,11,86,57,3,9,74,80,0])]
noncomputable def s10_G6x5:=[([w11,w2,w3,w13,w0,w1,w4],[4,17,5,14,22,58,60,3,62,9,2,1,59,63,0]),([w2,w173,w3,w0,w1,w4],[63,18,2,20,19,6,17,5,14,12,59,15,84,67,62,0]),([w11,w2,w3,w0,w1,w112,w4],[5,20,18,17,59,58,3,6,29,63,48,68,57,0]),([w19,w17,w2,w3,w0,w1],[63,19,15,7,18,4,2,6,5,14,56,25,21,8,85,57,0]),([w16,w17,w2,w3,w0,w1,w4],[3,4,30,6,1,64,58,9,2,25,61,67,57,62,0]),([w34,w2,w8,w3,w0,w1,w4],[4,28,11,1,3,21,36,22,56,2,6,5,7,24,39,60,59,61]),([w2,w6,w3,w0,w1,w21],[56,4,24,1,63,35,11,3,5,21,7,76,60,58,0]),([w2,w38,w3,w0,w1,w4],[60,5,2,59,6,20,18,91,21,12,11,62,56,61,0]),([w2,w42,w3,w0,w1,w4],[56,1,4,2,6,18,14,59,5,71,58,0]),([w7,w8,w3,w0,w1,w4],[73,8,2,4,6,45,13,1,3,12,11,9,7,10,82,57,74,66,0]),([w7,w6,w3,w0,w1,w4],[1,10,74,28,11,3,8,15,4,66,5,76,9,13,7,128,87,0])]
noncomputable def s10_G6x6:=[([w2,w3,w0,w1,w4,w101],[56,4,1,2,3,19,18,58,89,21,59,61,68,0]),([w17,w2,w8,w3,w0,w1,w4],[4,2,6,32,28,1,3,60,59,21,5,9,7,22,25,39,56,82,61,62,84,0]),([w2,w42,w0,w1,w4,w21],[56,1,5,18,6,11,71,58,77,64,34,76,61,68,0]),([w16,w2,w6,w3,w0,w1,w4],[4,2,3,14,60,11,5,7,63,56,18,9,8,62,59,64,57,58,0]),([w16,w2,w38,w3,w0,w1,w4],[21,4,2,20,6,60,1,14,62,91,18,16,64,0]),([w15,w2,w3,w0,w1,w4,w101],[31,4,1,21,2,56,59,19,5,89,68,61,0]),([w16,w2,w3,w0,w1,w47,w4],[30,4,3,21,2,1,11,62,22,33,9,16,55,79,58,64,57,60,0]),([w61,w3,w0,w1,w4,w21],[56,64,3,1,5,58,11,63,6,0])]
noncomputable def s10_G6x7:=[([w16,w7,w3,w0,w1,w4],[3,27,8,57,16,1,4,17,69,12,11,99,5,20,2,25,66,74,0]),([w2,w3,w185,w0,w1,w4],[58,57,3,4,2,14,21,62,9,64,56]),([w15,w17,w2,w3,w0,w1,w4],[1,4,31,6,3,64,56,9,2,22,61,68,57,59,0]),([w2,w3,w96,w0,w1,w4],[58,3,2,4,14,19,62,60,134,59,0]),([w7,w3,w12,w0,w1,w4],[13,74,12,24,1,3,5,27,17,8,69,75,9,20,10,126,73,0])]
noncomputable def s10_G6x8:=[([w2,w18,w3,w12,w0,w1,w4],[5,12,2,1,14,20,24,60,59,9,3,63,58,56]),([w15,w2,w3,w12,w0,w1,w4],[4,2,3,24,14,60,12,5,7,63,19,58,9,62,59,56,0]),([w17,w7,w3,w0,w1,w4],[13,7,10,1,57,6,63,5,4,17,15,83,66,69,0]),([w2,w8,w3,w0,w1,w4,w21],[28,11,6,1,3,4,36,56,5,7,60,24,22,34,2,21,59,82,61,62,0]),([w84,w2,w3,w0,w1,w4],[60,57,62,4,30,2,21,12,3,11,9,56,61]),([w44,w2,w3,w0,w1,w4],[57,62,7,4,21,63,11,14,85,64,2,68,59]),([w2,w3,w12,w0,w1,w21],[58,5,3,11,63,35,19,1,24,4,60,21,56,75,0]),([w2,w3,w43,w0,w1,w4],[58,3,2,4,14,19,6,62,70,56,0]),([w15,w2,w3,w0,w1,w48,w4],[31,4,25,21,3,2,24,5,59,9,16,54,1,77,56,64,57,68,0]),([w15,w16,w2,w3,w0,w1,w4],[6,4,3,21,1,64,60,9,2,7,22,25,57,59,62])]
noncomputable def s10_G6x9:=[([w2,w3,w39,w0,w1,w4],[60,4,2,62,6,7,19,88,21,12,11,59,56,61,0]),([w73,w2,w3,w0,w1,w4],[56,15,4,63,19,7,62,60,57,0]),([w15,w2,w3,w39,w0,w1,w4],[21,5,2,7,6,60,3,14,59,88,19,16,64,0])]
noncomputable def s10_G6x10:=[([w16,w30,w3,w0,w1,w4],[27,3,16,14,64,20,4,2,25,11,62,73,9,12,72,0]),([w15,w2,w3,w0,w1,w4,w21],[1,4,31,3,6,64,56,61,131,24,22,2,60,59,0]),([w7,w108,w3,w0,w1,w4],[57,3,6,27,1,17,8,16,69,5,9,41,20,2,25,11,66,74,0]),([w2,w3,w0,w1,w4,w80],[56,4,1,2,3,19,18,58,92,21,61,67,62,0]),([w2,w3,w43,w1,w4,w21],[58,3,4,11,19,6,70,56,34,75,2,61,64,67,79,0]),([w7,w3,w0,w1,w4,w54],[57,3,1,6,10,17,13,11,28,7,15,12,41,26,74,66,69,0]),([w7,w3,w0,w1,w4,w21],[3,1,57,6,10,5,12,13,63,7,11,24,66,69,0]),([w7,w127,w3,w0,w1,w4],[57,3,1,10,6,13,11,15,74,5,4,7,12,9,66,69,0]),([w2,w3,w0,w1,w4,w207],[56,57,1,4,22,2,58,5,9,40,6,71,68]),([w2,w3,w0,w1,w4,w64],[56,57,2,3,4,58,9,38,6,64,70,67]),([w2,w3,w0,w1,w116,w4],[58,63,19,25,5,24,3,36,4,20,46,75,6,65,59,68,70,0]),([w11,w16,w2,w3,w0,w1,w4],[4,17,1,22,14,5,58,60,3,18,9,2,62,63,59,0])]
noncomputable def s10_D6:=(BN (BN (BN (BN (BL s10_G6x0) (BL s10_G6x1)) (BL s10_G6x2)) (BN (BN (BL s10_G6x3) (BL s10_G6x4)) (BL s10_G6x5))) (BN (BN (BL s10_G6x6) (BN (BL s10_G6x7) (BL s10_G6x8))) (BN (BL s10_G6x9) (BL s10_G6x10))))
set_option maxHeartbeats 0 in theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x1 : K true s10_T s10_t 5 s10_D5 s10_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x2 : K true s10_T s10_t 5 s10_D5 s10_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x3 : K true s10_T s10_t 5 s10_D5 s10_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x4 : K true s10_T s10_t 5 s10_D5 s10_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x5 : K true s10_T s10_t 5 s10_D5 s10_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x6 : K true s10_T s10_t 5 s10_D5 s10_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x7 : K true s10_T s10_t 5 s10_D5 s10_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x8 : K true s10_T s10_t 5 s10_D5 s10_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x9 : K true s10_T s10_t 5 s10_D5 s10_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x10 : K true s10_T s10_t 5 s10_D5 s10_G6x10 = true := rfl
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LN (LN (LN (LN (LL s10_B s10_W s10_I5 s10_C6x0) (LL s10_B s10_W s10_I5 s10_C6x1)) (LL s10_B s10_W s10_I5 s10_C6x2)) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x3) (LL s10_B s10_W s10_I5 s10_C6x4)) (LL s10_B s10_W s10_I5 s10_C6x5))) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x6) (LN (LL s10_B s10_W s10_I5 s10_C6x7) (LL s10_B s10_W s10_I5 s10_C6x8))) (LN (LL s10_B s10_W s10_I5 s10_C6x9) (LL s10_B s10_W s10_I5 s10_C6x10))))
noncomputable def s10_G7x0:=[([w7,w3,w0,w1,w4],[13,7,1,10,6,8,4,2,57,5,11,69,12,66,72,0]),([w19,w2,w3,w0,w1,w4],[4,3,2,107,67,19,56,14,7,15,18,61,60,5,8,25,11,57,0]),([w2,w18,w3,w0,w1,w4],[57,20,6,5,12,68,14,2,25,19,24,9,3,30,60,61,0]),([w15,w2,w3,w0,w1,w4],[4,1,6,31,103,68,21,2,14,24,60,64,5,12,3,59,7,22,61,0]),([w11,w2,w3,w0,w1,w4],[5,1,2,133,68,18,58,14,20,17,19,61,60,4,8,22,11,57,0]),([w2,w3,w0,w20,w1,w4],[57,22,25,12,61,2,7,81,14,85,64,11,6,34,63,0]),([w2,w3,w13,w0,w1,w4],[57,7,6,4,67,5,14,2,22,18,11,9,31,60,1,64,61,0]),([w34,w2,w3,w0,w1,w4],[57,3,1,4,14,21,56,24,12,7,22,61,6,64,26,11,39,68,67,83,58,0]),([w2,w8,w3,w0,w1,w4],[60,2,14,4,82,18,3,6,19,1,12,11,67,68,57,61,0]),([w2,w6,w3,w0,w1,w4],[63,11,31,28,68,5,15,1,14,3,60,4,22,7,57,0])]
noncomputable def s10_G7x1:=[([w17,w2,w3,w0,w1,w4],[63,19,18,5,2,7,20,6,12,84,94,57,11,39,83,0]),([w16,w2,w3,w0,w1,w4],[4,3,6,30,135,67,21,2,14,11,60,64,5,12,1,62,20,25,61,0]),([w2,w3,w12,w0,w1,w4],[63,24,30,4,67,3,12,5,1,14,60,2,20,25,57,0]),([w2,w3,w0,w1,w4,w21],[4,3,1,83,56,24,6,57,11,58,5,61,12,7,22,68,25,67,34,0])]
noncomputable def s10_D7:=(BN (BL s10_G7x0) (BL s10_G7x1))
set_option maxHeartbeats 0 in theorem s10_C7x0 : K true s10_T s10_t 6 s10_D6 s10_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x1 : K true s10_T s10_t 6 s10_D6 s10_G7x1 = true := rfl
theorem s10_I7 : LevelNT true s10_T 7 s10_D7 := (LN (LL s10_B s10_W s10_I6 s10_C7x0) (LL s10_B s10_W s10_I6 s10_C7x1))
noncomputable def s10_G8x0:=[([w2,w3,w0,w1,w4],[4,3,2,1,14,72,6,19,18,11,67,68,12,5,7,0])]
noncomputable def s10_D8:=(BL s10_G8x0)
theorem s10_C8x0 : K true s10_T s10_t 7 s10_D7 s10_G8x0 = true := rfl
theorem s10_I8 : LevelNT true s10_T 8 s10_D8 := (LL s10_B s10_W s10_I7 s10_C8x0)
theorem s10_L : LowN true s10_R s10_T 9 := lowSearchT s10_B s10_I8 48 (rfl)
def s11_T : Nat := 0x98989898989898989898989898989898
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  intro s hs; cases hs
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,5,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RL (4,5)) (RL (4,0))) (RL (4,6))) (RN (RL (3,2)) (RL (3,1)))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D0 : BTree StP := BL []
theorem s11_I0 : LevelNT true s11_T 0 s11_D0 := levelEmpty
noncomputable def s11_G1x0:=[([w283,w2],[3,1,2]),([w126,w3],[1,2])]
noncomputable def s11_D1:=(BL s11_G1x0)
theorem s11_C1x0 : K true s11_T s11_t 0 s11_D0 s11_G1x0 = true := rfl
theorem s11_I1 : LevelNT true s11_T 1 s11_D1 := (LL s11_B s11_W s11_I0 s11_C1x0)
noncomputable def s11_G2x0:=[([w2,w3,w40],[1,2,5,4,0]),([w72,w2,w3],[2,1,3]),([w2,w3,w197],[4,3,2,5,0]),([w51,w2,w3],[4,3,1])]
noncomputable def s11_D2:=(BL s11_G2x0)
set_option maxHeartbeats 0 in theorem s11_C2x0 : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := rfl
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_C2x0)
noncomputable def s11_G3x0:=[([w2,w3,w0],[1,2,3,4,5,0])]
noncomputable def s11_D3:=(BL s11_G3x0)
theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchT s11_B s11_I3 63 (rfl)
def s12_T : Nat := 0xaac2aac2aac2aac2aac2aac2aac2aac2
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,3,11)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,3,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,2,0])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s12_B s5_B s5_L rfl,mkSlice (w:=4) s12_B s5_B s5_L rfl,mkSlice (w:=0) s12_B s11_B s11_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s12_t : Tabs := (3,16,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RL (1,0)) (RL (11,10))) (RN (RL (6,4)) (RL (9,8)))) (RN (RN (RL (13,5)) (RL (7,3))) (RN (RL (1,3)) (RL (1,4))))) (RN (RN (RN (RL (1,5)) (RL (13,12))) (RN (RL (6,2)) (RL (7,5)))) (RN (RN (RL (11,3)) (RL (1,2))) (RN (RL (6,14)) (RL (15,14)))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D3 : BTree StP := BL []
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := levelEmpty
noncomputable def s12_G4x0:=[([w2,w8,w3,w0,w1],[1,16,8,3,2,17,4,18]),([w52,w2,w3,w0,w1],[2,3,4,11,1,9,7,12,5,6,13]),([w86,w2,w3,w0,w1],[2,3,6,8,17,5,1,4]),([w51,w2,w3,w0,w1],[7,3,5,8,2,6,1,4,18]),([w58,w2,w3,w0,w1],[5,4,3,14,6,1,10,2,15,9,7])]
noncomputable def s12_D4:=(BL s12_G4x0)
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_C4x0)
noncomputable def s12_G5x0:=[([w2,w3,w0,w1],[1,5,6,8,19,7,2,3,9,10,4,17,18,0])]
noncomputable def s12_D5:=(BL s12_G5x0)
theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LL s12_B s12_W s12_I4 s12_C5x0)
theorem s12_L : LowN true s12_R s12_T 6 := lowSearchT s12_B s12_I5 5 (rfl)
def s13_T : Nat := 0x8800880088008800880088008800880
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s13_B s2_B s2_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,0,s13_C.map (mkCut true s13_Z),RE,RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D3 : BTree StP := BL []
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := levelEmpty
noncomputable def s13_G4x0:=[([w2,w3,w0,w1],[1])]
noncomputable def s13_D4:=(BL s13_G4x0)
theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
theorem s13_L : LowN true s13_R s13_T 5 := lowSearchT s13_B s13_I4 5 (rfl)
def s14_T : Nat := 0x82808280828082808280828082808280
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s14_B s11_B s11_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D3 : BTree StP := BL []
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := levelEmpty
noncomputable def s14_G4x0:=[([w2,w3,w0,w1],[1])]
noncomputable def s14_D4:=(BL s14_G4x0)
theorem s14_C4x0 : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_C4x0)
theorem s14_L : LowN true s14_R s14_T 5 := lowSearchT s14_B s14_I4 5 (rfl)
def s15_T : Nat := 0xaac2ea00aac2ea00aac2ea00aac2ea00
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3]),(0xcccccccccccccccccccccccccccccccc,6,[0,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,1,3,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa,4,[4,1,2]),(0x44444444444444444444444444444444,4,[2,3,4]),(0xff000000ff000000ff000000ff0000,4,[1,2,0]),(0x50505050505050505050505050505050,4,[1,3,4]),(0x55555555555555555555555555555555,5,[1,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[4,1,2,0]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,4,[0,3,4]),(0xcccc0000cccc0000cccc0000cccc0000,3,[0,2,3]),(0xf0f00000f0f00000f0f00000f0f00000,3,[0,1,3])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s15_B s12_B s12_L rfl,mkSlice (w:=2) s15_B s6_B s6_L rfl,mkSlice (w:=4) s15_B s6_B s6_L rfl,mkSlice (w:=1) s15_B s1_B s1_L rfl,mkSlice (w:=2) s15_B s2_B s2_L rfl,mkSlice (w:=16) s15_B s11_B s11_L rfl,mkSlice (w:=4) s15_B s2_B s2_L rfl,mkSlice (w:=0) s15_B s13_B s13_L rfl,mkSlice (w:=0) s15_B s14_B s14_L rfl,mkSlice (w:=6) s15_B s4_B s4_L rfl,mkSlice (w:=18) s15_B s5_B s5_L rfl,mkSlice (w:=20) s15_B s5_B s5_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (4,[(2,0,1)]))) (RL (0,[(0,1,2)]))) (RN (RN (RL (1,[])) (RL (2,[(3,0,1),(0,1,3)]))) (RL (2,[(0,2,3),(3,4,1)])))) (RN (RN (RN (RL (6,[])) (RL (4,[(0,0,1)]))) (RL (1,[(0,2,3),(3,4,1)]))) (RN (RL (3,[(0,0,1)])) (RL (0,[(2,2,3),(1,4,0)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (1,[(1,0,2)]))) (RL (2,[(2,1,2),(1,4,0)]))) (RN (RN (RL (0,[])) (RL (3,[(2,0,2)]))) (RL (2,[(3,0,2)])))) (RN (RN (RN (RL (10,[])) (RL (0,[(3,0,2)]))) (RL (1,[(3,2,3)]))) (RN (RL (1,[(0,2,3)])) (RL (0,[(2,1,3),(3,4,0)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (6,[(0,0,2)]))) (RL (0,[(0,0,1)]))) (RN (RN (RL (2,[])) (RL (0,[(3,0,1)]))) (RL (0,[(2,1,3),(1,4,0)])))) (RN (RN (RN (RL (11,[])) (RL (3,[(2,0,1)]))) (RL (4,[(0,0,2)]))) (RN (RL (3,[(0,0,2)])) (RL (2,[(3,2,3)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (5,[(3,0,2)]))) (RL (1,[(2,1,2),(1,4,0)]))) (RN (RN (RL (8,[])) (RL (1,[(3,0,3)]))) (RL (1,[(3,0,2)])))) (RN (RN (RN (RL (7,[])) (RL (5,[(3,1,2)]))) (RL (2,[(0,2,3)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(2,2,3),(3,4,0)])))))))
def s15_t : Tabs := (44,41,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RN (RN (RL (9,8)) (RL (9,0))) (RL (14,6))) (RN (RN (RL (14,30)) (RL (22,3))) (RL (23,21)))) (RN (RN (RN (RL (14,10)) (RL (17,3))) (RL (22,30))) (RN (RL (22,20)) (RL (13,5))))) (RN (RN (RN (RN (RL (14,12)) (RL (17,5))) (RL (11,19))) (RN (RL (23,7)) (RL (9,3)))) (RN (RN (RN (RL (17,21)) (RL (25,1))) (RL (22,6))) (RN (RL (27,19)) (RL (22,2)))))) (RN (RN (RN (RN (RN (RL (17,1)) (RL (25,24))) (RL (22,18))) (RN (RL (29,21)) (RL (22,16)))) (RN (RN (RN (RL (17,19)) (RL (13,1))) (RL (31,30))) (RN (RL (11,10)) (RL (22,4))))) (RN (RN (RN (RN (RL (11,3)) (RL (11,1))) (RL (13,12))) (RN (RL (23,19)) (RL (15,7)))) (RN (RN (RN (RL (17,16)) (RL (22,5))) (RL (9,12))) (RN (RL (9,1)) (RL (14,7))))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D3 : BTree StP := BL []
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := levelEmpty
noncomputable def s15_G4x0:=[([w59,w8,w38,w1,w4],[1,4,5,13,2,9,6,8,44,46]),([w2,w8,w12,w1,w48],[1,3,6,4,22,10,8,43,44]),([w53,w8,w39,w1,w4],[1,3,12,2,9,7,6,45,44]),([w44,w166,w3,w1,w4],[1,6,3,4,7,5,2,19,43]),([w24,w149,w2,w0,w1],[6,3,1,12,5,8,4,43,48]),([w44,w152,w2,w3,w1],[7,5,1,3,8,13,4,14,43,47]),([w2,w8,w6,w1,w47],[1,3,7,6,15,22,4,8,43,44]),([w24,w166,w0,w1,w4],[1,6,3,4,5,7,2,19,43])]
noncomputable def s15_D4:=(BL s15_G4x0)
set_option maxHeartbeats 0 in theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_C4x0)
noncomputable def s15_G5x0:=[([w49,w2,w8,w0,w1,w4],[1,3,7,4,22,6,10,2,9,11,8,51,48,45,43]),([w17,w2,w8,w6,w0,w1],[8,22,6,9,3,2,4,17,44,48]),([w168,w6,w3,w0,w1,w4],[1,7,15,5,4,3,45,12,6,9,27,37,2]),([w2,w339,w3,w0,w1,w4],[1,7,4,5,3,15,8,13,14,6,9,42,49,51]),([w240,w2,w3,w0,w1,w4],[7,5,2,1,4,10,11,14,8,3]),([w2,w3,w0,w1,w420,w4],[1,5,6,9,3,8,18,25,24,52,15,4,19,49,42]),([w35,w324,w3,w0,w1,w4],[2,1,11,4,6,3,8,5,7,25,12,28,19,49]),([w35,w2,w38,w0,w1,w4],[1,2,6,3,11,4,44,8,25,13,26,19]),([w2,w8,w3,w1,w116,w4],[1,2,9,5,6,8,22,21,10,47,4,48,44]),([w49,w168,w3,w0,w1,w4],[7,5,1,3,4,9,2,12,6,15,11,27,49,43,48]),([w50,w316,w3,w0,w1,w4],[3,6,14,4,5,9,2,13,17,18,21,23,42,47]),([w50,w59,w3,w0,w1,w4],[3,6,14,4,5,9,2,13,17,18,21,11,70,47])]
noncomputable def s15_G5x1:=[([w30,w6,w3,w0,w1,w4],[1,7,15,5,4,3,12,2,48,6,9,27,37,45]),([w35,w30,w3,w0,w1,w4],[2,1,11,4,6,3,8,5,7,13,12,28,19,45]),([w30,w38,w3,w0,w1,w4],[1,2,9,7,5,4,10,44,8,3]),([w30,w3,w0,w1,w47,w4],[1,6,3,4,5,15,11,47,29,41,2,43,46,42])]
noncomputable def s15_G5x2:=[([w2,w330,w3,w0,w1,w4],[1,2,9,4,7,18,10,14,8,3,12,49,53]),([w35,w2,w3,w39,w1,w4],[1,2,7,5,11,4,8,6,3,12,18,26,19,44]),([w2,w342,w3,w0,w1,w4],[1,12,4,5,3,15,8,13,14,6,9,7,49,53]),([w2,w6,w3,w0,w1,w133],[1,12,15,2,5,3,23,4,43,14,7,42,50]),([w15,w2,w8,w39,w1,w4],[1,2,12,3,9,7,6,8,44,11,45,0]),([w50,w2,w8,w3,w1,w4],[1,5,6,4,22,7,2,9,45,11,8,16,47,43]),([w49,w2,w3,w0,w1,w48],[1,7,5,3,8,9,43,11,23,12,14,48])]
noncomputable def s15_G5x3:=[([w2,w3,w0,w1,w200,w4],[1,7,5,3,8,13,2,9,14,47]),([w234,w2,w3,w0,w1,w4],[12,1,4,10,2,23,14,5,7,3,8]),([w108,w2,w8,w3,w1,w4],[7,2,14,4,11,10,5,1,46,50,42]),([w312,w2,w3,w0,w1,w4],[17,1,2,10,11,7,18,14,3,12,4,8,49,52]),([w299,w2,w3,w0,w1,w4],[4,1,10,7,11,18,14,2,8,6,51,45]),([w44,w2,w8,w3,w1,w4],[7,2,1,17,16,11,22,45,19,47]),([w44,w2,w175,w3,w1,w4],[1,4,2,7,3,14,11,8,20,26,10,6,13,19,43,50,47,0]),([w2,w8,w3,w130,w1,w4],[14,7,4,2,9,8,28,6,46,50,10,42]),([w164,w2,w8,w0,w1,w4],[6,4,8,2,17,11,10,7,13,45,47,42]),([w2,w3,w0,w1,w427,w4],[1,7,5,6,3,8,2,9,4]),([w2,w38,w6,w0,w1,w4],[14,3,7,15,5,25,8,4,43,13,26,44]),([w264,w2,w3,w0,w1,w4],[2,1,7,10,23,4,18,14,6,8])]
noncomputable def s15_G5x4:=[([w2,w128,w6,w0,w1,w4],[12,1,4,3,5,15,8,43,7,45,42]),([w107,w2,w8,w0,w1,w4],[6,2,1,4,11,10,3,7,45,42,51]),([w17,w2,w62,w3,w0,w1],[1,2,7,5,9,6,3,8,42,48,47]),([w15,w53,w8,w0,w1,w4],[2,11,10,3,7,1,16,45,6,42,46,44,0]),([w24,w2,w8,w0,w1,w4],[14,6,2,17,22,11,4,51,19,45,48]),([w15,w2,w38,w0,w1,w4],[1,7,2,3,5,25,9,8,44,13,26,11,42]),([w2,w3,w375,w0,w1,w4],[1,6,3,21,4,2,9,20,48]),([w50,w2,w3,w0,w1,w47],[1,3,6,5,8,43,11,23,13,24,19,47]),([w17,w36,w2,w3,w0,w1],[1,7,5,9,13,8,2,14,4,16,3,43,44,48]),([w15,w32,w8,w0,w1,w4],[2,9,3,7,1,6,16,45,60,11,42])]
noncomputable def s15_G5x5:=[([w163,w2,w3,w0,w1,w4],[2,1,4,11,7,5,14,8,13,12,6,3,19,49,42,44]),([w155,w2,w3,w0,w1,w4],[2,9,1,7,5,4,14,10,3,8]),([w119,w2,w3,w0,w1,w4],[2,1,10,11,4,7,14,8,3,12,20,6,42,49,44,62]),([w49,w32,w3,w0,w1,w4],[7,5,1,3,4,9,2,12,6,15,11,27,72,43,48]),([w35,w53,w3,w0,w1,w4],[2,11,10,1,7,5,3,13,12,17,8,36,9,60,44]),([w239,w2,w3,w0,w1,w4],[1,7,5,6,3,8,4,13,12,21,11,19,2,49,42]),([w35,w32,w3,w0,w1,w4],[2,1,11,4,6,3,8,5,7,25,12,28,19,46]),([w49,w53,w3,w0,w1,w4],[7,5,1,10,17,3,12,9,2,13,21,11,67,48]),([w119,w24,w2,w0,w1,w4],[1,17,2,11,10,4,14,66,12,6,8,42,0])]
noncomputable def s15_G5x6:=[([w17,w2,w8,w3,w12,w1],[8,22,9,7,5,6,2,4,16,43,47,44]),([w149,w2,w3,w0,w1,w4],[12,1,6,3,5,8,4,15,2]),([w241,w2,w3,w0,w1,w4],[6,3,2,1,10,11,20,4,8,12,42,44]),([w119,w44,w2,w3,w1,w4],[1,17,2,16,11,7,6,3,20,62,8,19,42,0]),([w15,w2,w8,w12,w1,w4],[1,3,6,10,2,7,44,8,16,46,47,45,0]),([w16,w2,w8,w6,w1,w4],[1,3,7,15,2,6,44,8,4,45,48,46,0]),([w16,w2,w8,w38,w1,w4],[1,2,9,4,7,44,6,11,14,8,0])]
noncomputable def s15_G5x7:=[([w49,w317,w3,w0,w1,w4],[7,5,1,3,4,9,2,12,13,21,23,27,42,43,48]),([w2,w3,w0,w1,w422,w4],[1,12,3,5,4,34,15,13,14,8,7,6,9,50]),([w17,w160,w2,w3,w0,w1],[9,8,3,6,5,1,18,53,15,24]),([w35,w318,w3,w0,w1,w4],[2,11,4,1,6,3,5,7,13,18,17,8,19,42])]
noncomputable def s15_G5x8:=[([w236,w2,w3,w0,w1,w4],[3,6,1,5,8,18,4,10,15,2,24]),([w2,w8,w128,w0,w1,w4],[14,4,6,2,9,28,45,7,51,42]),([w165,w2,w8,w3,w1,w4],[7,10,14,17,2,11,8,45,4,46,42]),([w2,w8,w0,w1,w114,w4],[1,2,9,3,7,8,22,21,15,48,4,47,44]),([w2,w340,w3,w0,w1,w4],[1,7,5,2,9,4,14,10,8,3]),([w16,w30,w8,w3,w1,w4],[2,1,11,4,7,5,6,8,42,46,16,19,61]),([w15,w36,w2,w0,w1,w4],[3,1,7,2,5,25,8,10,13,26,30,42,16,44]),([w2,w344,w3,w0,w1,w4],[1,21,2,9,7,5,10,14,47]),([w2,w175,w3,w0,w1,w4],[1,7,2,10,4,14,11,8,20,6,9,3,26,51,42])]
noncomputable def s15_G5x9:=[([w280,w2,w3,w0,w1,w4],[3,6,15,1,5,8,18,4,2,24]),([w235,w2,w3,w0,w1,w4],[6,3,1,10,2,23,20,4,5,8,52,46]),([w15,w16,w2,w8,w1,w4],[2,1,3,6,11,7,8,44,9,46,45,53])]
noncomputable def s15_G5x10:=[([w282,w2,w3,w0,w1,w4],[2,1,6,4,23,10,13,7,12,5,8,50,42]),([w59,w38,w3,w0,w1,w4],[1,2,9,5,4,16,13,44,8,3,38,42,45,0]),([w289,w2,w3,w0,w1,w4],[12,10,1,4,3,8,13,7,5,2,14]),([w310,w2,w3,w0,w1,w4],[10,1,4,6,2,13,11,8,7,12,5,50,42,46]),([w237,w2,w3,w0,w1,w4],[8,3,12,14,13,5,7,4,15,10,2]),([w2,w3,w0,w1,w423,w4],[1,5,6,4,10,3,8,25,18,24,12,9,53,49]),([w2,w8,w3,w1,w47,w4],[1,4,22,5,6,15,7,11,8,16,2,43,44,47,0]),([w17,w73,w2,w3,w0,w1],[1,3,6,9,12,8,2,17,4,7,18,43,44,48,42]),([w2,w6,w3,w0,w1,w47],[1,5,15,2,11,3,8,4,43,23,14,24,31,50,0]),([w59,w3,w0,w1,w47,w4],[1,6,3,4,5,15,17,11,47,31,2,46,42])]
noncomputable def s15_G5x11:=[([w32,w3,w12,w0,w1,w4],[1,3,10,4,25,5,2,47,6,12,9,35,43]),([w2,w3,w0,w1,w201,w4],[1,12,6,3,5,8,2,9,48]),([w2,w3,w0,w1,w419,w4],[1,7,5,6,3,8,4,15,2]),([w16,w59,w8,w3,w1,w4],[2,11,4,5,6,1,46,7,42,16,19,45,44,0]),([w53,w3,w0,w1,w48,w4],[1,7,5,10,17,3,11,48,30,2,45,42]),([w32,w3,w0,w1,w48,w4],[1,12,3,4,5,7,11,43,27,40,19,2,45,42,48]),([w152,w2,w3,w0,w1,w4],[3,14,7,5,8,13,4,15,2,42,47])]
noncomputable def s15_G5x12:=[([w16,w73,w2,w3,w1,w4],[1,3,2,5,6,12,8,4,18,26,31,42,19,44]),([w2,w8,w0,w1,w48,w4],[1,4,22,10,3,7,6,11,8,2,43,44,48,0]),([w53,w3,w39,w0,w1,w4],[1,3,10,9,2,16,12,44,8,36,7,42,45,0]),([w2,w3,w129,w0,w1,w4],[1,6,4,10,2,12,5,8,14,26,11,7,9,42,50,49]),([w2,w3,w0,w1,w421,w4],[1,12,13,5,11,9,3,8,14,7,6,4,52,49]),([w32,w3,w39,w0,w1,w4],[1,6,3,2,9,10,4,44,8,7]),([w2,w3,w373,w0,w1,w4],[1,6,3,2,9,10,4,12,18,8,7,42,49]),([w24,w2,w129,w0,w1,w4],[1,4,10,2,11,20,14,8,6,12,26,7,51,43,0])]
noncomputable def s15_G5x13:=[([w2,w3,w372,w0,w1,w4],[1,6,4,3,12,5,8,42,7,9,19,2,50,49]),([w16,w2,w3,w39,w1,w4],[1,3,2,5,6,12,8,4,18,26,44,11,19,42,43]),([w2,w3,w39,w12,w1,w4],[1,3,5,10,4,6,12,8,24,18,43,26,44]),([w2,w3,w12,w0,w1,w48],[1,3,10,4,2,11,5,8,14,23,24,30,43,51,0]),([w161,w2,w3,w0,w1,w4],[2,9,1,6,3,10,4,7,12,18,8,50,42])]
noncomputable def s15_G5x14:=[([w2,w3,w374,w0,w1,w4],[1,3,4,10,25,5,8,18,24,6,12,9,53,49]),([w50,w169,w3,w0,w1,w4],[3,13,5,1,4,9,2,17,12,10,11,6,49,47]),([w2,w3,w130,w12,w1,w4],[14,4,6,5,10,8,3,13,43,46,42]),([w17,w162,w2,w3,w0,w1],[9,8,3,5,7,14,13,53,19]),([w169,w3,w12,w0,w1,w4],[1,3,10,4,13,5,2,6,12,9,35,43,44,42,49]),([w50,w30,w3,w0,w1,w4],[3,13,5,1,4,9,2,12,10,11,6,29,73,43,47]),([w2,w3,w12,w0,w1,w133],[1,3,10,4,2,6,23,5,24,43,13,42,51]),([w35,w59,w3,w0,w1,w4],[2,11,4,1,6,3,5,13,18,17,8,38,19,61,44])]
noncomputable def s15_D5:=(BN (BN (BN (BN (BL s15_G5x0) (BL s15_G5x1)) (BN (BL s15_G5x2) (BL s15_G5x3))) (BN (BN (BN (BL s15_G5x4) (BL s15_G5x5)) (BL s15_G5x6)) (BN (BN (BL s15_G5x7) (BL s15_G5x8)) (BL s15_G5x9)))) (BN (BN (BL s15_G5x10) (BL s15_G5x11)) (BN (BN (BL s15_G5x12) (BL s15_G5x13)) (BL s15_G5x14))))
set_option maxHeartbeats 0 in theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x1 : K true s15_T s15_t 4 s15_D4 s15_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x2 : K true s15_T s15_t 4 s15_D4 s15_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x3 : K true s15_T s15_t 4 s15_D4 s15_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x4 : K true s15_T s15_t 4 s15_D4 s15_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x5 : K true s15_T s15_t 4 s15_D4 s15_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x6 : K true s15_T s15_t 4 s15_D4 s15_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x7 : K true s15_T s15_t 4 s15_D4 s15_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x8 : K true s15_T s15_t 4 s15_D4 s15_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x9 : K true s15_T s15_t 4 s15_D4 s15_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x10 : K true s15_T s15_t 4 s15_D4 s15_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x11 : K true s15_T s15_t 4 s15_D4 s15_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x12 : K true s15_T s15_t 4 s15_D4 s15_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x13 : K true s15_T s15_t 4 s15_D4 s15_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x14 : K true s15_T s15_t 4 s15_D4 s15_G5x14 = true := rfl
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LN (LN (LN (LN (LL s15_B s15_W s15_I4 s15_C5x0) (LL s15_B s15_W s15_I4 s15_C5x1)) (LN (LL s15_B s15_W s15_I4 s15_C5x2) (LL s15_B s15_W s15_I4 s15_C5x3))) (LN (LN (LN (LL s15_B s15_W s15_I4 s15_C5x4) (LL s15_B s15_W s15_I4 s15_C5x5)) (LL s15_B s15_W s15_I4 s15_C5x6)) (LN (LN (LL s15_B s15_W s15_I4 s15_C5x7) (LL s15_B s15_W s15_I4 s15_C5x8)) (LL s15_B s15_W s15_I4 s15_C5x9)))) (LN (LN (LL s15_B s15_W s15_I4 s15_C5x10) (LL s15_B s15_W s15_I4 s15_C5x11)) (LN (LN (LL s15_B s15_W s15_I4 s15_C5x12) (LL s15_B s15_W s15_I4 s15_C5x13)) (LL s15_B s15_W s15_I4 s15_C5x14))))
noncomputable def s15_G6x0:=[([w2,w128,w3,w0,w1,w4],[45,7,2,9,5,1,10,42,13,4,51,52,0]),([w107,w2,w3,w0,w1,w4],[45,7,2,43,1,12,11,10,4,3,42,51,0]),([w32,w3,w0,w1,w4],[42,3,5,9,69,6,7,1,10,4,2,60,67,53,0]),([w15,w53,w3,w0,w1,w4],[7,2,45,10,11,16,1,12,5,3,42,9,72,46,44,0]),([w24,w2,w0,w1,w4],[42,3,5,43,1,6,4,10,7,2,11,14,66,0]),([w24,w2,w3,w0,w1,w4],[42,5,7,2,11,1,10,4,14,43,66,56,0]),([w49,w2,w6,w3,w0,w1,w4],[1,7,5,4,48,43,12,3,9,45,56,0]),([w17,w58,w2,w3,w0,w1,w4],[3,6,5,8,18,1,29,9,25,4,42,43,15,20,49,0]),([w298,w2,w0,w1,w4],[45,43,3,1,5,6,9,42,46]),([w15,w32,w3,w0,w1,w4],[42,5,9,3,12,2,1,11,7,16,45,67,60,69,0]),([w53,w3,w0,w1,w4],[46,2,16,45,7,1,9,77,3,5,10,50]),([w27,w2,w3,w0,w1,w4],[44,1,2,43,7,42,12,14,11,4,3,19])]
noncomputable def s15_G6x1:=[([w16,w59,w3,w0,w1,w4],[3,2,46,13,16,11,1,5,9,42,73,6,4,45,44,0]),([w303,w2,w3,w1,w4],[42,45,3,5,43,4,6,46,19]),([w44,w2,w3,w1,w4],[42,3,5,43,1,6,17,7,2,11,16,20,62,19,0])]
noncomputable def s15_G6x2:=[([w2,w62,w6,w3,w0,w1,w4],[22,21,1,4,7,3,44,2,48,27,47]),([w2,w8,w3,w0,w1,w100,w4],[2,9,14,4,7,6,28,46,23,42,45,8,10,44,0]),([w2,w6,w3,w0,w1,w100,w4],[12,1,15,3,5,2,4,45,18,43,42,14,7,48,0]),([w16,w2,w8,w3,w1,w4],[44,1,2,7,16,8,9,5,6,11,46,15,42,45,43,0]),([w51,w2,w6,w3,w0,w1,w4],[17,15,3,2,7,45,54,75,20,6,12]),([w159,w2,w8,w3,w0,w1,w4],[4,21,6,7,2,11,45,42,46,10,48,44,0]),([w2,w8,w6,w0,w1,w4],[44,1,4,6,2,8,15,7,3,45,48,54,58,46,0]),([w2,w8,w3,w0,w20,w1,w4],[1,22,17,2,16,11,7,6,44,9,19,47,56,42,0]),([w2,w3,w0,w1,w114,w4],[48,1,7,5,3,9,2,15,21,43,20,4,54,49,42,51,0]),([w297,w2,w6,w3,w0,w1,w4],[12,21,4,1,5,3,48,18,45,6,7,27,2,59])]
noncomputable def s15_G6x3:=[([w15,w2,w8,w0,w1,w4],[44,1,2,6,16,8,9,3,7,11,45,10,42,46,43,0]),([w35,w2,w3,w0,w1,w4],[44,1,2,4,3,6,8,9,11,5,7,15,74,42,13,12,52,49,0]),([w2,w3,w0,w1,w202,w4],[46,2,9,4,13,3,14,12,8,7,5,76,15,52,0]),([w30,w3,w0,w1,w4],[42,3,9,5,68,6,7,1,4,10,2,61,70,49,0]),([w2,w3,w0,w1,w47,w4],[43,1,3,6,5,4,8,23,65,14,84,17,16,15,2,49,50,0]),([w86,w2,w6,w0,w1,w4],[54,5,45,4,12,15,6,2,82,50]),([w17,w2,w6,w3,w0,w1],[43,1,5,9,3,12,64,2,20,4,17,48,42,7,45,44,54,0]),([w49,w2,w3,w0,w1,w4],[43,1,5,3,12,4,9,2,7,14,20,17,54,49,11,51,48,64,42,0]),([w36,w2,w3,w0,w1,w4],[47,4,1,44,5,7,13,8,2,17,42,3,25,10,49,63,0])]
noncomputable def s15_G6x4:=[([w49,w15,w2,w3,w0,w1,w4],[7,1,5,2,9,12,43,14,11,3,48,45,42,0]),([w7,w2,w8,w3,w0,w1,w4],[2,9,6,7,4,46,28,45,42,1,10,44,0]),([w2,w62,w3,w0,w1,w4],[44,1,4,21,2,22,3,6,5,7,8,42,63,47,48,58,0]),([w2,w8,w3,w12,w1,w4],[44,1,10,7,2,8,4,6,5,46,47,55,58,45,0]),([w50,w16,w2,w3,w0,w1,w4],[3,1,13,2,5,43,6,11,24,4,19,47,46,42,0]),([w50,w2,w3,w12,w0,w1,w4],[1,3,13,4,47,6,43,9,5,46,65,0]),([w309,w2,w3,w0,w1],[43,45,3,1,5,6,46,42,52]),([w35,w15,w2,w3,w0,w1,w4],[2,1,11,7,5,8,44,10,12,6,9,45,42,0]),([w160,w2,w3,w0,w1,w4],[45,4,5,18,3,6,15,8,1,11,46,24,42,57,0]),([w51,w2,w3,w12,w1,w4],[55,3,46,4,13,10,7,2,63,51]),([w164,w2,w3,w0,w1,w4],[45,7,10,42,5,4,13,2,11,51,59,0]),([w2,w38,w3,w0,w1,w4],[44,1,2,9,5,7,10,8,14,13,4,74,25,3,42,52,0])]
noncomputable def s15_G6x5:=[([w162,w2,w3,w0,w1,w4],[46,4,10,3,13,8,12,1,7,5,11,85,53,59,0]),([w2,w3,w12,w0,w1,w100,w4],[3,14,13,5,10,4,2,46,6,42,24,43,47,0]),([w2,w3,w0,w1,w424,w4],[42,3,9,6,2,45,10,5,18,29,52,46,0]),([w17,w2,w8,w3,w0,w1,w4],[8,22,9,17,16,6,7,44,1,2,39,43,48,47,64,0]),([w16,w2,w6,w3,w0,w1,w4],[1,3,2,5,15,43,44,4,48,45,42,46,0]),([w16,w2,w38,w3,w0,w1,w4],[1,2,9,44,16,5,11,7,8,3,13,42,46,0]),([w2,w3,w0,w1,w133,w4],[43,3,5,6,7,1,4,10,23,42,14,20,50,51,0]),([w2,w3,w0,w1,w425,w4],[42,3,5,45,18,6,9,46,13,1,43]),([w16,w2,w3,w0,w1,w47,w4],[1,3,6,43,5,4,15,13,24,2,47,42,46,0])]
noncomputable def s15_G6x6:=[([w59,w3,w0,w1,w4],[45,2,46,4,6,1,3,15,81,5,9,51]),([w50,w2,w3,w0,w1,w4],[43,1,3,5,6,4,13,9,2,14,17,71,49,42,11,16,50,47,55,0]),([w15,w2,w3,w12,w0,w1,w4],[1,5,2,3,10,16,44,43,47,46,42,45,0]),([w108,w2,w3,w0,w1,w4],[46,2,6,43,1,13,11,4,10,5,42,50,0]),([w84,w2,w3,w0,w1,w4],[44,1,2,43,6,13,20,42,11,10,4]),([w2,w3,w0,w1,w48,w4],[43,1,5,7,3,4,8,23,14,56,20,17,79,19,2,49,51,0]),([w44,w2,w3,w0,w1,w4],[42,3,6,2,11,1,4,65,43,20,62,16,19,0]),([w86,w2,w3,w12,w0,w1,w4],[17,10,5,2,6,46,55,63,14,25,12]),([w15,w2,w3,w0,w1,w48,w4],[1,7,5,43,3,10,16,12,14,2,48,42,45,0]),([w15,w16,w2,w3,w0,w1,w4],[2,1,11,44,5,9,42,3,43,46,45,0])]
noncomputable def s15_G6x7:=[([w16,w30,w3,w0,w1,w4],[42,3,2,11,5,13,1,16,6,46,70,61,19,43,68,0]),([w302,w2,w3,w12,w0,w1,w4],[3,21,4,13,14,6,47,46,12,2,57]),([w2,w62,w3,w12,w0,w1,w4],[22,21,1,4,6,3,44,2,47,48]),([w17,w2,w3,w12,w0,w1],[43,1,3,9,5,6,2,4,47,14,55,24,17,13,16,46,44,42,71,0]),([w2,w3,w39,w0,w1,w4],[44,1,2,9,3,6,4,8,20,18,15,78,12,7,42,52,0]),([w2,w3,w130,w0,w1,w4],[46,6,2,3,9,1,4,42,18,10,50,52,0]),([w73,w2,w3,w0,w1,w4],[48,10,1,2,44,3,6,17,18,8,42,7,12,4,49,75,0]),([w17,w52,w2,w3,w0,w1,w4],[5,12,3,8,13,1,4,9,16,42,43,15,14,7,49,0]),([w165,w2,w3,w0,w1,w4],[46,6,4,42,3,10,18,2,11,50,57,0]),([w2,w3,w0,w1,w116,w4],[47,1,6,3,5,9,2,10,21,43,14,4,55,49,42,50,0]),([w15,w2,w3,w39,w0,w1,w4],[1,2,9,44,16,3,11,6,8,12,7,42,45,0]),([w35,w16,w2,w3,w0,w1,w4],[2,1,11,6,3,8,44,4,13,7,19,46,42,0])]
noncomputable def s15_D6:=(BN (BN (BN (BN (BL s15_G6x0) (BL s15_G6x1)) (BL s15_G6x2)) (BN (BL s15_G6x3) (BL s15_G6x4))) (BN (BN (BL s15_G6x5) (BL s15_G6x6)) (BL s15_G6x7)))
set_option maxHeartbeats 0 in theorem s15_C6x0 : K true s15_T s15_t 5 s15_D5 s15_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x1 : K true s15_T s15_t 5 s15_D5 s15_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x2 : K true s15_T s15_t 5 s15_D5 s15_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x3 : K true s15_T s15_t 5 s15_D5 s15_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x4 : K true s15_T s15_t 5 s15_D5 s15_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x5 : K true s15_T s15_t 5 s15_D5 s15_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x6 : K true s15_T s15_t 5 s15_D5 s15_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x7 : K true s15_T s15_t 5 s15_D5 s15_G6x7 = true := rfl
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := (LN (LN (LN (LN (LL s15_B s15_W s15_I5 s15_C6x0) (LL s15_B s15_W s15_I5 s15_C6x1)) (LL s15_B s15_W s15_I5 s15_C6x2)) (LN (LL s15_B s15_W s15_I5 s15_C6x3) (LL s15_B s15_W s15_I5 s15_C6x4))) (LN (LN (LL s15_B s15_W s15_I5 s15_C6x5) (LL s15_B s15_W s15_I5 s15_C6x6)) (LL s15_B s15_W s15_I5 s15_C6x7)))
noncomputable def s15_G7x0:=[([w315,w2,w3,w0,w1,w4],[42,45,46,43,3,5,9,1,4,32,6,50,51,52,0]),([w118,w2,w3,w0,w1,w4],[42,45,3,5,9,6,46,12,4,1,33,21,17,53]),([w2,w18,w3,w0,w1,w4],[42,5,9,43,14,50,13,6,10,2,3,16,44,0]),([w15,w2,w3,w0,w1,w4],[1,7,2,50,5,10,43,9,12,11,16,45,42,3,44,8,0]),([w52,w2,w3,w0,w1,w4],[46,4,11,12,50,5,13,3,1,15,8,9,42,7,59,0]),([w86,w2,w3,w0,w1,w4],[45,42,10,7,5,2,4,6,46,1,50,83,0]),([w2,w3,w13,w0,w1,w4],[42,3,9,43,20,51,6,16,2,1,44,7,12,5,0]),([w7,w2,w3,w0,w1,w4],[42,3,5,9,43,4,6,8,7,10,2,69,1,68,33,49,0])]
noncomputable def s15_G7x1:=[([w2,w3,w0,w1,w100,w4],[42,3,5,9,6,7,1,4,2,10,43,13,18,23,45,14,20,32,46,0]),([w2,w3,w0,w20,w1,w4],[42,3,5,52,1,16,6,34,7,56,2,65,9,53,50,51,0]),([w51,w2,w3,w0,w1,w4],[46,42,4,6,3,2,10,7,45,1,51,80,0]),([w159,w2,w3,w0,w1,w4],[42,13,18,4,21,52,2,1,6,7,3,45,14,20,46,10,5,0]),([w2,w8,w3,w0,w1,w4],[44,1,2,4,8,6,9,7,45,10,58,42,46,50,0]),([w2,w6,w3,w0,w1,w4],[1,12,4,22,52,5,3,45,44,15,43,2,7,50,48,8,27,42,0])]
noncomputable def s15_G7x2:=[([w17,w2,w3,w0,w1,w4],[43,1,3,5,6,7,4,9,71,42,14,64,17,16,52,49,0]),([w16,w2,w3,w0,w1,w4],[1,3,2,51,6,4,43,9,13,11,46,42,5,44,16,15,8,0]),([w58,w2,w3,w0,w1,w4],[45,10,11,25,51,3,4,1,5,18,8,9,42,6,57,0]),([w320,w2,w3,w0,w1,w4],[45,12,15,6,3,46,52,1,5,4,42,9,43,0]),([w2,w3,w12,w0,w1,w4],[1,6,4,51,22,10,52,13,2,46,43,5,3,44,47,8,42,0])]
noncomputable def s15_D7:=(BN (BN (BL s15_G7x0) (BL s15_G7x1)) (BL s15_G7x2))
set_option maxHeartbeats 0 in theorem s15_C7x0 : K true s15_T s15_t 6 s15_D6 s15_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C7x1 : K true s15_T s15_t 6 s15_D6 s15_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C7x2 : K true s15_T s15_t 6 s15_D6 s15_G7x2 = true := rfl
theorem s15_I7 : LevelNT true s15_T 7 s15_D7 := (LN (LN (LL s15_B s15_W s15_I6 s15_C7x0) (LL s15_B s15_W s15_I6 s15_C7x1)) (LL s15_B s15_W s15_I6 s15_C7x2))
noncomputable def s15_G8x0:=[([w2,w3,w0,w1,w4],[1,3,6,5,7,17,9,2,10,8,50,51,4,52,0])]
noncomputable def s15_D8:=(BL s15_G8x0)
theorem s15_C8x0 : K true s15_T s15_t 7 s15_D7 s15_G8x0 = true := rfl
theorem s15_I8 : LevelNT true s15_T 8 s15_D8 := (LL s15_B s15_W s15_I7 s15_C8x0)
theorem s15_L : LowN true s15_R s15_T 9 := lowSearchT s15_B s15_I8 48 (rfl)
def s16_T : Nat := 0x2c202c202c202c202c202c202c202c2
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,2,0])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s11_B s11_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s16_t : Tabs := (1,0,s16_C.map (mkCut true s16_Z),RE,RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
noncomputable def s16_G4x0:=[([w2,w3,w0,w1],[1])]
noncomputable def s16_D4:=(BL s16_G4x0)
theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_C4x0)
theorem s16_L : LowN true s16_R s16_T 5 := lowSearchT s16_B s16_I4 5 (rfl)
def s17_T : Nat := 0x99989998999899989998999899989998
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s17_B s11_B s11_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D3 : BTree StP := BL []
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := levelEmpty
noncomputable def s17_G4x0:=[([w2,w3,w0,w1],[1])]
noncomputable def s17_D4:=(BL s17_G4x0)
theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchT s17_B s17_I4 5 (rfl)
def s18_T : Nat := 0xaaaef00eaaaef00eaaaef00eaaaef00e
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,5,21)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,2,3,4]),(0x55555555555555555555555555555555,5,[1,2,3,4]),(0xffff0000ffff0000ffff0000ffff,5,[2,3,0,1]),(0x5555000055550000555500005555,4,[2,3,1]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,3,[0,3,4]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,3,[0,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,4,1,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,4,1,3]),(0x33003300330033003300330033003300,3,[0,2,4]),(0x30303030303030303030303030303030,3,[0,3,4])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s12_B s12_L rfl,mkSlice (w:=0) s18_B s16_B s16_L rfl,mkSlice (w:=0) s18_B s17_B s17_L rfl,mkSlice (w:=0) s18_B s11_B s11_L rfl,mkSlice (w:=6) s18_B s5_B s5_L rfl,mkSlice (w:=10) s18_B s5_B s5_L rfl,mkSlice (w:=0) s18_B s9_B s9_L rfl,mkSlice (w:=0) s18_B s9_B s9_L rfl,mkSlice (w:=8) s18_B s5_B s5_L rfl,mkSlice (w:=4) s18_B s5_B s5_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(1,0,2)]))) (RL (3,[(3,1,2)]))) (RN (RN (RL (9,[])) (RL (2,[(1,0,2),(1,4,3)]))) (RL (0,[(1,2,3)])))) (RN (RN (RN (RL (2,[])) (RL (2,[(1,1,2),(1,4,3),(3,0,5)]))) (RL (1,[(1,0,2)]))) (RN (RL (0,[(2,1,3)])) (RL (0,[(1,1,2)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (0,[(1,0,1)]))) (RL (1,[(1,0,1),(2,4,2)]))) (RN (RL (0,[(3,0,2)])) (RL (0,[(2,1,3),(1,4,0)])))) (RN (RN (RN (RL (3,[])) (RL (1,[(2,0,1)]))) (RL (1,[(1,0,2),(2,4,1)]))) (RN (RL (0,[(3,0,1)])) (RL (0,[(0,1,2)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,0,1),(2,4,3)]))) (RL (3,[(1,0,2)]))) (RN (RL (8,[])) (RL (0,[(1,1,2),(2,4,3)])))) (RN (RN (RN (RL (0,[])) (RL (2,[(1,1,2),(1,4,3)]))) (RL (3,[(1,1,2)]))) (RN (RL (1,[(1,0,1)])) (RL (0,[(0,1,2),(1,1,2)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (1,[(2,0,2)]))) (RL (0,[(1,1,3)]))) (RN (RL (0,[(2,2,3)])) (RL (0,[(2,2,3),(1,4,0)])))) (RN (RN (RN (RL (1,[])) (RL (2,[(1,0,2),(1,4,3),(3,1,5)]))) (RL (3,[(3,0,2)]))) (RN (RL (0,[(2,1,3),(2,2,3)])) (RL (0,[(1,0,2),(2,4,3)])))))))
def s18_t : Tabs := (41,36,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (12,0))) (RL (25,11))) (RN (RL (29,28)) (RL (3,6)))) (RN (RN (RL (2,6)) (RL (25,9))) (RN (RL (1,5)) (RL (25,24))))) (RN (RN (RN (RN (RL (21,7)) (RL (29,30))) (RL (18,20))) (RN (RL (18,22)) (RL (21,20)))) (RN (RN (RL (18,16)) (RL (3,5))) (RN (RL (25,26)) (RL (17,16)))))) (RN (RN (RN (RN (RN (RL (18,26)) (RL (15,30))) (RL (14,28))) (RN (RL (1,9)) (RL (13,5)))) (RN (RN (RL (2,10)) (RL (3,9))) (RN (RL (21,5)) (RL (23,7))))) (RN (RN (RN (RN (RL (2,0)) (RL (3,7))) (RL (12,28))) (RN (RL (12,8)) (RL (12,10)))) (RN (RN (RL (21,22)) (RL (13,9))) (RN (RL (12,4)) (RL (15,28))))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D2 : BTree StP := BL []
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := levelEmpty
noncomputable def s18_G3x0:=[([w247,w88,w0,w4],[8,25,16,7,3,15,32,17]),([w267,w89,w1,w4],[15,12,19,3,8,32,2,22])]
noncomputable def s18_D3:=(BL s18_G3x0)
theorem s18_C3x0 : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_C3x0)
noncomputable def s18_G4x0:=[([w140,w88,w3,w0,w1],[4,16,6,25,30,9,3,43,13,38]),([w167,w3,w0,w1,w4],[4,25,16,2,11,7,37,12,41,42]),([w145,w2,w13,w1,w4],[15,3,18,4,9,8,37,19,38]),([w141,w89,w3,w0,w1],[4,5,12,10,30,9,3,43,22,37]),([w229,w2,w3,w0,w1],[4,9,5,24,6,10,8,41,39,42,37]),([w88,w367,w0,w1,w4],[3,25,6,15,4,8,17,34,7,16,60,0]),([w268,w2,w0,w1,w4],[3,15,5,18,8,37,17,38,44,42]),([w308,w2,w0,w1,w4],[18,5,3,1,37,44,19,38]),([w304,w2,w0,w1,w4],[18,5,3,1,37,17,40,38,39]),([w89,w368,w0,w1,w4],[3,5,22,15,4,8,17,34,7,12,53,0]),([w2,w325,w0,w1,w4],[23,18,3,8,37,19,44,39,38]),([w323,w0,w1,w63,w4],[1,25,17,6,7,11,2,12,13,10,3,38])]
noncomputable def s18_G4x1:=[([w2,w327,w0,w1,w4],[6,18,23,3,15,38,22,17,39,37]),([w274,w2,w1,w4],[15,23,6,18,19,3,8,38,22,2,73,37]),([w2,w0,w1,w428,w4],[1,6,17,3,15,38,39,42]),([w2,w326,w0,w1,w4],[1,18,6,17,15,38,39,2,42]),([w88,w0,w1,w63,w4],[1,25,6,7,11,2,38,24,13,16,3,37,43]),([w249,w2,w0,w4],[15,22,12,18,8,3,19,7,23,38,76]),([w142,w2,w13,w0,w4],[8,3,18,9,5,37,15,17,38])]
noncomputable def s18_G4x2:=[([w2,w3,w33,w4,w64],[1,4,5,9,7,2,8,13,39]),([w89,w0,w40,w1,w4],[1,3,10,2,5,28,7,12,19,37,43]),([w2,w0,w403,w1,w4],[1,5,3,8,37,19,41,39,42]),([w34,w143,w2,w0,w4],[1,5,8,3,10,37,6,19,55,38]),([w19,w147,w2,w1,w4],[1,6,15,19,13,2,5,38,59,37,41]),([w104,w167,w3,w0,w1],[4,11,12,16,2,30,3,1,44,37]),([w322,w0,w40,w1,w4],[1,3,10,2,25,19,7,13,28,17,38]),([w104,w321,w3,w0,w1],[4,12,2,16,1,34,14,32,28,37,43,38]),([w314,w2,w0,w1,w4],[3,1,5,18,8,37,19,44,39,42]),([w19,w34,w2,w3,w33],[1,4,14,12,21,9,5,16,6,8,19,37,38,52])]
noncomputable def s18_D4:=(BN (BN (BL s18_G4x0) (BL s18_G4x1)) (BL s18_G4x2))
set_option maxHeartbeats 0 in theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C4x1 : K true s18_T s18_t 3 s18_D3 s18_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C4x2 : K true s18_T s18_t 3 s18_D3 s18_G4x2 = true := rfl
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LN (LN (LL s18_B s18_W s18_I3 s18_C4x0) (LL s18_B s18_W s18_I3 s18_C4x1)) (LL s18_B s18_W s18_I3 s18_C4x2))
noncomputable def s18_G5x0:=[([w142,w2,w0,w1,w4],[53,37,3,23,8,17,38,4,15,72,0]),([w141,w2,w3,w0,w1],[37,13,31,5,4,2,26,43,9,68,39,38,40,0]),([w2,w183,w13,w0,w1,w4],[20,3,35,4,8,5,37,1,15,17,38,0]),([w89,w3,w0,w1,w4],[4,5,14,26,2,12,43,64,21,3,37,39,45,40,0]),([w2,w357,w0,w1,w4],[58,37,1,13,9,38,7,11,42,40])]
noncomputable def s18_G5x1:=[([w140,w2,w3,w0,w1],[38,10,14,9,13,6,4,43,27,23,24,37,70,0]),([w51,w2,w0,w1,w63,w4],[17,6,7,18,1,13,15,38,5,23,16,2,40,37,43,0]),([w104,w2,w3,w0,w1,w4],[1,4,12,16,2,11,9,7,37,44,42,0]),([w2,w171,w3,w0,w1,w4],[4,20,5,16,14,13,10,38,29,11,42]),([w88,w3,w0,w1,w4],[4,6,14,25,16,43,24,21,63,37,3,40,39,45,0]),([w2,w364,w0,w1,w4],[37,1,14,5,7,6,38,18,10,31,19,51,2,41]),([w2,w366,w0,w1,w4],[37,1,13,14,27,7,11,38,18,40,47,41]),([w126,w2,w0,w1,w4],[23,22,3,18,28,2,7,1,38,17,31,19,37,41]),([w158,w2,w0,w1,w4],[23,22,3,18,12,2,7,1,27,17,37,11,38,41]),([w2,w361,w0,w1,w4],[37,1,13,20,17,45,40,15,11,42]),([w2,w356,w0,w1,w4],[54,38,1,10,9,37,7,2,42,39])]
noncomputable def s18_G5x2:=[([w231,w2,w0,w1,w63,w4],[1,11,15,13,6,5,37,14,48,57,41,0])]
noncomputable def s18_G5x3:=[([w2,w0,w406,w1,w4],[6,18,5,15,38,3,4,8,22,19,7,2,23,1,12,28,77,51,37,0]),([w158,w2,w0,w1,w63,w4],[13,17,5,6,18,14,37,1,10,40,44]),([w2,w3,w0,w396,w1,w4],[4,20,5,6,24,10,14,35,9,3,39,37,42,41,0]),([w2,w0,w99,w1,w4],[38,1,14,18,9,7,39,37,40,42,41,0]),([w106,w2,w3,w0,w1,w4],[20,4,12,16,14,13,37,1,21,42,44,38]),([w19,w2,w3,w1,w33,w4],[1,4,9,16,21,24,11,38,12,5,39,49,41,0]),([w2,w30,w3,w0,w1,w4],[4,20,12,6,14,10,13,37,27,39,42]),([w147,w2,w0,w1,w4],[38,15,22,17,1,2,7,13,3,37,59,41,0]),([w19,w2,w0,w1,w63,w4],[1,6,7,15,38,17,5,19,16,2,57,40,37,41,0]),([w2,w0,w1,w430,w4],[5,18,15,6,38,3,8,4,22,11,2,7,23,1,16,37,74,47,0]),([w2,w3,w13,w33,w4],[37,1,24,20,9,4,14,5,12,13,2,66,33,39,0])]
noncomputable def s18_G5x4:=[([w34,w2,w3,w0,w33,w4],[1,4,9,12,14,26,2,37,16,6,40,48,41,0]),([w10,w2,w3,w0,w4,w21],[29,5,1,2,11,46,37,6,25,40,45,38,41]),([w2,w0,w1,w431,w4],[1,18,8,6,5,37,3,19,7,23,38,22,13,10,2,41,0]),([w230,w2,w0,w40,w1,w4],[1,2,8,5,10,6,38,21,49,50,41,0]),([w19,w34,w2,w3,w0,w1],[1,4,14,11,21,2,9,43,37,8,38,52,0]),([w143,w2,w0,w1,w4],[37,8,3,5,1,7,10,17,23,19,38,55,41,0]),([w104,w2,w3,w0,w1],[37,1,14,11,24,4,2,26,38,44,62,0])]
noncomputable def s18_G5x5:=[([w34,w2,w0,w40,w1,w4],[1,5,7,8,2,3,37,6,12,19,50,39,38,41,0]),([w2,w358,w0,w1,w4],[37,1,20,6,8,39,10,3,46,38,2]),([w2,w3,w0,w1,w4,w80],[9,4,1,6,11,12,2,37,10,46]),([w126,w2,w0,w40,w1,w4],[10,3,6,5,18,21,1,38,13,39,44]),([w145,w2,w0,w1,w4],[60,38,15,17,6,8,3,37,4,75,0]),([w2,w3,w0,w1,w4,w64],[1,4,5,9,6,7,11,2,8,13,10,39,0]),([w2,w3,w0,w1,w4,w439],[1,4,9,5,2,16,11,38,13,45]),([w7,w2,w0,w40,w1,w4],[3,5,7,18,1,10,8,37,6,12,19,22,39,38,43,0]),([w16,w2,w3,w1,w4,w65],[27,4,1,10,2,7,11,5,39,38,56,41])]
noncomputable def s18_D5:=(BN (BN (BN (BN (BL s18_G5x0) (BL s18_G5x1)) (BL s18_G5x2)) (BL s18_G5x3)) (BN (BL s18_G5x4) (BL s18_G5x5)))
set_option maxHeartbeats 0 in theorem s18_C5x0 : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x1 : K true s18_T s18_t 4 s18_D4 s18_G5x1 = true := rfl
theorem s18_C5x2 : K true s18_T s18_t 4 s18_D4 s18_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x3 : K true s18_T s18_t 4 s18_D4 s18_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x4 : K true s18_T s18_t 4 s18_D4 s18_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x5 : K true s18_T s18_t 4 s18_D4 s18_G5x5 = true := rfl
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LN (LN (LN (LN (LL s18_B s18_W s18_I4 s18_C5x0) (LL s18_B s18_W s18_I4 s18_C5x1)) (LL s18_B s18_W s18_I4 s18_C5x2)) (LL s18_B s18_W s18_I4 s18_C5x3)) (LN (LL s18_B s18_W s18_I4 s18_C5x4) (LL s18_B s18_W s18_I4 s18_C5x5)))
noncomputable def s18_G6x0:=[([w2,w3,w0,w197,w1,w4],[38,43,10,21,4,9,13,14,6,1,27,23,24,71,44,40,37,0]),([w10,w2,w3,w0,w1,w4],[45,29,21,40,5,38,13,1,26,20,16,33,11,44,42,37,39,41,0]),([w19,w2,w3,w0,w1,w4],[43,7,2,16,1,9,11,49,39,8,21,37,40,45,0]),([w2,w3,w0,w1,w100,w4],[37,43,13,14,4,9,10,11,29,22,26,21,69,44,40,39,38,0]),([w51,w2,w3,w0,w1,w4],[43,10,4,20,16,51,14,36,39,15,1,29,6,3,24,38,37,40,0]),([w2,w183,w0,w1,w4],[43,7,5,3,12,15,16,6,8,20,38,17,37,42,0]),([w2,w3,w13,w0,w1,w4],[1,4,20,9,39,10,2,13,14,11,67,7,8,40,37,44,38,41,0]),([w34,w2,w3,w0,w1,w4],[43,11,12,1,4,9,2,48,40,8,3,14,37,45,39,0]),([w7,w2,w3,w0,w1,w4],[43,11,12,4,20,40,1,10,27,47,8,22,3,26,21,37,38,39,0]),([w2,w0,w1,w63,w4],[1,5,17,15,14,58,13,22,38,7,12,18,11,2,37,40,42,0])]
noncomputable def s18_G6x1:=[([w2,w0,w40,w1,w4],[1,9,10,3,21,54,2,23,37,7,38,19,39,42,28,50,0]),([w2,w3,w0,w1,w4,w65],[38,1,43,7,9,6,11,4,2,56,20,14,40,37,39,0]),([w16,w2,w3,w0,w1,w4],[37,27,14,24,6,1,39,10,20,46,12,33,2,44,42,40,38,41,0]),([w2,w3,w0,w1,w33,w4],[37,1,14,4,12,9,16,21,38,20,65,24,26,41,44,40,39,0]),([w2,w3,w0,w1,w4,w21],[37,1,43,7,9,2,5,4,11,61,20,21,39,45,40,0])]
noncomputable def s18_D6:=(BN (BL s18_G6x0) (BL s18_G6x1))
set_option maxHeartbeats 0 in theorem s18_C6x0 : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x1 : K true s18_T s18_t 5 s18_D5 s18_G6x1 = true := rfl
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LN (LL s18_B s18_W s18_I5 s18_C6x0) (LL s18_B s18_W s18_I5 s18_C6x1))
noncomputable def s18_G7x0:=[([w2,w3,w0,w1,w4],[1,4,13,10,14,42,9,21,43,12,11,2,7,16,8,44,0])]
noncomputable def s18_D7:=(BL s18_G7x0)
theorem s18_C7x0 : K true s18_T s18_t 6 s18_D6 s18_G7x0 = true := rfl
theorem s18_I7 : LevelNT true s18_T 7 s18_D7 := (LL s18_B s18_W s18_I6 s18_C7x0)
theorem s18_L : LowN true s18_R s18_T 8 := lowSearchT s18_B s18_I7 48 (rfl)
def s19_T : Nat := 0x2c2c20002c2c20002c2c20002c2c200
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,9,13),(3,1,9),(4,1,17)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,2,3,4])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s19_B s3_B s3_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,0,s19_C.map (mkCut true s19_Z),RE,RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D6 : BTree StP := BL []
theorem s19_I6 : LevelNT true s19_T 6 s19_D6 := levelEmpty
noncomputable def s19_G7x0:=[([w2,w3,w0,w1,w4],[1])]
noncomputable def s19_D7:=(BL s19_G7x0)
theorem s19_C7x0 : K true s19_T s19_t 6 s19_D6 s19_G7x0 = true := rfl
theorem s19_I7 : LevelNT true s19_T 7 s19_D7 := (LL s19_B s19_W s19_I6 s19_C7x0)
theorem s19_L : LowN true s19_R s19_T 8 := lowSearchT s19_B s19_I7 48 (rfl)
def s20_T : Nat := 0xa88aa888a88aa888a88aa888a88aa888
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,1,17)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s20_B s14_B s14_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D4 : BTree StP := BL []
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := levelEmpty
noncomputable def s20_G5x0:=[([w2,w3,w0,w1,w4],[1])]
noncomputable def s20_D5:=(BL s20_G5x0)
theorem s20_C5x0 : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LL s20_B s20_W s20_I4 s20_C5x0)
theorem s20_L : LowN true s20_R s20_T 6 := lowSearchT s20_B s20_I5 48 (rfl)
def s21_T : Nat := 0xaaaefaaeaaaefaaeaaaefaaeaaaefaae
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10),(4,12,28)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1,2,3,4])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s21_B s16_B s16_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s21_t : Tabs := (1,0,s21_C.map (mkCut true s21_Z),RE,RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D4 : BTree StP := BL []
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := levelEmpty
noncomputable def s21_G5x0:=[([w2,w3,w0,w1,w4],[1])]
noncomputable def s21_D5:=(BL s21_G5x0)
theorem s21_C5x0 : K true s21_T s21_t 4 s21_D4 s21_G5x0 = true := rfl
theorem s21_I5 : LevelNT true s21_T 5 s21_D5 := (LL s21_B s21_W s21_I4 s21_C5x0)
theorem s21_L : LowN true s21_R s21_T 6 := lowSearchT s21_B s21_I5 48 (rfl)
def s22_T : Nat := 0x8888fac88888fac88888fac88888fac8
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,6,22)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := []
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  intro s hs; cases hs
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s22_t : Tabs := (0,11,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RN (RL (3,2)) (RL (9,5))) (RL (9,8))) (RN (RN (RL (19,22)) (RL (6,22))) (RL (19,25)))) (RN (RN (RN (RL (3,1)) (RL (9,25))) (RL (6,4))) (RN (RL (6,2)) (RL (9,1))))),RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D3 : BTree StP := BL []
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := levelEmpty
noncomputable def s22_G4x0:=[([w2,w3,w0,w1,w4],[1,2,4,8,10,11,5,3,6,7,9])]
noncomputable def s22_D4:=(BL s22_G4x0)
theorem s22_C4x0 : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := rfl
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LL s22_B s22_W s22_I3 s22_C4x0)
theorem s22_L : LowN true s22_R s22_T 5 := lowSearchT s22_B s22_I4 48 (rfl)
def stop_T : Nat := 0xfcf0f3f00cc02220fcf0f3f00cc02220
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,1,9),(4,5,21),(5,4,36)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[5,1,4,2,3]),(0x55555555555555555555555555555555,9,[5,1,4,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,8,[5,0,1,4,2]),(0x44444444444444444444444444444444,6,[5,4,2,3]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,6,[5,1,2,3]),(0xffffffff00000000ffffffff,8,[0,1,4,2,3]),(0x44440000444400004444000044440000,4,[5,2,3]),(0x444444440000000044444444,4,[4,2,3]),(0x555500000000000055550000,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[2,5,1,4,0]),(0x55000000550000005500000055000000,3,[5,1,2]),(0x88008800880088008800880088008800,3,[5,4,2]),(0xf000f00000000000f000f0,4,[1,4,0]),(0xf000f00000000000f000f00,4,[1,4,0]),(0xff000000ff000000ff000000ff00,4,[5,2,0,1]),(0x33003300330033003300330033003300,4,[5,2,0,4]),(0xf000f000f000f000f000f000f000f00,5,[1,4,0,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[5,0,1,4,3]),(0x33333333333333333333333333333333,5,[2,5,3,0,4]),(0x5050505000000000505050500000000,4,[3,1,4]),(0xffff0000ffff0000ffff0000ffff,5,[2,5,3,0,1]),(0xf0f0f0f000000000f0f0f0f0,5,[0,1,4,3])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) stop_B s10_B s10_L rfl,mkSlice (w:=0) stop_B s15_B s15_L rfl,mkSlice (w:=8) stop_B s18_B s18_L rfl,mkSlice (w:=2) stop_B s6_B s6_L rfl,mkSlice (w:=17) stop_B s6_B s6_L rfl,mkSlice (w:=0) stop_B s19_B s19_L rfl,mkSlice (w:=18) stop_B s4_B s4_L rfl,mkSlice (w:=2) stop_B s2_B s2_L rfl,mkSlice (w:=16) stop_B s2_B s2_L rfl,mkSlice (w:=0) stop_B s20_B s20_L rfl,mkSlice (w:=24) stop_B s5_B s5_L rfl,mkSlice (w:=11) stop_B s5_B s5_L rfl,mkSlice (w:=4) stop_B s11_B s11_L rfl,mkSlice (w:=8) stop_B s11_B s11_L rfl,mkSlice (w:=8) stop_B s9_B s9_L rfl,mkSlice (w:=8) stop_B s9_B s9_L rfl,mkSlice (w:=8) stop_B s17_B s17_L rfl,mkSlice (w:=4) stop_B s21_B s21_L rfl,mkSlice (w:=0) stop_B s22_B s22_L rfl,mkSlice (w:=32) stop_B s1_B s1_L rfl,mkSlice (w:=0) stop_B s22_B s22_L rfl,mkSlice (w:=4) stop_B s16_B s16_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (19,[])) (RL (2,[(1,3,4)]))) (RN (RL (1,[(2,1,2),(3,5,4)])) (RL (2,[(3,2,3),(1,5,4)])))) (RN (RN (RL (0,[(0,1,3)])) (RL (0,[(0,1,4),(1,5,0)]))) (RL (0,[(3,0,1),(3,5,4)])))) (RN (RN (RN (RL (3,[(0,2,3),(3,4,1)])) (RL (1,[(0,1,4),(1,5,3),(0,2,6)]))) (RN (RL (1,[(3,3,4),(0,2,4),(3,6,1)])) (RL (0,[(0,1,2),(0,5,3),(1,0,6)])))) (RN (RN (RL (0,[(0,1,3),(1,1,3)])) (RL (0,[(2,1,3),(1,5,2),(1,0,5)]))) (RL (0,[(3,0,2),(3,5,3),(2,4,6)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (1,[(1,0,3),(0,5,4),(2,1,6)]))) (RN (RL (0,[(0,2,4),(3,0,2)])) (RL (0,[(2,1,2),(3,0,4)])))) (RN (RN (RL (0,[(2,1,3),(1,0,1)])) (RL (0,[(0,1,3),(3,5,2),(0,1,2)]))) (RL (0,[(0,2,4),(1,5,3),(0,1,6)])))) (RN (RN (RN (RL (2,[(3,2,3)])) (RL (0,[(2,1,3),(3,5,0)]))) (RN (RL (1,[(0,3,4)])) (RL (0,[(0,1,2),(0,3,4),(2,5,6)])))) (RN (RN (RL (0,[(2,2,3),(3,0,2)])) (RL (2,[(2,2,3),(1,5,0)]))) (RL (1,[(3,0,4),(3,5,1),(2,2,6)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(0,2,3),(1,5,1)]))) (RN (RL (0,[(2,1,3),(1,5,0),(0,1,2)])) (RL (0,[(3,1,2),(0,3,4),(3,6,2)])))) (RN (RN (RL (1,[(0,1,3)])) (RL (1,[(0,1,3),(0,2,4),(1,5,6)]))) (RL (0,[(1,0,1),(0,5,3)])))) (RN (RN (RN (RL (6,[(3,0,1)])) (RL (0,[(0,2,4),(0,5,1)]))) (RN (RL (1,[(3,0,1),(0,2,4)])) (RL (0,[(0,1,2),(2,2,3),(1,6,0)])))) (RN (RN (RL (0,[(3,0,2),(0,5,1)])) (RL (0,[(2,1,3),(0,5,4),(2,2,6)]))) (RL (2,[(1,0,3)]))))) (RN (RN (RN (RN (RL (5,[(0,1,2)])) (RL (0,[(1,0,3)]))) (RN (RL (0,[(3,0,1),(1,5,3)])) (RL (0,[(3,0,2),(0,5,1),(1,3,6)])))) (RN (RN (RL (0,[(0,2,3),(1,5,0)])) (RL (1,[(0,1,3),(2,1,3)]))) (RL (0,[(3,0,3),(3,5,2),(2,1,6)])))) (RN (RN (RN (RL (0,[(0,1,3),(2,1,3)])) (RL (1,[(0,1,4),(0,2,3)]))) (RN (RL (0,[(3,0,1),(3,5,2)])) (RL (0,[(0,1,2),(1,1,2),(3,3,4),(1,7,0)])))) (RN (RN (RL (5,[(0,1,3),(3,5,2)])) (RL (4,[(2,2,3)]))) (RL (0,[(2,2,3),(3,5,1),(1,0,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(3,0,3),(0,5,2),(2,1,6)]))) (RN (RL (1,[(0,3,4),(3,5,1),(2,2,6)])) (RL (0,[(3,1,2),(3,0,3)])))) (RN (RN (RL (0,[(3,0,3),(0,5,1)])) (RL (0,[(0,1,4),(3,5,2),(2,3,6)]))) (RL (0,[(1,0,1),(3,0,3)])))) (RN (RN (RN (RL (0,[(2,1,3),(1,5,0)])) (RL (0,[(0,1,4),(1,5,3)]))) (RN (RL (0,[(3,3,4),(0,2,4),(3,6,1)])) (RL (0,[(3,1,4)])))) (RN (RN (RL (1,[(0,1,4),(3,5,2)])) (RL (0,[(2,1,3),(0,5,4)]))) (RL (1,[(3,0,2)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (1,[(0,2,3)]))) (RN (RL (4,[(1,2,3)])) (RL (0,[(0,1,2),(1,1,2),(3,5,6),(3,0,3)])))) (RN (RN (RL (1,[(2,1,3)])) (RL (5,[(0,1,3),(3,5,4)]))) (RL (0,[(0,2,4)])))) (RN (RN (RN (RL (0,[(1,1,3),(3,0,1)])) (RL (0,[(3,1,4),(1,5,3)]))) (RN (RL (0,[(0,3,4),(0,5,2)])) (RL (0,[(0,1,2),(1,1,2),(3,0,4)])))) (RN (RN (RL (0,[(3,0,4),(0,5,1)])) (RL (2,[(1,2,3),(2,3,4)]))) (RL (1,[(1,2,3),(0,5,4)])))))) (RN (RN (RN (RN (RN (RL (15,[])) (RL (1,[(1,0,3),(0,5,2)]))) (RN (RL (0,[(0,3,4),(3,5,2)])) (RL (0,[(3,1,2)])))) (RN (RN (RL (1,[(2,1,3),(1,5,0)])) (RL (0,[(0,1,3),(2,2,3)]))) (RL (1,[(0,2,4),(1,0,2)])))) (RN (RN (RN (RL (3,[(2,1,2),(1,4,0)])) (RL (0,[(2,1,3),(0,2,3)]))) (RN (RL (0,[(0,3,4),(2,5,0),(2,2,6)])) (RL (0,[(0,1,2),(3,3,4)])))) (RN (RN (RL (1,[(0,2,4),(0,5,1),(3,3,4)])) (RL (1,[(0,1,2),(3,0,4)]))) (RL (1,[(3,0,4),(3,5,2),(2,1,6)]))))) (RN (RN (RN (RN (RL (3,[(3,2,3)])) (RL (0,[(2,2,3),(3,5,4)]))) (RN (RL (1,[(3,0,1)])) (RL (0,[(0,2,4),(0,5,1),(2,3,6)])))) (RN (RN (RL (0,[(0,1,3),(1,1,3),(3,5,6)])) (RL (0,[(2,1,3),(3,5,2),(1,0,5)]))) (RL (1,[(3,0,3),(3,5,1),(2,2,6)])))) (RN (RN (RN (RL (0,[(1,0,3),(3,0,3)])) (RL (1,[(2,1,3),(3,5,2),(2,0,5)]))) (RL (0,[(3,0,1),(3,5,3),(2,4,6)]))) (RN (RN (RL (0,[(2,2,3),(3,5,1)])) (RL (1,[(0,1,2),(3,0,3)]))) (RL (1,[(3,2,3),(0,2,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(0,2,3),(3,2,4)]))) (RN (RL (0,[(0,3,4),(3,5,1),(2,2,6)])) (RL (0,[(3,1,2),(3,0,4)])))) (RN (RN (RL (0,[(3,0,4),(3,5,3)])) (RL (0,[(0,1,4),(3,5,2),(0,1,2)]))) (RL (0,[(0,2,4),(2,5,3),(2,1,6)])))) (RN (RN (RN (RL (2,[(2,3,4)])) (RL (1,[(0,1,4),(1,5,3),(0,1,2)]))) (RN (RL (0,[(3,3,4)])) (RL (0,[(3,1,4),(3,0,2)])))) (RN (RN (RL (1,[(0,1,3),(0,1,4)])) (RL (0,[(2,1,3),(3,5,4)]))) (RL (0,[(3,0,2),(1,5,3)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (1,[(1,0,3),(0,5,4)]))) (RN (RL (0,[(0,3,4),(3,5,2),(2,1,6)])) (RL (0,[(2,1,2),(3,3,4),(1,6,0)])))) (RN (RN (RL (1,[(2,2,3),(1,5,0)])) (RL (3,[(1,1,2)]))) (RL (0,[(0,2,4),(3,5,1),(2,3,6)])))) (RN (RN (RN (RL (2,[(3,0,2)])) (RL (1,[(0,1,4),(0,1,2),(3,3,4)]))) (RN (RL (1,[(0,3,4),(3,5,1),(1,2,6)])) (RL (1,[(0,1,2),(0,3,4)])))) (RN (RN (RL (0,[(0,3,4),(0,5,1),(2,2,6)])) (RL (0,[(1,1,2),(3,3,4),(1,6,0)]))) (RL (1,[(3,0,4),(3,5,1)])))))) (RN (RN (RN (RN (RN (RL (18,[])) (RL (1,[(1,0,3),(0,5,2),(2,1,6)]))) (RN (RL (0,[(1,0,3),(3,5,1)])) (RL (1,[(0,1,2),(2,2,3)])))) (RN (RN (RL (1,[(2,2,3)])) (RL (1,[(0,1,3),(0,2,4)]))) (RL (1,[(3,0,3)])))) (RN (RN (RN (RL (1,[(0,1,3),(3,5,2)])) (RL (0,[(2,1,3),(3,0,2)]))) (RN (RL (0,[(3,0,1),(3,2,4)])) (RL (1,[(3,3,4),(2,1,2)])))) (RN (RN (RL (0,[(0,2,4),(0,5,1),(3,3,4)])) (RL (2,[(1,2,4)]))) (RL (0,[(3,0,3),(3,5,1)]))))) (RN (RN (RN (RN (RL (3,[(3,0,2)])) (RL (0,[(1,0,3),(3,5,2)]))) (RN (RL (1,[(0,2,4),(2,5,3)])) (RL (0,[(0,1,2),(0,4,5),(1,1,2)])))) (RN (RN (RL (1,[(0,2,4)])) (RL (0,[(2,1,3),(3,5,2),(2,0,5)]))) (RL (0,[(3,0,3),(3,5,2)])))) (RN (RN (RN (RL (0,[(0,3,4),(1,5,0)])) (RL (0,[(0,1,4),(1,0,1)]))) (RL (4,[(3,2,3),(1,4,0)]))) (RN (RN (RL (1,[(0,1,4),(3,0,1)])) (RL (1,[(0,2,4),(1,5,3)]))) (RL (0,[(2,2,3),(1,5,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(0,2,3),(3,5,4)]))) (RN (RL (3,[(1,0,2)])) (RL (0,[(3,1,2),(3,3,4)])))) (RN (RN (RL (3,[(2,1,2)])) (RL (0,[(1,1,3),(0,5,4)]))) (RL (0,[(3,0,1),(3,3,4)])))) (RN (RN (RN (RL (0,[(0,1,4),(3,5,2),(3,3,4)])) (RL (0,[(3,1,3),(0,1,4)]))) (RN (RL (0,[(0,3,4)])) (RL (0,[(3,1,4),(3,5,2)])))) (RN (RN (RL (1,[(0,2,4),(0,5,1)])) (RL (0,[(2,1,3),(0,5,4),(1,0,6)]))) (RL (1,[(1,0,2),(0,5,4)]))))) (RN (RN (RN (RN (RL (3,[(0,2,3)])) (RL (0,[(1,0,3),(0,5,1)]))) (RN (RL (0,[(3,1,3),(3,5,4)])) (RL (0,[(3,0,2),(0,5,1),(2,3,6),(2,4,7)])))) (RN (RN (RL (0,[(0,1,4),(3,5,3)])) (RL (0,[(0,1,3),(3,5,4)]))) (RL (0,[(3,0,3)])))) (RN (RN (RN (RL (0,[(3,1,2),(3,5,4)])) (RL (0,[(0,1,4),(3,0,2)]))) (RN (RL (0,[(3,3,4),(0,3,4),(3,6,2)])) (RL (0,[(0,1,2),(1,1,2),(1,0,3)])))) (RN (RN (RL (0,[(0,1,3),(3,1,4)])) (RL (1,[(2,1,2),(0,3,4),(3,6,1)]))) (RL (0,[(2,2,3),(3,5,0)])))))) (RN (RN (RN (RN (RN (RL (17,[])) (RL (1,[(1,0,3),(0,5,4),(2,2,6)]))) (RN (RL (0,[(0,1,2),(0,5,3)])) (RL (0,[(3,1,2),(3,5,3)])))) (RN (RN (RL (0,[(1,1,2),(0,3,4),(3,6,1)])) (RL (0,[(0,1,3),(0,1,2)]))) (RL (0,[(0,2,4),(2,5,0),(2,1,6)])))) (RN (RN (RN (RL (2,[(2,2,3)])) (RL (1,[(2,1,3),(0,1,2)]))) (RN (RL (1,[(0,3,4),(3,5,2)])) (RL (0,[(3,3,4),(1,5,0)])))) (RN (RN (RL (0,[(0,1,2),(2,5,3)])) (RL (1,[(2,1,2),(0,3,4),(1,5,6)]))) (RL (1,[(3,0,4),(3,5,2)]))))) (RN (RN (RN (RN (RL (4,[(3,2,3)])) (RL (0,[(3,1,3),(1,5,0)]))) (RN (RL (0,[(3,3,4),(3,5,2)])) (RL (0,[(0,2,4),(0,5,1),(1,3,6)])))) (RN (RN (RL (0,[(0,1,2),(2,5,3),(1,0,6)])) (RL (0,[(2,1,3),(3,5,2),(0,1,2)]))) (RL (1,[(3,0,3),(3,5,1)])))) (RN (RN (RN (RL (0,[(3,0,3),(3,5,4)])) (RL (1,[(0,1,4),(0,1,2)]))) (RL (1,[(0,2,4),(2,5,3),(2,1,6)]))) (RN (RN (RL (0,[(0,2,4),(1,5,3)])) (RL (1,[(0,1,2),(1,0,3)]))) (RL (1,[(3,2,3),(3,5,1)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (1,[(1,2,3)]))) (RN (RL (0,[(0,2,4),(3,5,1)])) (RL (0,[(1,0,1)])))) (RN (RN (RL (0,[(3,0,4),(1,5,3)])) (RL (1,[(0,1,4),(3,5,2),(3,3,4)]))) (RL (0,[(3,0,1),(3,5,3)])))) (RN (RN (RN (RL (0,[(2,2,3),(1,5,0)])) (RL (0,[(0,1,4),(1,5,3),(0,2,6)]))) (RN (RL (0,[(3,3,4),(3,5,2),(2,1,6)])) (RL (1,[(0,1,2)])))) (RN (RN (RL (0,[(0,2,3),(2,2,3)])) (RL (1,[(2,1,3),(3,5,4)]))) (RL (0,[(3,0,2),(3,5,3)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,0,3),(0,5,4),(2,1,6)]))) (RN (RL (1,[(0,3,4),(3,5,2),(2,1,6)])) (RL (0,[(2,1,2),(1,0,3)])))) (RN (RN (RL (0,[(0,2,4),(1,5,0)])) (RL (1,[(0,1,3),(3,5,2),(0,1,4)]))) (RL (0,[(0,2,4),(3,5,1),(1,0,6)])))) (RN (RN (RN (RL (2,[(3,0,3)])) (RL (0,[(1,0,3),(3,5,1),(2,2,6)]))) (RN (RL (0,[(0,3,4),(1,1,5)])) (RL (2,[(1,0,2)])))) (RN (RN (RL (1,[(0,1,2),(3,3,5),(1,0,6)])) (RL (1,[(2,1,2),(1,5,3)]))) (RL (0,[(3,0,4),(3,5,1),(2,2,6)])))))) (RN (RN (RN (RN (RN (RL (13,[])) (RL (0,[(1,0,3),(0,5,1),(2,2,6)]))) (RN (RL (0,[(2,1,3),(1,5,0),(2,1,2)])) (RL (0,[(3,1,2),(0,3,4)])))) (RN (RN (RL (2,[(0,2,3),(1,2,3)])) (RL (0,[(0,1,3),(0,2,4),(1,5,6)]))) (RL (0,[(3,0,1),(2,2,3)])))) (RN (RN (RN (RL (0,[(0,3,4),(0,5,1)])) (RL (0,[(3,1,3),(3,5,2)]))) (RN (RL (0,[(1,0,1),(0,5,4)])) (RL (1,[(0,1,2),(3,3,4),(0,2,4)])))) (RN (RN (RL (0,[(0,1,3),(0,1,4)])) (RL (0,[(2,1,3)]))) (RL (1,[(1,0,2)]))))) (RN (RN (RN (RN (RL (4,[(0,1,2)])) (RL (1,[(2,2,3),(3,5,0)]))) (RN (RL (0,[(3,0,1)])) (RL (0,[(0,1,2),(0,4,5),(1,1,2),(3,6,7)])))) (RN (RN (RL (1,[(0,3,4),(3,5,1)])) (RL (1,[(0,1,4),(2,5,3)]))) (RL (1,[(3,0,3),(3,5,2)])))) (RN (RN (RN (RL (0,[(0,3,4),(2,5,0)])) (RL (0,[(0,1,4),(0,2,3)]))) (RN (RL (0,[(0,2,4),(2,5,3)])) (RL (0,[(0,1,2),(1,1,2),(0,3,4),(2,5,7)])))) (RN (RN (RL (0,[(0,1,4),(3,0,1)])) (RL (1,[(0,1,2),(0,2,4),(1,6,3)]))) (RL (0,[(2,2,3),(3,5,1),(1,0,6)]))))))) (RN (RN (RN (RN (RN (RN (RL (14,[])) (RL (1,[(0,2,3),(3,5,4)]))) (RN (RL (0,[(0,1,3),(3,5,2)])) (RL (0,[(3,1,2),(1,0,3)])))) (RN (RN (RL (1,[(0,2,4),(3,5,1)])) (RL (0,[(3,0,3),(0,5,1),(2,2,6)]))) (RL (1,[(3,3,4),(3,5,1),(2,2,6)])))) (RN (RN (RN (RL (0,[(2,1,3),(3,5,2)])) (RL (1,[(0,1,4)]))) (RN (RL (1,[(3,3,4),(3,5,2),(2,1,6)])) (RL (0,[(3,1,4),(1,5,0)])))) (RN (RN (RL (0,[(0,2,3),(0,2,4)])) (RL (3,[(3,2,3),(1,4,0)]))) (RL (0,[(3,0,2)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (1,[(1,0,3),(0,5,1)]))) (RN (RL (0,[(0,2,4),(3,5,3)])) (RL (0,[(0,1,2),(3,0,5),(1,1,2),(3,6,7)])))) (RN (RN (RL (0,[(0,1,2)])) (RL (1,[(0,1,3),(3,5,4)]))) (RL (1,[(3,2,4)])))) (RN (RN (RN (RL (0,[(3,3,4),(3,0,4)])) (RL (1,[(0,1,4),(3,0,2)]))) (RN (RL (0,[(1,0,1),(3,3,4)])) (RL (0,[(0,1,2),(1,1,2),(3,0,3)])))) (RN (RN (RL (1,[(0,1,3),(0,1,4),(1,6,3)])) (RL (2,[(1,2,3),(2,2,4)]))) (RL (0,[(2,2,3),(3,5,1),(2,0,5)])))))) (RN (RN (RN (RN (RN (RL (21,[])) (RL (0,[(1,0,3),(0,5,2)]))) (RN (RL (0,[(0,2,3),(3,5,1)])) (RL (2,[(3,2,3),(1,5,0)])))) (RN (RN (RL (6,[(3,0,2)])) (RL (5,[(2,1,2)]))) (RL (0,[(0,2,4),(2,5,0)])))) (RN (RN (RN (RL (2,[(2,2,4)])) (RL (0,[(2,1,3),(0,1,2)]))) (RN (RL (0,[(0,3,4),(2,5,0),(2,1,6)])) (RL (0,[(0,1,2),(3,3,4),(1,6,0)])))) (RN (RN (RL (1,[(0,2,4),(3,0,2)])) (RL (2,[(2,2,3),(1,5,4)]))) (RL (0,[(3,0,4),(3,5,2),(2,1,6)]))))) (RN (RN (RN (RN (RL (4,[(2,1,2)])) (RL (1,[(2,2,3),(3,5,4)]))) (RN (RL (0,[(3,3,4),(3,0,2)])) (RL (0,[(0,1,2),(1,1,2),(0,3,4)])))) (RN (RN (RL (0,[(0,1,3),(0,1,4),(1,6,3)])) (RL (0,[(2,1,3),(3,5,2),(1,0,6)]))) (RL (0,[(3,0,3),(3,5,1),(2,2,6)])))) (RN (RN (RN (RL (0,[(1,0,3),(0,5,4)])) (RL (0,[(0,1,4),(0,1,2)]))) (RL (0,[(3,0,2),(3,5,4)]))) (RN (RN (RL (8,[(0,0,1)])) (RL (0,[(0,1,2),(3,0,3)]))) (RL (1,[(3,2,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (16,[])) (RL (0,[(3,0,3),(0,5,2)]))) (RN (RL (7,[(0,0,1)])) (RL (0,[(3,1,2),(0,2,4),(3,6,1)])))) (RN (RN (RL (2,[(1,2,3)])) (RL (0,[(0,1,4),(3,5,2),(1,0,6)]))) (RL (0,[(1,0,1),(2,2,3),(2,5,6)])))) (RN (RN (RN (RL (2,[(0,2,3)])) (RL (1,[(0,1,4),(1,5,3)]))) (RN (RL (1,[(3,3,4),(0,2,4)])) (RL (0,[(3,1,4),(3,0,1)])))) (RN (RN (RL (1,[(0,2,3),(0,2,4)])) (RL (0,[(3,1,4),(3,5,3)]))) (RL (0,[(3,0,2),(3,5,1)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (1,[(1,0,3),(0,5,1),(2,2,6)]))) (RN (RL (0,[(0,3,4),(3,5,1)])) (RL (1,[(0,2,4),(0,5,1),(1,3,6)])))) (RN (RN (RL (0,[(0,1,2),(0,2,4),(3,6,1)])) (RL (1,[(0,1,3),(1,5,2)]))) (RL (0,[(0,2,4),(1,5,1)])))) (RN (RN (RN (RL (0,[(0,1,4),(3,5,2)])) (RL (0,[(3,1,4),(1,5,3),(3,0,6)]))) (RN (RL (0,[(1,0,1),(2,5,3)])) (RL (0,[(0,1,2),(0,3,4)])))) (RN (RN (RL (0,[(3,1,2),(1,5,0)])) (RL (2,[(1,2,3),(2,5,4)]))) (RL (0,[(3,0,4),(3,5,1)])))))) (RN (RN (RN (RN (RN (RL (20,[])) (RL (0,[(1,0,3),(0,5,2),(2,1,6)]))) (RN (RL (0,[(0,3,4),(0,5,2),(2,1,6)])) (RL (0,[(3,1,2),(0,3,4),(1,5,6)])))) (RN (RN (RL (0,[(0,2,3)])) (RL (0,[(0,1,3),(0,2,4)]))) (RL (1,[(3,2,4),(1,5,3)])))) (RN (RN (RN (RL (1,[(0,2,3),(3,5,1)])) (RL (0,[(2,1,3),(3,0,2),(3,6,3)]))) (RN (RL (0,[(3,3,4),(3,5,1)])) (RL (1,[(0,1,2),(3,3,4)])))) (RN (RN (RL (3,[(1,2,3)])) (RL (0,[(1,1,3),(2,5,0)]))) (RL (0,[(3,0,4)]))))) (RN (RN (RN (RN (RL (1,[(2,2,3),(3,5,1)])) (RL (0,[(1,0,3),(3,5,2),(2,1,6)]))) (RN (RL (1,[(3,3,4),(3,5,2)])) (RL (0,[(0,2,4),(0,5,1),(1,0,6)])))) (RN (RN (RL (0,[(0,1,3),(1,5,0)])) (RL (1,[(2,1,3),(3,5,2),(1,0,5)]))) (RL (1,[(3,0,3),(3,5,4)])))) (RN (RN (RN (RL (0,[(0,3,4),(3,3,4)])) (RL (0,[(0,1,4),(2,1,2)]))) (RL (0,[(0,2,4),(2,5,3),(1,0,6)]))) (RN (RN (RL (2,[(2,3,4),(1,5,0)])) (RL (1,[(0,1,2),(0,2,4)]))) (RL (0,[(2,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(0,2,3),(3,5,1),(0,2,4)]))) (RN (RL (2,[(2,2,4),(1,5,0)])) (RL (0,[(3,1,2),(3,3,4),(1,6,0)])))) (RN (RN (RL (0,[(0,1,4),(3,3,4)])) (RL (0,[(1,1,3)]))) (RL (0,[(3,3,4),(3,5,1),(2,2,6)])))) (RN (RN (RN (RL (1,[(0,1,4),(3,3,4)])) (RL (0,[(3,1,3)]))) (RN (RL (0,[(3,0,1),(0,2,4)])) (RL (1,[(0,3,4),(2,1,2)])))) (RN (RN (RL (3,[(2,2,3)])) (RL (1,[(0,1,4),(2,5,3),(2,2,6)]))) (RL (1,[(1,0,2),(0,5,1)]))))) (RN (RN (RN (RN (RL (4,[(0,2,3)])) (RL (1,[(1,0,3)]))) (RN (RL (0,[(3,3,4),(0,2,4)])) (RL (0,[(3,0,2),(0,5,1),(2,3,6)])))) (RN (RN (RL (1,[(2,1,3),(3,5,2)])) (RL (5,[(0,1,3)]))) (RL (1,[(3,0,3),(3,5,2),(2,1,6)])))) (RN (RN (RN (RL (0,[(1,0,3),(3,5,4)])) (RL (1,[(0,1,4),(0,2,3),(1,5,6)]))) (RN (RL (0,[(0,3,4),(3,5,1),(3,3,4)])) (RL (0,[(0,1,2),(1,1,2),(3,3,4)])))) (RN (RN (RL (1,[(3,2,3),(3,5,4)])) (RL (0,[(0,1,2),(3,0,4)]))) (RL (1,[(2,2,3),(3,5,1),(1,0,5)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(1,0,3),(0,5,4),(2,2,6)]))) (RN (RL (0,[(2,1,3),(3,0,1)])) (RL (0,[(3,1,2),(1,5,3)])))) (RN (RN (RL (0,[(2,1,3),(3,1,3)])) (RL (0,[(1,1,3),(0,5,2)]))) (RL (1,[(0,2,4),(1,5,3),(0,1,6)])))) (RN (RN (RN (RL (4,[(0,2,3),(3,4,1)])) (RL (1,[(2,1,3),(3,5,0)]))) (RN (RL (1,[(3,3,4),(3,5,1)])) (RL (1,[(0,1,2),(0,3,4),(2,5,6)])))) (RN (RN (RL (0,[(0,1,2),(3,3,5),(1,0,6),(1,1,2)])) (RL (1,[(2,1,2)]))) (RL (0,[(3,0,4),(3,5,2)]))))) (RN (RN (RN (RN (RL (4,[(3,0,2)])) (RL (3,[(1,2,3),(0,4,1)]))) (RN (RL (1,[(3,3,4)])) (RL (0,[(0,1,2),(0,4,5)])))) (RN (RN (RL (0,[(0,1,4)])) (RL (1,[(2,1,3),(1,5,2),(1,0,5)]))) (RL (1,[(3,0,4)])))) (RN (RN (RN (RL (0,[(3,0,3),(3,0,4)])) (RL (0,[(3,0,4),(0,5,1),(2,2,6)]))) (RL (0,[(3,0,1),(3,5,3),(2,2,3)]))) (RN (RN (RL (1,[(2,2,3),(0,5,1)])) (RL (0,[(0,1,2),(1,0,3)]))) (RL (1,[(2,2,3),(3,5,1),(2,0,5)]))))))))))
def stop_t : Tabs := (442,85,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (5,1)) (RL (13,30))) (RL (46,42))) (RN (RN (RL (40,56)) (RL (27,11))) (RL (44,8)))) (RN (RN (RN (RL (26,10)) (RL (13,11))) (RL (40,10))) (RN (RL (26,8)) (RL (62,31))))) (RN (RN (RN (RN (RL (22,20)) (RL (26,16))) (RL (52,48))) (RN (RN (RL (26,30)) (RL (9,17))) (RL (9,15)))) (RN (RN (RN (RL (9,11)) (RL (58,43))) (RL (13,12))) (RN (RL (13,15)) (RL (22,2)))))) (RN (RN (RN (RN (RN (RL (36,4)) (RL (23,7))) (RL (13,29))) (RN (RN (RL (40,8)) (RL (52,56))) (RL (9,25)))) (RN (RN (RN (RL (26,18)) (RL (5,17))) (RL (23,31))) (RN (RL (9,33)) (RL (41,56))))) (RN (RN (RN (RN (RL (9,1)) (RL (27,19))) (RL (58,42))) (RN (RL (40,32)) (RL (52,21)))) (RN (RN (RN (RL (38,7)) (RL (26,28))) (RL (22,4))) (RN (RL (26,25)) (RL (54,50))))))) (RN (RN (RN (RN (RN (RN (RL (5,4)) (RL (27,25))) (RL (22,18))) (RN (RN (RL (52,20)) (RL (53,49))) (RL (36,6)))) (RN (RN (RN (RL (40,42)) (RL (13,25))) (RL (5,6))) (RN (RL (46,14)) (RL (62,50))))) (RN (RN (RN (RN (RL (5,21)) (RL (26,2))) (RL (36,20))) (RN (RL (38,6)) (RL (13,1)))) (RN (RN (RN (RL (9,8)) (RL (60,57))) (RL (13,7))) (RN (RL (58,56)) (RL (41,42)))))) (RN (RN (RN (RN (RN (RL (38,34)) (RL (23,21))) (RL (38,42))) (RN (RN (RL (26,24)) (RL (26,14))) (RL (5,3)))) (RN (RN (RN (RL (22,6)) (RL (27,31))) (RL (58,50))) (RN (RL (62,30)) (RL (22,21))))) (RN (RN (RN (RN (RL (22,30)) (RL (58,57))) (RL (36,32))) (RN (RL (26,11)) (RL (60,56)))) (RN (RN (RN (RL (5,7)) (RL (39,7))) (RL (46,34))) (RN (RL (22,7)) (RL (9,24)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D4 : BTree StP := BL []
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := levelEmpty
noncomputable def stop_G5x0:=[([w71,w10,w2,w0,w9,w5],[2,3,5,10,30,14,7,1,4,13,25,11,27,15,104,91]),([w10,w153,w2,w6,w0,w5],[13,3,2,8,5,14,25,7,27,10,32,15,28,1,4,91]),([w146,w2,w6,w0,w9,w5],[3,14,1,46,5,10,30,2,27,24,15,25,4,91,93])]
noncomputable def stop_D5:=(BL stop_G5x0)
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LL stop_B stop_W stop_I4 stop_C5x0)
noncomputable def stop_G6x0:=[([w2,w3,w0,w46,w131,w1,w5],[5,2,1,3,8,81,4,18,88,91,60,32,15,97,87]),([w2,w6,w0,w1,w9,w5,w210],[14,11,1,23,4,20,10,13,28,91,24,2,57,79,25,93,90]),([w2,w6,w0,w1,w9,w5,w211],[14,21,7,1,28,5,10,16,30,23,32,57,47,4,97,90,92]),([w69,w2,w6,w0,w1,w9,w5],[2,13,5,3,1,11,29,30,14,10,21,8,26,24,15,25,36,4,16,27,88,90,97]),([w2,w3,w0,w393,w1,w4,w5],[13,14,9,3,5,1,12,2,18,98,24,15,41,40,92,94,106,100]),([w2,w3,w0,w400,w1,w4,w5],[13,14,6,17,5,3,2,7,4,21,15,41,98,94,101,86]),([w262,w121,w2,w3,w0,w1,w5],[2,7,18,88,11,19,14,3,13,5,8,20,15,86,90,87,96]),([w121,w2,w331,w3,w0,w1,w5],[2,7,18,88,8,19,14,11,3,20,16,15,5,96,90,87,86])]
noncomputable def stop_G6x1:=[([w286,w2,w3,w0,w1,w4,w5],[2,10,9,3,1,11,16,18,14,12,92,94,24,15,25,36,4,27,106,89,97]),([w150,w2,w6,w0,w1,w9,w5],[3,14,11,13,5,16,28,2,20,21,24,10,15,25,58,19,91,88]),([w24,w10,w14,w2,w0,w4,w5],[2,3,13,8,20,25,7,1,18,14,12,5,10,27,66,32,15,4,87,98]),([w36,w125,w2,w0,w1,w4,w5],[11,22,2,1,9,4,68,91,88,96,31,24,15,86,97]),([w2,w3,w0,w1,w418,w4,w5],[2,10,9,3,1,16,33,11,18,12,14,24,15,25,27,94,97,106,105])]
noncomputable def stop_G6x2:=[([w2,w6,w0,w199,w1,w9,w5],[14,3,8,7,5,10,16,19,2,97,32,15,21,47,28,88]),([w23,w60,w2,w6,w0,w1,w5],[11,2,16,10,47,14,25,8,19,93,3,65,4,23,490,126]),([w26,w60,w2,w6,w0,w1,w5],[1,2,13,47,21,10,3,25,16,93,91,65,15,4,90,163]),([w27,w31,w2,w0,w1,w9,w5],[2,22,1,11,5,9,4,3,12,29,31,13,6,18,14,15,36,27,91,104,86,94]),([w2,w6,w0,w190,w1,w9,w5],[14,3,11,5,10,16,2,19,7,21,97,32,15,47,28,8,88]),([w2,w6,w0,w78,w1,w9,w5],[2,3,1,33,5,10,30,16,14,19,24,15,25,11]),([w2,w6,w0,w76,w1,w9,w5],[2,3,23,8,5,10,16,14,20,24,15,25,28,1,21,49,88,91,90,93]),([w57,w125,w2,w3,w0,w1,w5],[37,11,18,20,2,1,9,67,91,24,31,15,4,22,96,86,97])]
noncomputable def stop_G6x3:=[([w2,w6,w189,w0,w1,w9,w5],[14,3,11,20,10,16,2,19,21,97,24,15,25,30,8,88,91,0]),([w27,w10,w2,w0,w4,w9,w5],[2,22,20,9,7,1,11,4,3,31,13,27,24,29,15,12,18,98,86,0]),([w2,w179,w0,w1,w4,w9,w5],[14,3,1,9,20,29,4,12,2,5,22,98,24,15,13,18,94,90,86]),([w10,w31,w2,w3,w0,w9,w5],[2,3,7,1,11,4,9,22,5,27,8,6,18,31,35,15,91,104,86,0]),([w23,w26,w2,w6,w0,w1,w9],[14,3,4,5,10,20,2,16,19,91,93,49,24,25,36,48])]
noncomputable def stop_G6x4:=[([w124,w2,w337,w0,w1,w4,w5],[2,52,7,3,88,16,19,10,24,9,15,12,53,87,178,89,86]),([w253,w2,w3,w0,w1,w4,w5],[2,29,9,3,1,11,5,33,18,12,90,86,14,24,15,10,27,94,100]),([w228,w2,w3,w0,w1,w4,w5],[2,29,6,3,1,11,5,4,17,22,14,15,36,27,94,92,106,89]),([w2,w6,w0,w1,w9,w5,w102],[14,1,11,5,10,30,4,13,7,23,32,47,197,130,91]),([w2,w6,w0,w1,w9,w5,w81],[2,1,8,23,4,5,10,30,16,14,24,19,25,3,526]),([w258,w2,w3,w0,w110,w4,w5],[2,3,10,9,43,1,7,11,4,13,18,91,27,8,24,15,25,12,6,94]),([w27,w2,w0,w388,w1,w4,w5],[11,9,14,3,1,10,29,4,13,12,18,98,2,24,15,104,96,86,94]),([w10,w122,w2,w3,w0,w4,w5],[2,3,43,29,9,20,7,1,11,4,22,27,24,15,12,18,86,104]),([w2,w45,w0,w131,w1,w4,w5],[2,1,25,22,66,5,4,91,3,88,60,32,15,87,97]),([w2,w3,w0,w98,w1,w64,w5],[2,10,3,1,7,9,16,18,14,86,24,15,91,4,6,11,90,87,96,89])]
noncomputable def stop_G6x5:=[([w2,w3,w0,w384,w1,w4,w5],[2,1,12,5,22,8,4,91,3,107,31,32,15,106,94,97]),([w10,w31,w14,w2,w3,w0,w5],[2,3,9,7,1,35,10,11,4,18,13,89,27,25,8,5,15,104,91,86]),([w26,w10,w2,w6,w0,w9,w5],[14,8,3,5,10,16,2,20,1,23,54,13,24,15,25,30,4,93,91]),([w10,w2,w3,w0,w110,w4,w5],[2,3,10,43,9,7,1,11,4,13,18,91,27,24,15,25,12,86,98]),([w10,w2,w3,w0,w98,w4,w5],[2,3,10,7,1,43,9,11,4,13,18,89,27,24,15,25,12,98,86])]
noncomputable def stop_G6x6:=[([w24,w281,w2,w3,w0,w4,w5],[22,1,2,12,4,3,7,20,71,107,11,94,31,32,15,98]),([w2,w6,w0,w131,w1,w5],[88,91,3,2,23,1,8,18,19,115,4,10,5,93]),([w2,w13,w0,w198,w1,w9,w5],[45,10,3,29,2,26,1,11,5,4,15,91,8,36,16,104]),([w60,w2,w6,w13,w0,w1,w5],[2,3,10,25,29,11,28,1,14,47,16,65,15,8,91,4,88,104,90]),([w10,w2,w6,w13,w0,w9,w5],[2,3,5,10,29,14,20,43,28,7,91,27,24,8,15,1,25,4,0]),([w2,w6,w0,w1,w9,w5,w82],[2,1,11,23,4,5,10,16,26,24,14,57,20,25,28,36,3,88,90,97]),([w146,w2,w6,w3,w0,w4,w5],[3,14,1,10,6,17,2,13,4,98,27,86,15,5,87,9,93,89,492,0]),([w31,w2,w3,w370,w0,w1,w5],[5,2,3,1,6,35,17,4,91,22,31,15,94,92,86]),([w2,w6,w0,w1,w444,w5],[93,91,1,16,3,2,11,4,88,13,491,8,19,44,97]),([w60,w2,w6,w0,w1,w5,w41],[2,8,13,47,16,14,3,25,11,10,28,93,65,15,4,19])]
noncomputable def stop_G6x7:=[([w2,w345,w3,w0,w1,w4,w5],[2,12,13,7,21,3,8,37,14,107,32,15,41,97,101,86]),([w153,w2,w6,w0,w1,w5],[88,1,3,13,7,91,4,495,10,16,18,19,5,23,0]),([w2,w3,w0,w1,w4,w443,w5],[2,29,9,3,1,11,5,4,22,12,14,24,15,36,27,90,18,94,105]),([w2,w6,w0,w79,w1,w9,w5],[2,3,1,28,33,5,10,16,20,14,24,15,25,8,88,90,97]),([w10,w2,w91,w6,w0,w9,w5],[3,14,7,34,28,1,43,88,27,8,32,5,42,10,15,58,47,4,104,0]),([w103,w60,w2,w0,w1,w5],[93,91,16,1,3,47,25,2,4,88,14,15,11,8,19,86,90]),([w10,w37,w2,w6,w3,w0,w5],[8,3,2,7,34,1,6,28,9,10,11,88,27,38,24,42,15,5,4,91])]
noncomputable def stop_G6x8:=[([w11,w10,w37,w2,w3,w0,w5],[22,8,7,34,5,9,104,6,4,98,12,11,27,38,60,88,94,91]),([w10,w60,w2,w6,w0,w1,w5],[19,2,13,25,16,3,14,47,10,91,11,65,15,28,1,104]),([w71,w2,w13,w0,w1,w9,w5],[2,3,10,5,29,30,45,26,1,4,16,91,25,15,104,88,0]),([w37,w295,w2,w3,w0,w4,w5],[18,2,5,1,3,9,71,14,87,104,11,42,4,91,96]),([w2,w6,w0,w1,w9,w102],[130,7,1,91,67,14,30,4,10,16,11,2,47,8,197,93,88]),([w68,w2,w6,w0,w1,w9,w5],[2,10,5,3,14,20,13,1,28,8,4,21,11,19,24,15,25,48,46])]
noncomputable def stop_G6x9:=[([w125,w2,w6,w0,w1,w5],[88,7,3,91,1,18,111,19,11,10,4,20,8,23,93]),([w2,w3,w0,w1,w203,w9,w5],[2,3,1,11,5,9,4,35,22,91,31,15,6,18,90,86,97,94]),([w2,w3,w0,w1,w414,w4,w5],[2,29,6,17,3,1,5,11,4,14,15,41,36,27,86,103,106]),([w11,w27,w10,w2,w0,w4,w5],[5,22,2,29,6,17,20,14,7,1,4,98,9,31,25,27,15,89,86]),([w291,w124,w2,w0,w1,w4,w5],[2,52,3,10,12,16,17,14,19,53,87,89,9,47,32,15,86,90,178]),([w71,w10,w2,w3,w0,w4,w5],[2,3,7,1,11,10,6,43,17,4,13,86,5,9,27,15,91,0]),([w10,w2,w90,w3,w0,w4,w5],[2,3,6,7,1,4,11,43,5,17,22,27,31,15,25,89,91,86])]
noncomputable def stop_G6x10:=[([w71,w2,w0,w1,w9,w5],[118,91,1,3,5,30,2,16,10,19,4,527,25,11,23,0]),([w23,w2,w6,w0,w1,w9,w41],[2,11,20,13,14,5,16,8,93,24,10,25]),([w2,w6,w75,w0,w1,w9,w5],[2,3,11,5,10,16,30,14,19,24,15,25,1,21,54,93,91]),([w24,w10,w2,w6,w0,w4,w5],[13,3,8,14,7,1,20,6,17,2,10,27,31,15,25,28,4,87,98]),([w2,w90,w0,w99,w1,w4,w5],[14,6,3,1,5,17,4,22,2,98,104,31,15,87,13,92,91]),([w270,w2,w3,w95,w0,w4,w5],[2,3,46,6,20,17,43,14,1,22,4,7,27,8,15,98,94]),([w10,w2,w3,w95,w0,w4,w5],[2,3,46,43,6,20,17,14,7,1,22,4,27,15,98,86])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BL stop_G6x2)) (BN (BL stop_G6x3) (BN (BL stop_G6x4) (BL stop_G6x5)))) (BN (BN (BL stop_G6x6) (BL stop_G6x7)) (BN (BN (BL stop_G6x8) (BL stop_G6x9)) (BL stop_G6x10))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LL stop_B stop_W stop_I5 stop_C6x2)) (LN (LL stop_B stop_W stop_I5 stop_C6x3) (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LL stop_B stop_W stop_I5 stop_C6x5)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x6) (LL stop_B stop_W stop_I5 stop_C6x7)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x8) (LL stop_B stop_W stop_I5 stop_C6x9)) (LL stop_B stop_W stop_I5 stop_C6x10))))
noncomputable def stop_G7x0:=[([w2,w6,w3,w0,w1,w115,w4,w5],[2,28,7,8,19,21,10,6,16,14,97,234,12,3,463,88]),([w23,w26,w11,w2,w3,w0,w1,w4],[2,3,4,19,5,6,14,20,17,102,98,95,49,13,87,31,25,36,48,93,86,149]),([w25,w2,w172,w3,w1,w4,w5],[88,91,86,82,2,3,89,20,42,32,15,46,87,97,93]),([w10,w2,w3,w0,w1,w204,w4,w5],[14,16,3,9,1,2,13,12,86,91,99,89,24,15,25,4,94,93,124,107]),([w2,w3,w0,w1,w417,w4,w5],[88,95,2,3,4,13,20,21,7,14,22,32,12,15,89,87]),([w2,w3,w12,w194,w1,w4,w5],[88,87,3,53,5,1,2,89,78,24,9,15,18,98,86]),([w2,w6,w3,w189,w0,w1,w4,w5],[14,3,11,21,10,6,17,2,19,96,13,86,15,20,9,8,88,493,95,91,0]),([w23,w2,w6,w0,w1,w9,w5],[93,7,30,2,5,8,13,14,16,19,4,10,63,33,91,3,24,25,126,23,523,0]),([w26,w2,w6,w0,w1,w9,w5],[93,1,30,14,21,10,23,2,5,13,20,3,44,16,91,24,25,163,4,522,159,0]),([w2,w3,w12,w195,w1,w4,w5],[88,91,5,18,1,99,2,9,8,42,78,97,24,15,86])]
noncomputable def stop_G7x1:=[([w2,w3,w0,w392,w1,w4,w5],[91,99,5,18,446,4,9,1,94,22,90,2,445,96]),([w266,w2,w3,w0,w1,w4,w5],[87,98,13,80,4,5,17,14,51,1,3,97,86,106,103]),([w2,w3,w0,w46,w196,w1,w4],[87,13,5,3,2,1,11,37,432,8,7,88,402,217,96,91]),([w2,w3,w0,w389,w1,w4,w5],[88,91,5,1,99,3,2,9,42,97,24,15,4,86,106,94]),([w2,w3,w0,w390,w1,w4,w5],[88,87,3,98,9,1,5,2,89,42,24,15]),([w2,w3,w0,w46,w1,w4,w55],[87,41,9,2,1,11,5,37,434,8,96,433,88,4,97,7,93]),([w10,w14,w2,w3,w13,w0,w4,w5],[2,3,10,9,29,7,8,1,18,11,4,89,91,27,5,6,43,24,15,25,26,12,100,145,86,0]),([w121,w2,w3,w0,w1,w5],[86,87,20,5,89,3,90,88,96,100,0]),([w250,w2,w3,w0,w1,w4,w5],[95,91,5,22,2,357,1,87,39,3,17,4,92,96,86,356])]
noncomputable def stop_G7x2:=[([w255,w2,w3,w0,w1,w4,w5],[88,87,1,10,3,2,5,91,9,42,24,15,4,86,106]),([w2,w3,w0,w46,w1,w4,w5,w456],[2,5,1,8,13,9,18,4,87,91,435,10,86,88,97]),([w2,w6,w3,w0,w1,w4,w5,w55],[2,1,23,10,6,17,37,7,93,98,222,86,5,87,112,95]),([w22,w2,w3,w187,w1,w4,w5],[87,86,11,16,76,9,385,17,3,5,89,4,92,98,99,97]),([w287,w2,w3,w0,w1,w4,w5],[87,91,18,5,4,9,307,1,22,89,2,92,96,306]),([w288,w2,w3,w0,w1,w4,w5],[95,91,18,2,20,16,12,4,327,1,44,22,96,92,94,100,326])]
noncomputable def stop_G7x3:=[([w154,w2,w3,w0,w1,w4,w5],[86,97,5,11,34,2,18,89,200,96,118,36]),([w2,w3,w0,w1,w435,w4,w5],[86,91,2,11,4,20,1,12,3,411,95,46,96,97,92,99]),([w2,w3,w0,w399,w1,w4,w5],[87,91,5,1,17,3,13,4,375,86,2,41,373,374,96]),([w2,w3,w0,w1,w434,w4,w5],[86,91,5,87,14,3,9,1,405,95,4,92,96]),([w2,w3,w0,w401,w1,w4,w5],[104,87,3,1,2,5,16,89,18,9,397,106]),([w2,w6,w3,w0,w1,w4,w5,w102],[14,11,1,7,10,17,6,4,13,91,86,180,5,12,99,23,199,0]),([w2,w6,w3,w0,w1,w4,w5,w81],[2,1,8,23,19,10,6,17,16,14,4,86,99,5,9,3,515,0]),([w2,w6,w3,w0,w1,w4,w5,w56],[2,1,23,126,7,6,10,17,91,102,510,12,4,96]),([w27,w31,w2,w3,w0,w1,w4,w5],[3,29,35,86,87,89,109,97,15,36,164,108,96,94,0])]
noncomputable def stop_G7x4:=[([w2,w45,w3,w12,w0,w1,w4,w5],[2,3,20,88,1,17,87,91,111,64,98,18,4,86]),([w24,w2,w3,w12,w0,w1,w4,w5],[2,3,1,17,88,91,4,87,107,31,64,15,18,86,90,96,169,0])]
noncomputable def stop_G7x5:=[([w11,w2,w3,w0,w1,w4,w5,w55],[2,1,23,5,6,17,37,7,93,98,223,86,10,87,112,95]),([w10,w37,w2,w3,w0,w4,w5],[87,13,5,18,124,34,7,1,3,407,43,104,89,27,41,4,88,0]),([w23,w26,w2,w6,w3,w0,w1,w4],[2,3,4,19,16,51,14,13,6,95,87,91,93,49,10,17,36,48,86,149,102,0]),([w31,w14,w2,w3,w13,w0,w1,w5],[18,2,9,35,10,26,1,45,29,12,16,4,94,91,25,5,15,86,104,90,0]),([w14,w2,w3,w75,w0,w1,w4,w5],[2,3,11,21,10,9,16,14,12,19,18,86,87,5,6,24,15,25,1,54,152,89,93,91])]
noncomputable def stop_G7x6:=[([w2,w3,w0,w1,w4,w206,w55],[87,9,2,1,5,11,16,63,7,3,438,88,437,96,112,100]),([w27,w2,w0,w1,w4,w9,w5],[108,19,9,1,7,22,164,5,12,30,18,459,34,4,39,96,86,13,11,23,91,87,0]),([w27,w2,w13,w0,w1,w4,w9,w5],[2,22,9,29,5,11,1,26,4,7,133,13,3,45,24,36,86,98,92,0]),([w68,w2,w3,w0,w1,w4,w9,w5],[2,3,1,8,5,12,4,9,26,20,14,21,11,95,19,31,24,86,15,13,48,6,18,141,94,0]),([w11,w2,w3,w0,w1,w4,w5,w81],[2,1,8,19,4,23,6,5,17,14,30,86,13,9,99,31,25,3,488,94,89]),([w31,w2,w3,w0,w99,w1,w4,w5],[3,29,35,86,87,89,104,109,15,36,97,118,94,0]),([w27,w2,w3,w0,w1,w4,w438,w5],[11,22,2,1,29,4,9,98,12,96,5,264,24,15,18,164,87,90,97,86]),([w10,w31,w2,w3,w0,w4,w5],[87,86,13,5,89,43,3,35,268,91,0])]
noncomputable def stop_G7x7:=[([w2,w3,w0,w1,w4,w9,w5,w82],[2,1,11,23,4,9,5,26,30,39,86,31,14,24,57,13,36,12,6,95,3,144,90,92,0]),([w23,w14,w2,w3,w0,w1,w4,w41],[2,11,13,9,14,16,12,8,93,18,86,6,10,24,25,87,95,146,102]),([w24,w14,w2,w0,w1,w4,w5],[107,1,2,7,19,16,18,10,66,25,88,4,473,5,87,30,23,97,96,0]),([w69,w2,w6,w3,w0,w1,w4,w5],[2,3,1,11,10,6,17,16,14,88,86,21,8,26,15,5,9,36,4,27,97,99,90,94,96,143,89,0]),([w69,w11,w2,w3,w0,w1,w4,w5],[2,3,1,11,6,5,4,17,22,35,94,21,8,26,13,9,31,14,15,20,25,36,27,90,92,96,86,143,89,0]),([w2,w45,w3,w0,w1,w4,w5,w454],[14,12,8,1,20,22,6,37,87,98,335,28,86,96,88])]
noncomputable def stop_G7x8:=[([w22,w57,w2,w3,w0,w1,w4,w5],[7,3,2,11,12,16,86,99,8,111,89,4,5,32,15,47,97,206,142]),([w57,w2,w45,w3,w0,w1,w4,w5],[11,18,14,4,22,111,8,12,98,20,32,1,97,113,86,96]),([w57,w2,w18,w3,w0,w1,w4,w5],[18,2,33,26,12,1,16,89,94,21,423,32,15,11,153,97,96,111,181]),([w122,w2,w3,w13,w0,w1,w4,w5],[5,9,2,3,29,1,35,11,4,26,7,18,45,15,36,104,86,127,0]),([w14,w2,w3,w13,w0,w1,w64,w5],[2,3,10,35,29,11,1,26,9,14,12,86,5,6,15,16,8,36,4,91,94,90,88,104]),([w272,w2,w3,w0,w4,w5],[86,87,13,102,6,89,3,310,9,103])]
noncomputable def stop_G7x9:=[([w84,w2,w6,w3,w0,w1,w4,w5],[3,14,11,21,10,6,17,16,2,26,33,96,189,15,5,48,87,86,91,172]),([w150,w2,w6,w3,w0,w1,w4,w5],[3,14,11,28,21,10,6,17,16,2,97,88,15,5,9,58,19,91,498,86,0]),([w44,w2,w6,w3,w0,w1,w4,w5],[3,2,11,28,21,10,6,17,16,14,97,462,9,58,19,86,87,91]),([w2,w92,w3,w12,w0,w4,w5],[88,87,10,8,2,18,5,1,91,9,42,24,15,4,86,140]),([w31,w14,w2,w3,w0,w1,w5],[118,91,18,1,35,2,39,16,10,19,11,4,23,86,478,25,5,90,94,93,0]),([w31,w2,w90,w3,w0,w1,w4,w5],[34,11,18,35,5,91,232,22,4,231,97,6,1,118,87]),([w37,w2,w8,w3,w0,w1,w4,w5],[2,22,9,13,1,88,98,87,91,10,24,15,40,86,150,137,0]),([w31,w2,w3,w13,w0,w1,w9,w5],[2,18,5,35,9,1,26,11,4,45,12,86,6,31,15,20,36,91,104,90,118,94,0]),([w2,w3,w75,w0,w1,w4,w9,w5],[2,3,11,21,5,9,14,20,12,19,22,86,87,31,24,15,13,1,54,6,18,152,93,104,89,0])]
noncomputable def stop_G7x10:=[([w28,w2,w3,w0,w46,w1,w4,w5],[1,2,217,98,3,88,10,87,62,24,55,4,96,123,138,86]),([w11,w2,w3,w0,w111,w1,w4,w5],[22,14,8,21,7,19,6,5,17,2,33,96,16,9,60,15,47,89,179,203,94,92,0]),([w2,w3,w12,w1,w115,w4,w5],[107,87,10,89,1,22,74,84,56,234,21,3,34,86,88]),([w29,w2,w45,w3,w0,w1,w4,w5],[1,211,91,3,4,111,87,17,59,88,97,86]),([w29,w24,w2,w3,w0,w1,w4,w5],[21,2,4,17,3,88,91,1,87,107,31,59,15,93,169,96,90,86]),([w11,w2,w3,w0,w1,w4,w5,w134],[14,4,11,22,1,6,20,17,98,13,9,31,2,15,25,8,86,95,92,96,177,87,90]),([w124,w2,w0,w1,w4,w5],[87,86,13,14,9,12,89,88,178,100,92,99,0]),([w36,w2,w3,w0,w46,w1,w4,w5],[22,2,1,8,5,9,4,115,96,97,91,24,88,87,86,95]),([w11,w2,w3,w0,w1,w4,w5,w135],[2,1,23,26,21,5,6,93,4,104,98,10,60,28,87,90]),([w11,w2,w3,w0,w78,w1,w4,w5],[2,3,1,33,6,5,17,8,14,20,22,19,13,89,94,9,31,15,25,11,86,148]),([w11,w2,w3,w0,w76,w1,w4,w5],[2,3,23,8,21,5,6,17,22,14,86,13,100,9,31,15,20,25,1,49,93,98,151,94,89,90])]
noncomputable def stop_G7x11:=[([w37,w2,w92,w3,w0,w4,w5],[88,87,1,91,5,18,34,42,2,24,9,15,4,140]),([w14,w2,w3,w0,w1,w4,w5,w82],[2,1,11,26,10,9,16,4,23,86,95,5,6,14,24,57,25,36,12,28,3,90,144,99,94,92,97]),([w14,w2,w3,w0,w1,w4,w5,w136],[2,1,11,18,9,13,4,10,91,102,87,17,95,24,55,46,8,97,174,90]),([w14,w2,w3,w0,w1,w4,w5,w137],[2,1,23,12,13,4,10,102,91,107,87,6,32,57,16,86,167,90]),([w2,w3,w0,w1,w437,w4,w5],[86,91,5,87,14,3,9,1,391,95,4,92,96]),([w37,w2,w329,w3,w0,w1,w4,w5],[5,14,3,7,9,13,87,18,16,34,91,410,41,37,86,89,88]),([w2,w18,w3,w0,w1,w4,w5,w208],[2,1,6,39,22,21,5,98,4,93,60,15,104,20,94,96,90,86]),([w27,w2,w3,w0,w1,w4,w64,w5],[45,3,35,29,86,87,89,133,2,36,108,96,94,0]),([w24,w2,w3,w0,w1,w4,w5,w447],[12,1,20,4,98,22,87,6,295,107,44,96,86])]
noncomputable def stop_G7x12:=[([w10,w2,w3,w13,w0,w4,w9,w5],[2,3,5,9,7,43,1,11,4,26,104,27,31,8,24,15,13,12,6,18,86,145,0]),([w11,w84,w2,w3,w0,w1,w4,w5],[3,14,11,21,17,26,6,5,2,20,33,98,13,9,31,15,25,48,87,89,172,86,92]),([w29,w2,w92,w3,w0,w4,w5],[93,91,5,87,1,3,21,88,42,2,77,15,4,97,140,95]),([w28,w37,w2,w3,w0,w1,w4,w5],[21,2,9,10,3,1,88,96,104,87,62,4,86,93,138,98]),([w23,w2,w3,w0,w1,w4,w9,w41],[2,11,20,9,14,5,12,8,93,3,7,31,24,86,13,6,146,100,95,0]),([w2,w3,w0,w79,w1,w4,w9,w5],[2,3,1,33,9,26,5,30,12,39,14,94,31,24,15,13,8,6,90,89,92,147,86,0])]
noncomputable def stop_G7x13:=[([w37,w2,w3,w0,w1,w4,w5,w453],[5,14,1,13,9,18,87,91,4,409,44,10,86,97,88]),([w26,w11,w10,w2,w3,w0,w4,w5],[14,8,3,1,23,5,6,4,17,22,2,20,54,51,13,9,31,15,25,94,95,93,98,139,86]),([w10,w14,w2,w3,w0,w20,w4,w5],[3,2,43,34,46,12,10,18,14,91,89,102,27,5,87,6,8,32,15,47,58,4,28,192,194,104,0]),([w24,w2,w3,w129,w0,w1,w4,w5],[2,12,22,7,20,6,4,3,98,87,34,296,107,86,89])]
noncomputable def stop_G7x14:=[([w294,w2,w3,w0,w1,w4,w5],[86,87,14,13,88,89,2,20,100,32,15,99]),([w2,w6,w3,w0,w190,w1,w4,w5],[14,3,11,21,7,10,6,17,16,19,2,97,86,15,5,12,8,99,494,0]),([w26,w10,w2,w6,w3,w0,w4,w5],[14,8,3,1,23,10,6,16,17,2,95,13,54,51,86,15,5,9,4,93,91,99,139,0]),([w2,w6,w3,w0,w78,w1,w4,w5],[2,3,1,8,10,6,17,16,33,14,19,99,89,15,5,9,11,86,148,94,0]),([w2,w6,w3,w0,w76,w1,w4,w5],[2,3,23,8,21,10,6,17,16,14,86,99,15,5,9,1,49,93,151,90,91,0])]
noncomputable def stop_G7x15:=[([w2,w8,w3,w0,w46,w1,w4,w5],[2,3,11,9,13,1,8,22,7,18,115,40,100,10,24,15,4,89,20,25,27,173,150,158,97]),([w2,w6,w3,w0,w111,w1,w4,w5],[2,28,7,8,19,21,6,16,14,33,96,193,15,5,88,3,179,376,97]),([w2,w6,w3,w0,w199,w1,w4,w5],[14,3,8,7,21,28,10,6,17,2,19,96,42,15,5,12,500,489,100,89,92,0]),([w2,w3,w0,w110,w1,w4,w5],[108,35,19,18,2,1,7,39,10,29,470,45,133,4,481,12,23,91,101,86,94,0]),([w2,w3,w13,w0,w110,w1,w4,w5],[2,10,9,3,29,35,11,45,26,1,4,7,15,91,36,18,100,103,0]),([w252,w2,w3,w0,w1,w4,w5],[93,91,5,18,87,1,21,98,42,64,15,41,4,103,106]),([w2,w3,w0,w98,w1,w4,w5],[91,18,2,16,4,10,9,1,11,216,12,92,22,19,23,86,218,25,39,96,94,101,0]),([w27,w2,w3,w0,w98,w1,w4,w5],[4,11,22,9,96,216,18,108,12,13,1,218,98,90,89,94]),([w2,w3,w13,w0,w98,w1,w4,w5],[2,10,3,9,1,29,45,26,12,18,108,16,4,91,94,24,15,25,127,86,98,0])]
noncomputable def stop_G7x16:=[([w31,w2,w3,w0,w1,w9,w5],[118,7,1,19,18,109,5,35,12,39,30,458,4,86,6,23,97,0]),([w122,w2,w3,w0,w1,w4,w5],[109,3,108,7,1,35,5,19,18,39,29,457,30,4,23,101,86,0]),([w68,w14,w2,w3,w0,w1,w4,w5],[14,3,1,8,10,9,13,2,12,18,16,95,100,21,11,19,5,6,24,15,25,48,4,26,86,141,94]),([w36,w14,w2,w0,w1,w4,w5],[88,91,22,19,23,5,1,115,11,10,4,86,20,24,9,8,93,96,89,0]),([w14,w2,w3,w0,w1,w4,w56],[130,117,91,10,1,16,11,8,86,87,6,32,97,102,209]),([w2,w3,w0,w382,w1,w4,w5],[86,87,8,7,2,88,1,20,10,4,281]),([w285,w2,w3,w0,w1,w4,w5],[95,91,18,2,20,4,12,351,1,11,22,96,46,92,97,100,361])]
noncomputable def stop_G7x17:=[([w2,w6,w3,w0,w1,w4,w5,w134],[14,11,1,22,13,6,17,4,10,8,96,86,2,15,20,9,99,220,177,90,95,98]),([w2,w6,w3,w0,w1,w4,w5,w135],[2,1,23,21,26,10,6,93,104,28,98,42,5,4,87,90]),([w2,w6,w3,w0,w1,w4,w5,w210],[14,63,11,1,23,28,10,17,91,502,20,9,86,96,92,101,90,0]),([w2,w6,w3,w0,w1,w4,w5,w211],[14,44,1,7,28,10,6,17,4,96,86,42,57,5,12,92,87,497,90,91,0]),([w14,w2,w45,w0,w1,w4,w5],[88,91,18,16,1,66,23,111,8,10,19,30,22,4,5,87,32,25,96,0]),([w275,w2,w3,w0,w1,w4,w5],[88,91,86,1,20,2,3,97,42,32,15,46,89,106,100,94]),([w293,w2,w3,w0,w1,w4,w5],[95,91,18,2,20,16,12,4,285,1,8,22,96,92,100,94,283])]
noncomputable def stop_G7x18:=[([w14,w2,w3,w0,w79,w1,w4,w5],[2,3,1,10,9,16,33,26,12,18,14,94,5,89,6,24,15,25,8,92,90,86,147,100,91,0])]
noncomputable def stop_G7x19:=[([w263,w2,w3,w0,w1,w4,w5],[86,87,14,88,89,16,2,5,100,24,15,99]),([w37,w2,w6,w3,w0,w1,w5],[88,91,1,6,7,3,2,17,10,19,4,408,9,5,23,96,0]),([w2,w62,w6,w0,w1,w9,w5],[88,91,1,23,2,3,8,10,16,19,28,4,111,20,5,25,93,0]),([w11,w57,w2,w3,w0,w1,w5],[98,156,7,3,6,1,67,4,111,17,18,19,9,86,11,20,8,23,97,89,0]),([w2,w3,w360,w0,w4,w5],[86,88,13,87,3,89,5,2,24,15,103]),([w27,w10,w2,w3,w0,w4,w5],[87,86,6,9,89,43,3,29,269,98,0]),([w2,w6,w0,w1,w9,w5,w41],[93,7,8,2,20,5,10,3,4,28,16,524,63,33,13,91,25,19,88,0]),([w2,w6,w3,w75,w0,w1,w4,w5],[2,3,11,21,10,6,17,16,14,19,86,87,15,5,9,1,54,152,89,93,91,0]),([w276,w2,w3,w0,w1,w4,w5],[86,91,93,2,6,3,1,89,42,15,46,102,94,106,95]),([w2,w3,w0,w1,w203,w4,w5],[86,91,5,87,3,35,258,89,92,96,94,0]),([w24,w10,w2,w3,w0,w4,w5],[87,12,22,6,4,7,250,1,3,246,43,107,89,88,27,34,38,0])]
noncomputable def stop_G7x20:=[([w71,w2,w3,w0,w1,w4,w5],[91,4,2,3,16,6,10,1,17,11,7,518,19,96,86,5,9,14,23,100,101,517,0]),([w28,w2,w3,w0,w77,w4,w5],[88,87,1,98,12,3,21,72,32,2,55,4,96,90,93,102]),([w11,w27,w2,w0,w1,w4,w5],[133,98,22,4,29,20,2,6,5,1,17,19,86,9,25,30,14,7,23,94,460,0]),([w68,w11,w2,w3,w0,w1,w4,w5],[2,3,1,8,6,5,4,51,26,14,20,17,95,21,11,19,86,13,9,31,15,25,48,141,94]),([w2,w348,w3,w13,w0,w1,w4,w5],[14,6,3,10,26,1,17,16,2,109,98,88,8,35,4,86,94,103,100,104]),([w2,w90,w3,w13,w0,w1,w4,w5],[2,6,3,5,26,1,17,4,45,98,20,35,109,94,31,15,25,86,91,0]),([w225,w2,w3,w0,w1,w4,w5],[95,98,4,22,9,6,68,2,353,11,7,18,5,1,37,97,352,90]),([w260,w2,w3,w0,w1,w4,w5],[88,98,86,7,1,9,2,60,24,55,3,89,106,100,94]),([w244,w2,w3,w0,w1,w4,w5],[102,98,4,12,87,13,3,1,32,15,41,38,89,106,86,91])]
noncomputable def stop_G7x21:=[([w11,w2,w3,w0,w1,w4,w55],[98,112,6,7,1,17,14,11,223,37,87,86,41,5,8,97,90,221,93]),([w22,w2,w3,w96,w1,w4,w5],[86,98,88,7,9,2,11,3,89,53,24,15,87,90,95]),([w251,w2,w3,w0,w1,w4,w5],[104,87,10,3,4,2,5,88,42,9,1,86,106,91]),([w259,w2,w3,w0,w1,w4,w5],[95,96,4,22,9,8,247,7,34,5,18,97,251,90,94,89])]
noncomputable def stop_G7x22:=[([w2,w3,w95,w0,w1,w4,w5],[109,22,5,19,4,23,29,2,6,1,11,30,17,86,451,452,35,96,101,94,118,0]),([w2,w3,w13,w95,w0,w1,w4,w5],[2,29,6,3,5,1,26,45,35,4,17,11,15,36,98,100,103,0]),([w2,w45,w6,w0,w1,w4,w5],[88,91,3,23,2,1,16,10,8,19,4,111,20,6,17,25,96]),([w24,w2,w6,w0,w1,w4,w5],[88,1,91,16,7,10,3,4,2,169,19,20,17,25,23,96,0])]
noncomputable def stop_G7x23:=[([w218,w2,w3,w0,w1,w4],[86,87,112,14,41,5,11,23,99,393,89]),([w10,w2,w6,w3,w0,w20,w4,w5],[3,2,43,1,46,6,10,28,14,116,91,27,8,87,89,12,58,4,511,102,98,0]),([w217,w2,w3,w0,w1,w4],[86,87,117,13,6,23,99,14,11,12,105,101]),([w14,w2,w3,w0,w1,w4,w5,w81],[2,1,8,19,23,10,9,16,14,12,4,86,99,5,6,24,25,39,3,477,94,89]),([w14,w2,w3,w0,w1,w4,w5,w56],[2,1,23,12,10,4,13,7,102,91,117,86,87,6,32,130,95]),([w11,w2,w3,w75,w0,w1,w4,w5],[2,3,11,21,5,6,17,14,20,19,22,86,87,13,9,31,15,25,1,54,152,89,93,98]),([w25,w2,w3,w188,w1,w4,w5],[87,86,20,11,6,76,13,277,3,12,89,37,88,91,99,96]),([w10,w2,w178,w3,w0,w1,w4,w5],[14,6,3,5,17,2,20,1,86,4,98,89,31,15,94,25,104,93,124,99]),([w36,w25,w2,w3,w0,w1,w4,w5],[11,3,5,115,86,6,89,87,1,88,97,96,95,91])]
noncomputable def stop_G7x24:=[([w103,w2,w6,w0,w1,w9,w5],[88,1,91,3,2,11,16,10,4,21,19,97,93,72,14,15,8,90,0]),([w23,w26,w14,w2,w3,w0,w1,w4],[14,3,4,19,10,9,2,12,16,18,93,91,95,49,87,6,24,25,36,48,86,149,102]),([w71,w2,w3,w13,w0,w1,w4,w5],[2,3,10,6,1,17,29,45,26,16,35,4,99,91,86,5,9,15,103,127,88,0]),([w11,w27,w2,w13,w0,w1,w4,w5],[22,2,5,29,6,17,26,1,45,4,20,35,94,98,9,31,25,15,86,92,0]),([w2,w3,w0,w20,w1,w4,w5,w209],[2,1,30,18,21,12,91,102,4,42,32,55,46,86,94,201,88,90,104,93,97])]
noncomputable def stop_G7x25:=[([w154,w2,w3,w0,w1,w5],[86,13,7,34,5,89,18,200,11,96,118,36,97,100,101]),([w2,w8,w3,w0,w77,w4,w5],[88,87,98,1,12,22,20,31,2,32,15,8,40,96,90]),([w2,w333,w3,w0,w1,w4,w5],[88,95,2,3,91,20,1,12,13,32,15,87,89]),([w2,w8,w3,w192,w1,w4,w5],[88,87,1,89,12,22,10,2,13,20,32,15,91,90,86]),([w2,w6,w3,w0,w1,w4,w102],[91,2,16,1,10,17,4,11,6,19,180,8,96,86,99,14,5,12,88,199,0]),([w68,w2,w6,w3,w0,w1,w4,w5],[2,3,1,8,10,6,14,17,16,95,86,21,11,19,15,5,9,48,4,26,92,90,100,96,97,141,94,0]),([w2,w6,w3,w0,w1,w4,w56],[126,91,1,2,16,10,6,11,8,17,117,12,97,86,102]),([w14,w2,w3,w0,w1,w115,w4,w5],[18,2,7,8,19,13,12,21,107,14,97,6,32,15,16,41,212,100,89,94,90,0]),([w2,w90,w3,w0,w1,w4,w5],[98,4,22,2,6,17,68,11,1,30,232,34,19,23,18,86,14,25,231,97,92,100,89,94,101,0]),([w2,w45,w3,w0,w193,w1,w4],[87,51,12,3,2,1,8,7,4,331,20,88,341,97,211,98]),([w2,w332,w3,w0,w1,w4,w5],[88,87,3,98,1,12,20,31,2,32,15,86,40,106])]
noncomputable def stop_G7x26:=[([w2,w8,w3,w111,w1,w4,w5],[87,96,22,9,1,179,21,79,89,33,18,73,2,4,88,203,86]),([w2,w6,w3,w0,w1,w4,w55],[98,112,6,7,1,17,11,14,222,37,86,99,41,5,8,97,90,93]),([w69,w2,w3,w0,w1,w4,w9,w5],[2,3,1,11,5,9,4,22,12,92,21,8,26,31,14,24,15,20,13,36,27,6,18,90,94,143,86,89,0]),([w2,w3,w0,w78,w1,w4,w9,w5],[2,3,1,33,9,5,8,12,14,20,22,19,31,24,15,13,11,94,89,6,18,148,86,0]),([w2,w3,w0,w76,w1,w4,w9,w5],[2,3,23,8,21,5,9,30,39,14,86,99,31,24,15,13,1,12,49,6,93,104,151,0]),([w2,w179,w3,w0,w1,w4,w5],[86,98,87,29,3,9,259,89,90,97,94,0]),([w2,w353,w3,w0,w1,w4,w5],[86,98,6,2,5,3,1,11,9,37,346,95,97,92,96]),([w2,w343,w3,w0,w1,w4,w5],[87,98,10,1,12,3,21,294,86,14,40,38,107,293,97]),([w2,w351,w3,w0,w1,w4,w5],[86,98,4,87,20,14,3,292,92,25,1,95,97])]
noncomputable def stop_G7x27:=[([w2,w6,w3,w0,w46,w1,w5],[88,91,1,18,23,2,17,10,8,19,436,4,9,5,96,102]),([w14,w2,w3,w0,w78,w1,w4,w5],[2,3,1,8,10,9,16,33,12,14,19,18,89,5,99,6,24,15,25,11,86,148,94]),([w14,w2,w3,w0,w76,w1,w4,w5],[2,3,23,8,21,10,9,16,18,14,86,5,100,6,24,15,25,1,12,49,90,93,91,151,94,89]),([w11,w2,w3,w0,w1,w4,w5,w82],[2,1,11,26,4,6,5,17,30,23,86,95,13,9,31,14,57,25,36,3,144,94,90,92]),([w31,w2,w3,w363,w0,w1,w4,w5],[11,18,2,1,34,35,5,91,118,97,9,31,15,4,86,104,96,109,94,95])]
noncomputable def stop_G7x28:=[([w120,w2,w6,w0,w1,w9,w5],[88,91,1,23,2,3,11,10,16,19,4,115,20,5,47,8,93,0]),([w2,w91,w6,w0,w1,w9,w5],[88,1,91,3,2,7,10,16,19,21,28,4,496,5,47,23,104,93,0]),([w2,w3,w0,w1,w4,w9,w5,w81],[2,1,8,23,4,9,5,19,14,30,12,86,456,13,6,39,99,3,0]),([w26,w10,w2,w3,w0,w4,w9,w5],[14,8,3,1,23,5,12,4,9,22,2,20,93,54,31,24,15,13,6,18,104,86,95,139,0]),([w69,w14,w2,w3,w0,w1,w4,w5],[2,3,1,11,13,9,29,18,10,14,12,86,21,8,26,5,6,24,15,16,25,36,4,27,92,90,94,97,143,99,89,0]),([w10,w2,w3,w0,w1,w205,w4,w5],[14,16,30,3,6,2,51,86,8,1,99,89,15,4,91,93,124,94]),([w2,w3,w13,w0,w198,w1,w4,w5],[2,10,6,3,29,11,1,45,35,26,17,4,15,16,91,8,36,100,103,0]),([w23,w2,w6,w3,w0,w1,w4,w41],[2,8,16,6,14,13,51,11,86,87,93,10,17,95,146,102,0]),([w23,w11,w2,w3,w0,w1,w4,w41],[2,11,20,6,14,5,8,17,102,86,13,87,31,25,19,95,146,93]),([w2,w3,w13,w0,w398,w1,w4,w5],[2,10,3,6,1,17,29,45,26,86,16,4,91,15,8,108,88,94,103,99,127,107])]
noncomputable def stop_G7x29:=[([w2,w3,w0,w1,w426,w4,w5],[87,89,2,22,10,415,18,20,12,1,414,8,7,98]),([w10,w2,w18,w6,w3,w0,w4,w5],[3,2,7,1,43,28,34,6,114,88,27,42,15,48,5,4,91,89,94,124,392,0]),([w10,w2,w91,w6,w3,w0,w4,w5],[3,14,7,34,28,4,10,43,6,88,27,8,42,2,17,15,58,5,12,98,192,194,103,0]),([w60,w2,w6,w0,w1,w5],[88,1,3,16,10,23,8,25,19,90,47,91,4,93,0]),([w10,w2,w6,w0,w1,w9,w5],[114,3,5,30,2,19,16,10,14,34,8,4,159,28,525,11,25,97,88,93,0]),([w23,w26,w2,w3,w0,w1,w4,w9],[14,3,4,19,5,12,2,20,9,93,104,49,31,24,13,36,48,6,86,87,149,89,0]),([w44,w14,w2,w3,w0,w1,w4,w5],[3,2,11,21,16,9,107,14,87,97,6,24,15,13,41,58,19,90,86,91,235]),([w2,w3,w0,w391,w1,w4,w5],[86,87,8,115,7,18,13,40,2,1,24,88]),([w2,w6,w3,w0,w79,w1,w4,w5],[2,3,1,10,6,17,16,33,26,14,94,86,15,5,9,8,88,89,99,147,90,97,0])]
noncomputable def stop_G7x30:=[([w290,w2,w3,w0,w1,w4,w5],[104,87,13,18,4,5,2,88,7,9,1,26,106]),([w11,w2,w13,w0,w99,w1,w4,w5],[45,3,6,29,26,1,2,35,4,11,17,86,13,15,8,5,36,20,104,94,96]),([w2,w3,w182,w0,w1,w4,w56],[126,87,7,2,1,6,3,20,130,31,11,119,86,100,104]),([w11,w37,w2,w3,w0,w1,w5],[104,88,22,6,5,4,7,9,34,17,19,96,12,39,60,23,87,97,0]),([w57,w2,w6,w3,w0,w1,w5],[98,156,7,18,6,19,67,14,1,11,17,4,422,86,10,20,8,23,97]),([w2,w174,w3,w0,w1,w4,w5],[104,87,3,34,2,5,16,89,88,9,106,86]),([w10,w2,w180,w3,w0,w1,w4,w5],[6,39,14,3,13,2,16,86,98,4,89,55,94,1,93,124,99])]
noncomputable def stop_G7x31:=[([w2,w6,w13,w0,w1,w9,w5],[108,3,5,2,1,7,28,30,10,29,159,19,499,34,4,88,11,25,8,23,97,93,0]),([w2,w3,w0,w1,w4,w450],[86,87,117,7,41,1,112,2,24,100]),([w24,w2,w3,w0,w77,w4,w5],[88,87,1,98,12,22,4,31,20,32,2,15,90]),([w254,w2,w3,w0,w1,w4,w5],[107,87,1,22,2,12,4,88,7,10,31,32,15,106,89]),([w2,w335,w3,w0,w1,w4,w5],[98,99,12,4,22,280,20,34,94,18,92,14,97,276]),([w245,w2,w3,w0,w1,w4,w5],[107,87,1,98,12,3,4,88,29,2,32,15,106,86]),([w2,w45,w3,w0,w1,w4,w56],[87,20,2,1,8,6,12,3,7,4,334,37,88,333,97,11,102]),([w243,w2,w3,w0,w1,w4,w5],[95,98,4,9,18,359,87,10,3,2,30,1,86,90,97,358]),([w226,w2,w3,w0,w1,w4,w5],[87,98,4,22,12,302,20,37,18,97,1,89,92,301]),([w227,w2,w3,w0,w1,w4,w5],[95,98,4,22,9,6,68,2,323,23,21,18,5,44,97,92,94,322]),([w242,w2,w3,w0,w1,w4,w5],[107,87,1,98,12,3,4,88,31,2,32,15,106,86]),([w261,w2,w3,w0,w1,w4,w5],[86,98,7,102,2,16,3,1,89,24,15,93,106,94,95])]
noncomputable def stop_G7x32:=[([w2,w3,w0,w1,w4,w448],[86,8,5,14,7,94,99,41,9,444,96,100,443,101,105]),([w2,w3,w0,w1,w4,w102],[86,87,13,14,7,5,11,180,12,100,96,130,101,105]),([w2,w6,w3,w0,w1,w4,w5,w82],[2,1,11,23,26,10,6,17,16,4,86,14,57,5,9,95,36,3,144,90,92,99,0]),([w2,w6,w3,w0,w1,w4,w5,w136],[2,1,11,18,17,13,4,10,91,102,97,86,64,55,9,46,8,174,90,99,93]),([w2,w6,w3,w0,w1,w4,w5,w137],[2,1,23,28,6,13,17,4,10,102,91,57,87,95,12,16,167,90]),([w144,w2,w0,w1,w4,w5],[86,87,13,9,3,89,225,96,92,36,133,97,94]),([w144,w2,w3,w0,w1,w4,w5],[86,98,87,9,3,89,225,97,133,94]),([w2,w3,w0,w1,w4,w449],[86,6,13,8,14,5,94,7,100,12,273,97,272,92,101,96]),([w265,w2,w3,w0,w1,w4,w5],[87,91,34,80,98,12,13,10,1,6,3,4,38,105,106,103]),([w2,w355,w3,w0,w1,w4,w5],[86,98,4,87,20,14,3,369,95,25,1,92,97])]
noncomputable def stop_G7x33:=[([w2,w8,w3,w191,w1,w4,w5],[88,87,3,98,1,12,20,52,2,32,15,8,4,96,90,86]),([w11,w10,w2,w18,w3,w0,w4,w5],[22,2,7,1,43,6,4,5,114,98,46,27,60,15,20,48,26,34,38,94,89,124,88,0]),([w271,w2,w3,w0,w4,w5],[86,87,13,93,89,2,3,5,24,100,274]),([w36,w2,w3,w0,w20,w1,w4,w5],[22,2,56,5,1,6,89,88,98,115,97,94,104,349,86,95]),([w11,w2,w3,w0,w46,w1,w5],[88,98,22,2,4,23,81,1,8,18,39,115,19,17,12,5,87,102,97,0]),([w36,w2,w6,w0,w1,w4,w5],[88,91,3,23,2,1,11,10,19,115,4,96,6,17,9,8,102,86]),([w10,w2,w6,w3,w13,w0,w4,w5],[2,3,10,6,29,17,43,7,1,11,4,86,91,27,8,15,5,9,35,26,99,145,0]),([w11,w10,w2,w3,w13,w0,w4,w5],[2,3,5,6,8,7,1,4,17,26,11,13,9,98,27,31,43,15,25,35,89,100,86,145,0]),([w11,w2,w3,w0,w79,w1,w4,w5],[2,3,1,33,6,26,17,5,14,20,94,13,9,31,15,25,8,90,89,92,86,147,96,0]),([w26,w10,w14,w2,w3,w0,w4,w5],[14,8,3,1,23,10,12,16,2,9,18,95,13,54,5,6,24,15,25,4,93,94,91,139,86,99])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BN (BL stop_G7x2) (BL stop_G7x3)) (BL stop_G7x4))) (BN (BN (BN (BL stop_G7x5) (BL stop_G7x6)) (BL stop_G7x7)) (BN (BL stop_G7x8) (BL stop_G7x9)))) (BN (BN (BN (BL stop_G7x10) (BL stop_G7x11)) (BL stop_G7x12)) (BN (BN (BL stop_G7x13) (BN (BL stop_G7x14) (BL stop_G7x15))) (BN (BN (BL stop_G7x16) (BL stop_G7x17)) (BL stop_G7x18))))) (BN (BN (BN (BL stop_G7x19) (BN (BN (BL stop_G7x20) (BL stop_G7x21)) (BL stop_G7x22))) (BN (BL stop_G7x23) (BN (BL stop_G7x24) (BN (BL stop_G7x25) (BL stop_G7x26))))) (BN (BN (BN (BL stop_G7x27) (BL stop_G7x28)) (BL stop_G7x29)) (BN (BL stop_G7x30) (BN (BN (BL stop_G7x31) (BL stop_G7x32)) (BL stop_G7x33))))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x22 : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x23 : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x24 : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x25 : K true stop_T stop_t 6 stop_D6 stop_G7x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x26 : K true stop_T stop_t 6 stop_D6 stop_G7x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x27 : K true stop_T stop_t 6 stop_D6 stop_G7x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x28 : K true stop_T stop_t 6 stop_D6 stop_G7x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x29 : K true stop_T stop_t 6 stop_D6 stop_G7x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x30 : K true stop_T stop_t 6 stop_D6 stop_G7x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x31 : K true stop_T stop_t 6 stop_D6 stop_G7x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x32 : K true stop_T stop_t 6 stop_D6 stop_G7x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x33 : K true stop_T stop_t 6 stop_D6 stop_G7x33 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3)) (LL stop_B stop_W stop_I6 stop_C7x4))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LL stop_B stop_W stop_I6 stop_C7x6)) (LL stop_B stop_W stop_I6 stop_C7x7)) (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LL stop_B stop_W stop_I6 stop_C7x9)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x10) (LL stop_B stop_W stop_I6 stop_C7x11)) (LL stop_B stop_W stop_I6 stop_C7x12)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x13) (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LL stop_B stop_W stop_I6 stop_C7x15))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x16) (LL stop_B stop_W stop_I6 stop_C7x17)) (LL stop_B stop_W stop_I6 stop_C7x18))))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x19) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x20) (LL stop_B stop_W stop_I6 stop_C7x21)) (LL stop_B stop_W stop_I6 stop_C7x22))) (LN (LL stop_B stop_W stop_I6 stop_C7x23) (LN (LL stop_B stop_W stop_I6 stop_C7x24) (LN (LL stop_B stop_W stop_I6 stop_C7x25) (LL stop_B stop_W stop_I6 stop_C7x26))))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x27) (LL stop_B stop_W stop_I6 stop_C7x28)) (LL stop_B stop_W stop_I6 stop_C7x29)) (LN (LL stop_B stop_W stop_I6 stop_C7x30) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x31) (LL stop_B stop_W stop_I6 stop_C7x32)) (LL stop_B stop_W stop_I6 stop_C7x33))))))
noncomputable def stop_G8x0:=[([w74,w2,w3,w12,w0,w1,w4,w5],[87,88,89,17,18,5,16,8,11,7,2,24,15,86,90,95,204,0]),([w2,w3,w12,w0,w1,w65,w5],[86,87,8,14,3,13,12,6,9,7,90,17,38,1,89,0]),([w19,w25,w2,w3,w0,w1,w5],[86,87,3,89,2,16,35,20,90,100,12,1,17,11,88,95,0]),([w25,w2,w3,w12,w0,w1,w4,w5],[86,87,8,90,3,20,89,5,97,11,18,88,95,113,183,0]),([w25,w2,w3,w0,w1,w5,w67],[86,87,7,14,11,38,12,6,1,90,20,17,4,3,99,93,101,95])]
noncomputable def stop_G8x1:=[([w2,w8,w3,w0,w1,w4,w65,w5],[88,95,7,2,22,13,20,8,12,14,89,32,15,1,86,100,90,0]),([w28,w2,w0,w40,w1,w4,w5],[86,87,14,11,21,4,7,5,16,3,10,30,24,1,138,92,95,101]),([w219,w2,w3,w0,w1,w4,w5],[86,87,14,11,92,21,4,10,5,7,449]),([w2,w3,w0,w46,w1,w4,w5],[123,3,10,8,23,87,37,39,1,5,88,91,18,173,19,89,86,129,0]),([w2,w3,w0,w111,w1,w4,w5],[99,17,378,3,8,7,5,21,19,89,2,16,94,9,377,73,193,50,33,18,103,90,0]),([w2,w3,w0,w405,w1,w4,w5],[87,88,10,17,7,14,19,3,42,5,32,15,1,21,99]),([w221,w2,w3,w0,w1,w4,w5],[86,93,90,5,4,2,10,21,7,24,3,12,9,105]),([w2,w3,w96,w0,w1,w4,w5],[86,90,3,89,5,6,8,2,9,88,7,129,0]),([w278,w2,w3,w0,w1,w4,w5],[86,87,7,92,1,2,10,5,11,265,100,49,101,122]),([w2,w3,w0,w380,w1,w4,w5],[86,87,14,11,93,3,10,19,5,7,238,1,100])]
noncomputable def stop_G8x2:=[([w69,w2,w3,w0,w1,w4,w5],[87,86,29,35,3,89,5,143,9,21,26,36,92,94,99,90,0]),([w216,w2,w3,w0,w1,w4,w5],[86,95,5,8,2,4,13,1,7,17,9,37,345,102,18,3,97,92,99,0]),([w222,w2,w3,w0,w1,w4,w5],[86,87,102,13,4,7,6,90,19,12,105,99,88]),([w2,w3,w0,w78,w1,w4,w5],[89,99,22,2,5,6,148,9,18,33,94,13,305,86,0]),([w220,w2,w3,w0,w1,w4,w5],[87,86,20,21,7,13,4,6,44,291,12,102,28,3,92,95,97,0]),([w2,w3,w0,w192,w1,w4,w5],[87,90,10,3,11,33,2,20,6,12,19,100,289,88,120,89,101,0]),([w2,w3,w185,w0,w1,w4,w5],[86,87,8,90,3,6,89,9]),([w2,w3,w0,w76,w1,w4,w5],[86,87,13,3,6,9,21,151,5,95,99,49,105,94,101,103,0]),([w2,w3,w379,w0,w1,w4,w5],[86,90,18,89,5,8,9,2,1,7,17,24,88,105,100,0]),([w279,w2,w3,w0,w1,w4,w5],[86,87,7,90,3,6,13,1,14,12,49,105,100,119,101,88]),([w2,w3,w0,w381,w1,w4,w5],[86,87,102,13,3,7,6,19,312,11,12,1,99,105]),([w2,w3,w0,w409,w1,w4,w5],[87,102,13,3,33,1,2,135,12,6,22,275,38,92,86,0])]
noncomputable def stop_G8x3:=[([w2,w8,w3,w0,w1,w4,w442,w5],[86,111,3,13,8,7,1,89,2,22,12,32,5,21,52,424,96,425,150,115,128]),([w37,w2,w3,w0,w1,w4,w5],[134,1,186,18,5,34,19,87,10,7,137,39,88,4,97,86,70,23,92,0]),([w2,w3,w0,w386,w1,w4,w5],[95,5,22,244,4,8,7,17,34,18,13,2,9,241,1,97,116,100,89,92,0]),([w29,w2,w3,w0,w1,w65,w5],[102,87,13,14,3,7,37,86,90,12,17,1,95,99,88,93,101]),([w2,w3,w0,w402,w1,w4,w5],[88,1,7,19,2,5,13,87,3,17,8,14,4,23,421,10,91,86,92,103]),([w84,w2,w3,w0,w1,w4,w5],[87,86,13,3,89,6,5,9,172,21,48,189,100,94,92,0]),([w2,w3,w0,w194,w1,w4,w5],[87,92,3,11,14,56,29,9,5,19,394,100,38,88,89,101,131,0]),([w2,w3,w0,w195,w1,w4,w5],[87,92,7,19,14,13,9,3,5,100,88,24,38,485,123,0]),([w2,w3,w0,w1,w204,w4,w5],[93,37,2,44,10,3,12,9,16,91,18,14,8,86,270,25,102,19,97,105,101,100,103,94,0]),([w31,w2,w3,w0,w1,w4,w5],[120,5,226,18,34,13,22,86,11,87,7,4,260,1,35,97,92,89,109,0]),([w44,w2,w3,w0,w1,w4,w5],[87,86,13,3,89,6,5,9,235,21,58,107,94,90,103,0])]
noncomputable def stop_G8x4:=[([w2,w18,w3,w12,w0,w1,w4,w5],[87,89,18,5,9,16,399,33,1,17,2,88,398,50,3,103,86,97,95,96,0]),([w2,w3,w359,w0,w1,w4,w5],[88,1,7,3,2,5,13,87,19,17,8,14,4,23,508,10,89,91,92,86]),([w2,w3,w377,w0,w1,w4,w5],[86,90,92,18,89,8,5,24,2,13,1,7,100,95])]
noncomputable def stop_G8x5:=[([w2,w3,w13,w0,w1,w4,w9,w5],[108,3,109,1,23,5,26,9,153,2,19,30,4,86,24,13,8,12,11,6,39,93,99,127,0])]
noncomputable def stop_G8x6:=[([w2,w8,w0,w40,w1,w4,w5],[86,87,13,7,5,16,89,20,100,182,46,50,1,92,0]),([w2,w3,w0,w1,w4,w9,w5,w41],[102,2,20,5,9,11,3,8,14,4,26,12,93,33,87,95,31,24,15,13,6,18,19,104,224,86,0]),([w29,w2,w3,w0,w20,w1,w4,w5],[102,87,13,4,91,3,90,20,21,1,41,97,95,195,88,230,86,0])]
noncomputable def stop_G8x7:=[([w2,w3,w0,w1,w4,w5,w134],[86,95,4,7,6,1,13,8,20,177,9,22,37,220,105,89,0]),([w29,w22,w2,w3,w0,w1,w4,w5],[86,87,11,14,39,5,7,1,16,3,384,17,88,40,102,97,99,92,96,0]),([w2,w3,w0,w1,w4,w5,w135],[86,87,7,14,10,21,6,9,1,26,5,44,406,4,93,105,94,0]),([w2,w18,w0,w1,w4,w5,w66],[87,92,1,7,50,21,28,2,5,9,16,400,10,4,3,88,95]),([w2,w3,w0,w1,w4,w5,w455],[86,88,1,7,6,16,2,30,21,4,14,57,17,3,110,106,105,94,103]),([w23,w2,w6,w3,w0,w1,w4,w5],[14,11,13,17,6,4,19,7,2,16,110,8,467,63,126,89,87,91,40,33,93,466,102,3,41,23,96,86,0]),([w26,w2,w6,w3,w0,w1,w4,w5],[2,1,21,3,23,10,6,16,14,51,44,110,461,13,163,95,91,94,93,450,102,4,38,96,99,86,121,0]),([w29,w2,w6,w3,w0,w1,w4,w5],[102,91,88,1,16,3,90,97,19,59,17,13,11,8,93,86]),([w23,w11,w2,w3,w0,w1,w4,w5],[102,7,2,30,5,8,17,6,33,19,14,40,87,89,112,98,3,13,31,25,23,86,117,154,110,0]),([w26,w11,w2,w3,w0,w1,w4,w5],[102,4,14,5,20,6,21,3,2,23,51,22,132,1,17,93,86,486,13,25,95,96,87,110,0])]
noncomputable def stop_G8x8:=[([w14,w2,w3,w13,w0,w1,w4,w5],[108,18,9,2,1,26,7,10,12,29,134,19,479,109,86,4,39,87,6,25,8,23,91,93,121,90,0]),([w10,w2,w3,w0,w1,w4,w5,w66],[95,114,6,2,1,86,87,4,267,99,10,30,3,101,104,125,116,0]),([w25,w2,w3,w0,w1,w4,w5,w66],[88,87,7,30,1,2,6,86,11,4,62,15,10,3,101,99,166,90,113,0]),([w28,w2,w3,w0,w1,w4,w65,w5],[88,87,7,14,86,37,21,10,12,11,62,32,55,1,93,90,102]),([w10,w2,w3,w0,w1,w4,w9,w5],[114,3,116,19,1,5,153,12,30,39,2,4,99,11,89,24,13,8,6,93,157,125,94,86,0]),([w2,w3,w12,w0,w20,w1,w4,w5],[87,91,90,18,20,1,89,5,185,88,41,103,187,86,95,0])]
noncomputable def stop_G8x9:=[([w22,w2,w3,w0,w46,w1,w4,w5],[87,11,3,9,16,5,1,123,7,88,173,8,18,96,13,53,50,40,27,0]),([w29,w2,w18,w3,w0,w1,w4,w5],[87,39,1,16,5,21,3,396,135,395,88,17,102,86,50,4,96,91]),([w26,w10,w2,w3,w0,w4,w5],[95,86,6,1,5,13,4,94,9,139,101,54,3,103,99,0]),([w2,w336,w3,w0,w1,w4,w5],[86,87,8,13,92,3,89,2,5,24,441])]
noncomputable def stop_G8x10:=[([w22,w2,w3,w0,w1,w4,w206,w5],[88,87,7,3,9,2,1,5,16,11,20,24,15,40,27,123,100,90,102,92,0]),([w2,w3,w0,w1,w4,w5,w55],[86,87,7,14,10,1,6,4,11,5,122,93,162,99,100,0]),([w2,w18,w3,w0,w1,w4,w207,w5],[88,87,1,3,2,7,5,16,21,26,9,24,15,20,4,137,90,92]),([w2,w3,w0,w1,w4,w5,w208],[86,102,6,2,4,7,8,5,10,90,454,22,1,93,105,0]),([w14,w2,w3,w0,w1,w4,w5,w41],[93,7,2,8,10,9,12,3,14,16,4,18,102,95,87,13,33,26,475,91,6,25,19,86,110,0]),([w19,w2,w3,w0,w20,w1,w5],[87,90,3,20,21,12,6,17,34,89,2,1,35,41,88,103,338,95]),([w2,w3,w13,w0,w1,w4,w64,w5],[87,109,3,45,13,26,35,89,2,29,86,8,36,94,88,108,107,120,0]),([w2,w3,w0,w1,w4,w5,w81],[86,87,13,4,6,9,1,89,5,516,99,19,100,0]),([w2,w3,w0,w1,w4,w5,w445],[86,95,40,90,7,8,2,3,13,102,24,5,17,9,88]),([w2,w3,w0,w1,w4,w5,w56],[86,87,7,13,1,6,4,11,5,119,12,168,102,99,100,0]),([w2,w3,w0,w1,w436,w4,w5],[95,5,22,2,355,4,7,8,18,37,13,9,51,354,1,27,86,97,102,92,0]),([w2,w3,w0,w1,w4,w5,w446],[86,87,8,90,4,6,23,26,12,102,105])]
noncomputable def stop_G8x11:=[([w37,w2,w18,w3,w0,w1,w4,w5],[104,87,18,34,16,5,7,1,186,3,137,88,46,4,91]),([w2,w3,w0,w20,w1,w4,w5,w66],[88,87,1,7,2,12,26,6,30,21,62,15,4,22,3,95,166,90,176,101,86,0]),([w31,w2,w3,w13,w0,w1,w4,w5],[87,86,29,5,45,3,35,89,26,226,109,36,108,91,94,0]),([w36,w2,w3,w12,w0,w1,w4,w5],[86,8,95,1,17,9,227,5,18,88,7,11,97,89,6,75,129,0]),([w2,w3,w0,w1,w115,w4,w5],[87,10,212,8,22,7,19,12,56,5,2,6,107,464,21,74,38,103,90,92,94,0]),([w57,w2,w8,w3,w0,w1,w4,w5],[86,8,13,3,1,7,20,89,12,219,18,22,111,11,96,16,4,52,128,156,0]),([w29,w74,w2,w3,w0,w1,w4,w5],[93,87,56,17,44,16,5,88,504,21,11,102,86,1,7,69,3,91]),([w22,w2,w3,w12,w0,w1,w4,w5],[86,87,8,9,3,5,16,386,89,17,88,11,18,97,95,92,96]),([w29,w10,w2,w3,w0,w1,w4,w5],[95,86,5,2,87,3,13,17,39,243,18,1,4,99,125,114,91,101,0]),([w29,w25,w2,w3,w0,w1,w4,w5],[102,87,86,91,90,4,20,11,97,3,113,93,198,0])]
noncomputable def stop_G8x12:=[([w2,w3,w0,w191,w1,w4,w5],[87,90,3,20,7,4,6,12,19,455,100,88,50,113,89,0]),([w23,w2,w3,w0,w1,w4,w66],[86,6,112,7,2,8,19,14,40,22,95,87,50,62,41,30,33,37,49,282,101,104,88,122,117]),([w2,w3,w0,w411,w1,w4,w5],[87,92,1,3,7,10,21,2,9,26,5,255,4,88,38,0]),([w25,w72,w2,w3,w0,w1,w4,w5],[88,87,3,20,89,2,6,11,13,100,1,15,86,165,93,120,0]),([w10,w14,w2,w3,w0,w1,w4,w5],[114,18,19,14,12,39,16,10,1,8,2,134,116,4,99,476,89,11,6,25,91,93,125,94,121,86,0]),([w25,w14,w2,w3,w0,w1,w4,w5],[88,91,18,1,23,2,90,11,10,19,16,4,87,9,6,32,12,8,93,86,128,113,120,0]),([w2,w3,w188,w0,w1,w4,w5],[86,6,93,2,89,3,13,8,7,53,20,1,21,279,100,101,103,90,0]),([w23,w26,w2,w3,w0,w1,w4],[87,86,13,9,95,6,4,5,149,94,103,49,36,101,89,0]),([w2,w3,w0,w20,w1,w5,w67],[87,90,1,38,20,21,28,6,12,17,7,2,4,3,290,88,95])]
noncomputable def stop_G8x13:=[([w22,w2,w0,w1,w4,w5,w66],[87,86,7,1,11,2,40,5,16,9,50,166,10,3,88,99,95,101]),([w72,w2,w3,w0,w20,w1,w4,w5],[88,87,3,20,4,2,21,6,12,89,1,13,15,103,165,86,93,0]),([w14,w2,w3,w0,w20,w1,w4,w5],[88,91,37,18,2,21,16,90,10,7,19,28,87,6,32,12,23,103,176,89,104,93,0]),([w57,w2,w3,w0,w1,w4,w5],[219,11,18,4,20,91,12,7,86,37,16,128,3,206,8,156,89,111,41,1,27,100,94,113,0]),([w22,w72,w2,w0,w1,w4,w5],[86,87,13,11,29,5,3,89,20,2,100,1,24,165,92,0]),([w72,w2,w18,w0,w1,w4,w5],[87,92,3,21,4,2,13,7,5,16,20,89,29,52,24,38,380,103,86,88]),([w73,w2,w3,w0,w1,w4,w5],[86,88,16,6,89,3,2,8,1,15,20,103,0]),([w2,w6,w3,w12,w0,w1,w4,w5],[88,91,23,1,18,2,8,90,10,19,16,4,64,17,9,6,86,100,93,0])]
noncomputable def stop_G8x14:=[([w10,w2,w3,w13,w0,w4,w5],[86,99,29,35,89,26,8,5,145,9,103,0]),([w2,w3,w12,w0,w20,w1,w5],[87,89,22,187,5,9,17,1,12,3,7,2,6,38,74,36,90,103,185]),([w10,w2,w18,w3,w0,w4,w5],[87,9,26,157,8,4,7,5,18,1,46,2,6,92,103,27,48,34,114,125,88,0]),([w277,w2,w3,w0,w1,w4,w5],[87,92,7,3,90,1,20,11,2,24,16,40,27,100,89,101,0])]
noncomputable def stop_G8x15:=[([w2,w3,w0,w387,w1,w4,w5],[87,17,440,4,3,29,26,5,11,131,2,9,34,98,439,52,18,108,100,90,0]),([w2,w3,w181,w0,w4,w5],[92,1,7,3,87,10,21,89,2,18,4,5,86,236,90,27,103]),([w24,w2,w3,w0,w20,w1,w4,w5],[107,87,4,22,2,6,12,1,7,3,215,88,155,85,98])]
noncomputable def stop_G8x16:=[([w74,w2,w8,w0,w1,w4,w5],[87,89,3,92,13,56,20,16,5,52,204,29,7,50,11,38,86,103,88]),([w19,w22,w2,w3,w0,w1,w4,w5],[86,87,88,16,3,89,2,9,100,1,11,24,15,5,131,90,95,0]),([w2,w3,w362,w0,w1,w4,w5],[88,1,7,3,2,20,16,89,6,8,4,86,15,27,92,383,91,93,90,94]),([w28,w74,w2,w0,w1,w4,w5],[93,87,17,14,56,3,1,16,5,10,136,7,24,505,88,95,102,101]),([w2,w3,w0,w407,w1,w4,w5],[87,92,1,3,90,20,21,26,2,24,16,4,7,103]),([w2,w3,w0,w77,w1,w4,w5],[87,90,3,4,20,28,21,12,132,2,32,16,1,214,98]),([w2,w3,w378,w0,w1,w4,w5],[86,92,89,12,2,8,22,13,1,7,20,286,88,100,0]),([w2,w3,w0,w408,w1,w4,w5],[87,90,10,3,4,21,26,2,20,7,6,12,330,1,88,89,0]),([w2,w3,w0,w132,w1,w4,w5],[87,90,10,3,21,9,89,6,94,2,205,88]),([w2,w3,w0,w79,w1,w4,w5],[95,147,5,22,33,17,10,1,26,2,6,9,18,87,360,86,92,90,0]),([w2,w3,w0,w1,w433,w4,w5],[87,20,22,304,11,1,7,12,37,10,2,6,117,303,4,3,27,38,86,97,99,92,119,0]),([w2,w3,w0,w1,w432,w4,w5],[95,5,22,2,325,4,7,44,18,34,13,9,51,324,1,21,86,97,102,92,0]),([w2,w3,w0,w412,w1,w4,w5],[87,90,10,3,4,21,28,2,7,6,12,316,1,88,103,0])]
noncomputable def stop_G8x17:=[([w22,w2,w3,w0,w196,w1,w4],[87,9,390,11,3,40,7,5,16,389,93,96,1,53,37,27,38,95,92,100,122,102,88,0]),([w2,w6,w3,w13,w0,w1,w4,w5],[28,34,7,13,6,3,520,1,11,521,29,35,121,17,19,86,109,108,10,4,91,87,88,8,23,96,93,0]),([w2,w3,w13,w0,w99,w1,w4,w5],[87,108,45,26,35,89,29,86,6,2,8,36,94,263,104,175,88,109,0]),([w214,w2,w3,w0,w1,w4,w5],[86,95,8,12,2,4,13,1,7,20,154,96,21,22,3,37,99,112,105,90,0]),([w2,w8,w18,w3,w0,w1,w4,w5],[87,98,92,22,1,9,191,12,89,103,88,38,184,86,95,0]),([w2,w3,w0,w397,w1,w4,w5],[87,92,1,3,7,21,2,5,16,9,26,412,4,88,38,89,0]),([w22,w2,w3,w0,w1,w4,w55],[87,9,122,11,7,37,5,3,16,1,162,112,96,53,86,100,101,92,88,0]),([w215,w2,w3,w0,w1,w4,w5],[87,86,9,21,7,4,10,202,5,44,96,93,26,3,95,105,90,0]),([w28,w2,w18,w0,w1,w4,w5],[87,9,207,21,4,3,5,10,136,16,2,18,96,92,208,93,101,102]),([w103,w2,w3,w0,w1,w4,w5],[86,16,6,1,11,2,21,7,3,30,98,93,88,190,4,102,105,97,103,94]),([w36,w2,w3,w0,w1,w4,w5],[227,11,22,4,9,95,6,1,7,5,98,88,86,129,3,8,27,38,89,94,100,123,0])]
noncomputable def stop_G8x18:=[([w34,w2,w18,w3,w0,w4,w5],[88,87,33,1,26,2,7,5,16,3,92,32,12,15,70,103,90]),([w2,w92,w3,w0,w4,w5],[92,1,7,3,87,39,14,8,10,19,21,5,4,140,88,9,86,0]),([w29,w2,w3,w0,w20,w1,w5],[87,20,230,21,22,1,12,17,10,135,2,6,90,3,4,97,195,102,101,93])]
noncomputable def stop_G8x19:=[([w25,w2,w8,w3,w0,w1,w4,w5],[86,87,8,20,13,3,418,12,89,6,88,11,22,96,95,113,97]),([w10,w2,w6,w3,w0,w1,w4,w5],[2,3,16,6,17,10,34,8,28,14,4,514,19,121,88,99,98,89,513,116,114,11,97,93,86,94,0]),([w25,w2,w6,w3,w0,w1,w4,w5],[88,91,23,1,2,3,90,11,10,19,16,4,17,6,12,8,110,480,100,89,0]),([w11,w10,w2,w3,w0,w1,w4,w5],[116,22,5,19,30,2,4,6,17,8,132,1,14,99,93,89,13,9,11,512,25,96,157,121,94,86,114,0]),([w28,w10,w2,w3,w0,w1,w4,w5],[95,86,87,2,9,3,10,30,284,22,98,1,4,99,125,116,101,0]),([w28,w25,w2,w3,w0,w1,w4,w5],[86,87,11,14,30,12,7,1,6,3,287,10,88,4,93,96,99,113,97,0]),([w25,w2,w3,w0,w193,w1,w4],[87,20,332,11,3,4,10,7,12,1,6,367,102,61,27,95,88,97,100,93,119,90,0]),([w2,w172,w3,w0,w1,w4,w5],[86,16,89,12,2,3,8,92,20,24,88,7,484,128,0])]
noncomputable def stop_G8x20:=[([w2,w18,w3,w0,w1,w4,w5,w67],[87,88,1,7,2,5,18,16,21,39,28,59,55,4,3,90,181,92,95,0]),([w2,w3,w0,w1,w4,w5,w82],[86,87,13,11,1,6,4,9,144,5,26,36,95,105,94,0]),([w25,w2,w3,w12,w0,w1,w5],[86,87,8,9,12,3,6,183,20,89,17,11,38,90]),([w2,w3,w0,w1,w4,w5,w136],[86,95,4,7,1,13,5,8,2,17,9,37,174,18,102,105,89,0]),([w2,w3,w0,w1,w4,w5,w137],[86,87,7,13,21,6,1,44,5,167,28,12,4,102,105,94,0])]
noncomputable def stop_G8x21:=[([w11,w2,w18,w3,w0,w1,w4,w5],[88,98,4,22,2,21,6,7,17,401,5,26,19,87,92,16,20,23,103,89,93,0]),([w28,w2,w18,w3,w0,w1,w4,w5],[93,87,1,98,3,21,207,9,92,4,38,96,95,88,208,86,0]),([w10,w2,w3,w0,w1,w4,w5,w67],[95,116,2,18,87,13,86,59,17,39,1,4,3,99,107,101,157,125,114,0]),([w11,w2,w3,w13,w0,w1,w4,w5],[109,22,5,4,23,2,30,6,19,132,1,26,17,509,11,35,87,108,13,25,8,86,98,93,127,121,92,0]),([w28,w34,w2,w3,w0,w1,w4,w5],[88,87,1,10,33,6,12,11,44,256,21,93,86,7,70,3,95]),([w34,w2,w3,w12,w0,w1,w5],[87,89,3,90,10,14,33,9,17,5,1,35,7,6,38,344,88,103])]
noncomputable def stop_G8x22:=[([w34,w2,w8,w3,w0,w1,w4,w5],[87,88,14,89,22,10,12,8,11,13,7,20,32,15,86,95,90,0]),([w2,w62,w3,w0,w1,w4,w5],[86,89,6,28,8,2,20,4,9,228,3,1,97,5,21,12,46,111,129,128,96]),([w2,w8,w18,w0,w1,w4,w5],[87,89,3,191,9,5,52,20,16,7,18,13,2,50,73,83,92,103,86,184]),([w2,w18,w6,w3,w0,w1,w4,w5],[88,98,1,7,26,2,6,17,19,403,21,4,23,92,5,404,94,103,91,93,0]),([w120,w2,w6,w3,w0,w1,w4,w5],[88,91,23,1,3,196,10,11,19,17,4,5,12,8,96,110,89,213,0]),([w2,w91,w6,w3,w0,w1,w4,w5],[88,91,1,7,3,2,10,19,501,17,21,28,4,5,12,23,96,188,103,93,0]),([w23,w2,w3,w0,w1,w4,w9,w5],[93,23,117,20,8,19,5,9,12,2,4,33,89,87,3,24,13,30,6,104,154,86,0]),([w26,w2,w3,w0,w1,w4,w9,w5],[93,1,14,21,23,5,12,9,3,2,20,18,102,153,86,31,24,15,13,22,4,6,95,202,99,0]),([w2,w349,w3,w0,w1,w4,w5],[88,1,7,3,2,12,17,87,19,10,8,90,40,23,32,92,98,103,86]),([w2,w352,w3,w0,w1,w4,w5],[87,9,3,320,11,1,5,7,16,2,112,37,18,96,308,53,50,27,86,99,101,90,122,0]),([w2,w350,w3,w0,w1,w4,w5],[95,12,22,2,329,1,7,44,18,4,20,13,21,96,328,86,93,90,0]),([w2,w178,w3,w0,w1,w4,w5],[102,4,2,44,17,3,5,20,6,98,22,8,313,86,93,25,19,96,105,100,103,94,101,0])]
noncomputable def stop_G8x23:=[([w2,w62,w6,w3,w0,w1,w4,w5],[88,91,23,1,3,228,10,8,19,17,28,4,20,9,96,86,100,93,0]),([w23,w14,w2,w3,w0,w1,w4,w5],[93,7,2,39,8,13,12,19,14,16,4,87,89,102,10,33,91,474,3,6,25,23,86,110,126,0]),([w26,w14,w2,w3,w0,w1,w4,w5],[93,1,14,21,10,12,9,3,23,2,13,18,134,86,102,472,87,6,16,25,4,95,97,110,0]),([w29,w14,w2,w3,w0,w1,w4,w5],[102,91,37,88,16,90,3,97,86,17,77,13,11,8,19,93,99,135,0]),([w2,w8,w6,w3,w0,w1,w4,w5],[88,98,23,1,22,2,8,6,17,19,13,40,420,92,10,16,20,89,100,110,0]),([w28,w22,w2,w0,w1,w4,w5],[86,87,11,14,9,1,3,7,5,16,229,53,10,40,101,92,99,102]),([w22,w2,w3,w0,w1,w4,w5,w67],[86,87,7,88,16,1,2,11,39,18,59,55,5,40,3,99,90,101,142,92,0]),([w11,w2,w3,w0,w1,w4,w5,w41],[102,7,2,8,33,17,20,5,3,26,40,6,487,51,95,87,93,98,13,25,19,86,110,0]),([w2,w3,w0,w1,w4,w5,w451],[86,95,8,2,4,93,13,7,20,24,53,12,92,372,88]),([w2,w3,w0,w1,w4,w5,w452],[86,87,8,14,92,1,4,10,5,23,507]),([w2,w6,w0,w1,w9,w5],[92,1,7,3,20,2,5,28,8,10,16,159,19,88,30,4,23,90,93,25,0]),([w2,w3,w0,w1,w4,w5,w209],[86,93,16,2,4,7,8,21,14,12,9,201,92,13,25,102,483,0])]
noncomputable def stop_G8x24:=[([w14,w2,w3,w12,w0,w1,w4,w5],[88,91,18,1,23,2,8,90,10,19,16,4,86,17,24,9,12,95,123,100,93,0]),([w11,w22,w2,w3,w0,w1,w4,w5],[88,98,22,1,23,2,11,6,17,19,5,40,87,115,92,16,20,8,86,102,129,142,131,0]),([w28,w22,w2,w3,w0,w1,w4,w5],[93,87,86,98,229,40,11,9,96,92,88,0]),([w28,w11,w2,w3,w0,w1,w4,w5],[93,98,4,2,102,3,6,14,17,96,86,10,72,55,11,8,19,92,90,138,99,136,0]),([w2,w8,w3,w0,w20,w1,w4,w5],[87,89,22,20,12,13,417,56,1,2,88,416,98,10,38,103,97,86,95,0]),([w2,w6,w3,w0,w20,w1,w4,w5],[88,91,1,7,3,2,90,10,19,16,21,4,28,6,12,23,465,94,103,98,93,0]),([w2,w3,w0,w1,w205,w4,w5],[88,1,7,3,2,110,10,6,19,16,8,14,51,92,91,15,90,86,100,94,103,0]),([w2,w3,w0,w410,w1,w4,w5],[87,93,10,17,14,33,3,1,136,278,5,21,18,86,90,0])]
noncomputable def stop_G8x25:=[([w74,w2,w3,w0,w20,w4,w5],[88,87,14,56,3,1,7,5,16,71,27,32,12,15,69,28,90,103]),([w284,w2,w3,w0,w1,w4,w5],[87,88,10,17,33,14,26,1,7,42,5,32,15,94]),([w292,w2,w3,w0,w1,w4,w5],[89,12,2,5,3,428,4,10,94,18,86,1,6,114,427,98,8,48,34,426,103,92]),([w2,w3,w181,w0,w1,w4,w5],[87,92,3,89,2,21,5,13,94,24,38,236,88]),([w269,w2,w3,w0,w1,w4,w5],[99,271,20,22,8,94,4,12,7,10,34,2,6,21,11,240,1,116,3,27,38,89,97,92,101,0]),([w10,w2,w3,w0,w20,w4,w5],[87,20,22,14,237,8,7,1,10,12,34,28,6,90,103,27,4,3,58,249,116,88,0]),([w273,w2,w3,w0,w1,w4,w5],[87,10,9,348,22,33,89,5,2,6,94,116,3,38,347,91,86]),([w25,w2,w3,w0,w1,w4,w56],[87,20,119,11,4,7,12,3,13,1,6,168,117,61,86,97,100,101,88,90,0]),([w2,w3,w0,w20,w1,w429,w4,w5],[107,87,1,3,2,12,6,88,7,297,4,155,104]),([w2,w3,w75,w0,w1,w4,w5],[86,87,13,3,89,6,5,9,152,21,54,94,103,101,0]),([w2,w3,w187,w0,w1,w4,w5],[86,16,95,102,3,7,8,311,89,21,17,9,1,61,92,103,100,101,0])]
noncomputable def stop_G8x26:=[([w29,w25,w2,w3,w0,w1,w5],[86,87,11,14,20,1,3,7,12,6,198,61,17,4,101,90,99,93]),([w2,w3,w12,w0,w40,w1,w4,w5],[86,88,7,2,89,5,8,18,16,17,100,24,15,1,95,182,90,0]),([w19,w2,w18,w3,w0,w1,w4,w5],[88,87,3,9,89,2,16,21,34,5,1,24,15,103,90,86,95,0]),([w25,w2,w45,w3,w0,w1,w4,w5],[87,11,22,20,6,12,1,210,8,4,3,113,7,88,97,17,61,27,38,0]),([w23,w2,w3,w0,w1,w4,w41],[86,87,13,9,95,6,5,11,146,99,101,0]),([w23,w2,w3,w0,w1,w4,w67],[86,117,5,19,8,7,4,13,18,14,17,87,38,59,40,39,33,49,95,88,101,107,119,154,112])]
noncomputable def stop_G8x27:=[([w29,w2,w3,w0,w40,w1,w4,w5],[86,88,87,7,14,4,21,17,5,16,11,59,15,1,102,182]),([w257,w2,w3,w0,w1,w4,w5],[99,431,9,94,3,7,16,4,2,5,8,442,34,18,96,21,11,52,114,50,27,89,90,101,0]),([w120,w2,w3,w0,w1,w4,w5],[87,10,196,11,3,37,12,7,5,1,88,2,20,9,213,27,38,100,113,123,101,96,0]),([w2,w3,w0,w1,w4,w55],[122,4,11,41,3,87,7,5,37,86,221,2,1,6,8,112,162,90,101,0]),([w212,w2,w3,w0,w1,w4,w5],[86,87,11,9,14,10,3,5,224,1,7,96,93,4,95,105,100,90,122,0]),([w2,w91,w3,w0,w1,w4,w5],[87,10,17,382,21,28,1,5,88,2,12,94,188,20,9,4,96,97,155,137]),([w2,w92,w3,w0,w1,w4,w5],[87,92,1,26,10,21,14,9,5,94,140,134,4,38,88]),([w2,w334,w3,w0,w1,w4,w5],[95,12,22,257,8,4,7,10,1,18,20,2,96,261,34,100,114,89,90,0]),([w2,w109,w3,w0,w1,w4,w5],[88,1,7,3,2,6,95,16,8,40,90,86,89,340,27,92,98,94]),([w2,w45,w3,w0,w1,w4,w5],[210,11,22,17,87,4,30,19,12,1,8,23,88,98,113,89,86,128,0]),([w2,w354,w3,w0,w1,w4,w5],[95,12,22,2,364,11,1,18,20,13,8,7,37,96,93,363,52,27,86,101,90,0]),([w24,w2,w3,w0,w1,w4,w5],[132,1,155,22,12,4,87,19,17,7,215,88,30,96,86,69,23,90,0]),([w2,w180,w3,w0,w1,w4,w5],[88,1,7,3,2,6,19,86,16,8,90,4,98,317,13,93,89,100,94,0])]
noncomputable def stop_G8x28:=[([w2,w328,w3,w0,w1,w4,w5],[86,89,26,5,2,12,13,4,11,96,127,29,21,8,36,34,7,18,175,90,108,0]),([w2,w6,w3,w0,w1,w4,w5,w41],[2,7,8,3,4,13,6,28,17,16,469,63,110,51,468,87,95,102,93,40,33,91,19,88,96,0]),([w2,w3,w0,w77,w4,w5],[90,3,4,5,7,30,87,8,17,19,1,2,12,21,88,214,32,86,0]),([w27,w2,w3,w0,w1,w4,w5],[131,6,175,22,4,9,18,86,1,7,29,87,11,233,34,96,89,90,108,0]),([w27,w2,w3,w13,w0,w1,w4,w5],[87,86,35,9,45,3,29,89,26,233,108,36,109,98,94,0]),([w2,w3,w369,w0,w1,w4,w5],[87,86,13,3,6,9,89,266,5,28,92,21,8,35,36,97,109,120,94,0]),([w68,w2,w3,w0,w1,w4,w5],[95,86,6,5,1,13,4,94,9,141,21,11,3,99,89,0]),([w2,w3,w12,w0,w404,w1,w4,w5],[86,88,7,1,2,9,18,89,17,8,350,5,12,129,95]),([w2,w3,w0,w132,w4,w5],[90,3,4,5,7,89,2,1,6,87,9,21,86,88,205,13,41,27,103]),([w2,w3,w371,w0,w1,w4,w5],[87,10,370,4,22,11,12,120,5,34,2,6,26,371,1,109,3,38,91,92,100,0]),([w2,w3,w0,w1,w4,w56],[119,5,11,3,37,12,7,87,13,1,86,209,8,2,4,6,101,168,92,117,0]),([w213,w2,w3,w0,w1,w4,w5],[86,87,20,11,14,13,3,7,6,12,1,368,102,4,92,95,97,100,119,0]),([w2,w176,w3,w0,w1,w4,w5],[88,1,7,3,2,12,17,87,19,10,8,90,4,23,32,89,91,105,86])]
noncomputable def stop_G8x29:=[([w22,w2,w8,w0,w1,w4,w5],[89,99,11,3,142,20,5,10,2,16,7,18,52,53,46,50,430]),([w103,w2,w6,w3,w0,w1,w4,w5],[88,91,1,3,2,11,96,4,21,6,17,19,102,42,10,14,15,8,93,110,90,190,86,0]),([w25,w2,w3,w182,w0,w1,w4,w5],[88,87,7,3,20,2,1,12,6,11,336,9,4,27,113,100,93,0]),([w29,w34,w2,w3,w0,w1,w5],[102,87,13,33,14,3,1,12,6,17,135,90,7,41,95,93,101,88]),([w22,w2,w8,w3,w0,w1,w4,w5],[86,8,12,96,22,89,142,92,9,11,99,7,111,429,115,0]),([w11,w2,w8,w3,w0,w1,w4,w5],[88,98,22,1,23,2,8,6,17,19,20,40,86,111,13,5,92,95,150,113,100,419,0]),([w22,w2,w6,w3,w0,w1,w4,w5],[88,98,23,1,2,3,11,6,17,19,387,40,92,13,5,8,110,100,89,388,0]),([w28,w2,w6,w3,w0,w1,w4,w5],[93,98,88,1,2,3,6,96,19,62,10,14,55,11,8,17,102,90,86,138]),([w28,w2,w3,w0,w20,w1,w4,w5],[87,30,1,2,21,6,12,3,253,136,88,10,254,93,86,4,38,97,96])]
noncomputable def stop_D8:=(BN (BN (BN (BN (BN (BL stop_G8x0) (BN (BL stop_G8x1) (BL stop_G8x2))) (BN (BL stop_G8x3) (BL stop_G8x4))) (BN (BN (BL stop_G8x5) (BN (BL stop_G8x6) (BL stop_G8x7))) (BL stop_G8x8))) (BN (BN (BN (BL stop_G8x9) (BL stop_G8x10)) (BL stop_G8x11)) (BN (BL stop_G8x12) (BL stop_G8x13)))) (BN (BN (BN (BN (BL stop_G8x14) (BN (BL stop_G8x15) (BL stop_G8x16))) (BN (BL stop_G8x17) (BL stop_G8x18))) (BN (BN (BL stop_G8x19) (BL stop_G8x20)) (BN (BL stop_G8x21) (BL stop_G8x22)))) (BN (BN (BL stop_G8x23) (BL stop_G8x24)) (BN (BN (BL stop_G8x25) (BL stop_G8x26)) (BN (BN (BL stop_G8x27) (BL stop_G8x28)) (BL stop_G8x29))))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x15 : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x16 : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x17 : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x18 : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x19 : K true stop_T stop_t 7 stop_D7 stop_G8x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x20 : K true stop_T stop_t 7 stop_D7 stop_G8x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x21 : K true stop_T stop_t 7 stop_D7 stop_G8x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x22 : K true stop_T stop_t 7 stop_D7 stop_G8x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x23 : K true stop_T stop_t 7 stop_D7 stop_G8x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x24 : K true stop_T stop_t 7 stop_D7 stop_G8x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x25 : K true stop_T stop_t 7 stop_D7 stop_G8x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x26 : K true stop_T stop_t 7 stop_D7 stop_G8x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x27 : K true stop_T stop_t 7 stop_D7 stop_G8x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x28 : K true stop_T stop_t 7 stop_D7 stop_G8x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x29 : K true stop_T stop_t 7 stop_D7 stop_G8x29 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LN (LL stop_B stop_W stop_I7 stop_C8x1) (LL stop_B stop_W stop_I7 stop_C8x2))) (LN (LL stop_B stop_W stop_I7 stop_C8x3) (LL stop_B stop_W stop_I7 stop_C8x4))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x5) (LN (LL stop_B stop_W stop_I7 stop_C8x6) (LL stop_B stop_W stop_I7 stop_C8x7))) (LL stop_B stop_W stop_I7 stop_C8x8))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x9) (LL stop_B stop_W stop_I7 stop_C8x10)) (LL stop_B stop_W stop_I7 stop_C8x11)) (LN (LL stop_B stop_W stop_I7 stop_C8x12) (LL stop_B stop_W stop_I7 stop_C8x13)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x14) (LN (LL stop_B stop_W stop_I7 stop_C8x15) (LL stop_B stop_W stop_I7 stop_C8x16))) (LN (LL stop_B stop_W stop_I7 stop_C8x17) (LL stop_B stop_W stop_I7 stop_C8x18))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x19) (LL stop_B stop_W stop_I7 stop_C8x20)) (LN (LL stop_B stop_W stop_I7 stop_C8x21) (LL stop_B stop_W stop_I7 stop_C8x22)))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x23) (LL stop_B stop_W stop_I7 stop_C8x24)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x25) (LL stop_B stop_W stop_I7 stop_C8x26)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x27) (LL stop_B stop_W stop_I7 stop_C8x28)) (LL stop_B stop_W stop_I7 stop_C8x29))))))
noncomputable def stop_G9x0:=[([w72,w2,w3,w0,w1,w4,w5],[92,6,3,7,2,4,21,89,8,13,86,14,20,88,5,1,381,53,27,38,103,93,158,90,101,0]),([w14,w2,w3,w0,w1,w4,w5],[92,37,18,7,2,19,9,10,1,8,16,12,134,90,482,23,39,93,6,25,105,103,171,101,0]),([w2,w3,w0,w1,w4,w5,w66],[92,1,7,6,101,2,8,22,10,21,28,519,471,86,30,4,3,88,105,90,0]),([w2,w3,w0,w1,w4,w9,w5],[92,90,1,3,7,19,5,2,30,8,9,153,12,4,23,24,13,93,6,39,106,105,101,0]),([w23,w2,w3,w0,w1,w4,w5],[13,288,7,6,17,87,8,19,40,101,5,89,2,33,9,37,300,3,41,23,92,103,90,0]),([w26,w2,w3,w0,w1,w4,w5],[5,321,21,12,95,4,23,22,10,101,2,44,87,18,13,1,9,6,103,309,92,90,0]),([w29,w2,w3,w0,w1,w4,w5],[2,13,1,7,102,17,22,5,21,19,8,86,315,101,135,39,314,90,92,0]),([w2,w3,w0,w40,w1,w4,w5],[92,7,19,17,2,4,87,21,14,3,8,29,5,23,88,413,52,13,1,9,448,170,90,101,0]),([w2,w3,w12,w0,w1,w4,w5],[2,5,7,3,86,8,13,1,33,9,161,18,95,90,22,17,362,89,12,75,27,92,103,101,160,0]),([w2,w3,w0,w1,w4,w65,w5],[90,10,19,23,37,87,8,21,2,3,6,343,88,5,342,12,75,1,9,106,92,160,101,0])]
noncomputable def stop_G9x1:=[([w22,w2,w3,w0,w1,w4,w5],[447,11,12,3,87,23,37,17,5,1,131,9,92,170,8,29,19,18,13,101,53,50,90,158,0]),([w11,w2,w3,w0,w1,w4,w5],[90,4,22,23,5,30,2,8,19,6,1,17,132,92,453,102,13,25,171,103,101,0]),([w28,w2,w3,w0,w1,w4,w5],[2,1,7,6,93,10,3,21,9,101,8,239,19,86,136,30,18,242,92,90,0]),([w2,w8,w3,w0,w1,w4,w5],[2,11,9,22,150,95,56,18,12,1,8,7,20,92,86,13,6,158,89,5,52,27,103,90,101,170,0]),([w2,w6,w3,w0,w1,w4,w5],[2,1,7,88,3,13,6,17,503,21,28,16,8,121,19,110,171,10,4,23,92,90,0]),([w2,w3,w0,w20,w1,w4,w5],[2,5,1,3,103,298,21,28,12,87,10,20,4,7,90,176,6,19,23,92,101,0]),([w2,w3,w0,w1,w4,w5,w41],[2,5,7,6,95,8,22,40,366,101,9,13,87,33,18,37,26,365,19,92,103,90,0]),([w2,w3,w0,w1,w4,w5,w67],[90,1,13,7,2,101,5,18,8,17,4,28,318,319,59,86,39,3,88,106,92,0])]
noncomputable def stop_G9x2:=[([w74,w2,w3,w0,w1,w4,w5],[92,56,17,19,2,1,103,12,5,11,14,3,87,16,506,88,7,8,44,90,101,0]),([w2,w18,w3,w0,w1,w4,w5],[181,21,12,26,103,1,18,5,87,17,9,23,379,19,92,16,4,7,90,101,0]),([w10,w2,w3,w0,w1,w4,w5],[5,248,12,19,10,17,22,103,4,99,2,1,89,8,34,18,245,11,92,90,101,0]),([w19,w2,w3,w0,w1,w4,w5],[90,3,16,37,7,2,95,21,8,17,86,339,89,88,1,12,24,9,41,61,27,161,103,92,101,0]),([w25,w2,w3,w0,w1,w4,w5],[337,5,11,3,87,10,23,4,12,1,120,20,90,160,8,6,22,19,9,101,61,38,92,161,0]),([w2,w3,w13,w0,w1,w4,w5],[2,5,6,3,86,103,1,29,4,26,252,9,35,7,18,87,262,11,34,8,92,90,101,89,0]),([w34,w2,w3,w0,w1,w4,w5],[90,33,26,10,11,87,1,3,2,103,6,12,19,299,7,5,8,44,88,106,92,101,0])]
noncomputable def stop_D9:=(BN (BL stop_G9x0) (BN (BL stop_G9x1) (BL stop_G9x2)))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x2 : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LN (LL stop_B stop_W stop_I8 stop_C9x1) (LL stop_B stop_W stop_I8 stop_C9x2)))
noncomputable def stop_G10x0:=[([w2,w3,w0,w1,w4,w5],[2,5,1,7,6,3,105,10,17,8,21,19,103,101,106,4,9,22,23,18,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (18226335904300016160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 336216553828085944426165453399454130720
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨9, by omega⟩ ⟨25, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨25, by omega⟩ ⟨27, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨27, by omega⟩ ⟨31, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨9, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨25, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨27, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨31, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [13]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [16, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_129709__k13

theorem PEqualNP.Outside.V_meta_129709__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226335904300016160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226335904300016160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129709__k13.Main.upper, PEqualNP.Outside.V_meta_129709__k13.LB.lower⟩
