import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130062__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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
abbrev Row := Fin 64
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
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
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
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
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
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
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
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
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
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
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
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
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
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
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
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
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
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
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
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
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
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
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
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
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
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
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
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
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
    have := congrArg (bit ⟨63, by omega⟩) h_eq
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
-- Generic verifier adapted from b-chase's V_meta_127691__k13 (Apache-2.0).
-- All row-specific search states, hints and circuit gates are regenerated.
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit

theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega

def w0 : Nat := 0x00000000ff00ff00
def w1 : Nat := 0x00000000ffff0000
def w2 : Nat := 0x00000a0a00000a0a
def w3 : Nat := 0x0000444444444444
def w4 : Nat := 0x0000550000005500
def w5 : Nat := 0x0000550055005500
def w6 : Nat := 0x0000aaaa0000aaaa
def w7 : Nat := 0x0000cccc0000cccc
def w8 : Nat := 0x0000ff0000000000
def w9 : Nat := 0x0000ff000000ff00
def w10 : Nat := 0x0000ff00ff00ff00
def w11 : Nat := 0x0000ffaa0000ffaa
def w12 : Nat := 0x0000ffff00000000
def w13 : Nat := 0x0000ffff0000ff00
def w14 : Nat := 0x00aa00aa00aa00aa
def w15 : Nat := 0x00aaaaaa00aaaaaa
def w16 : Nat := 0x00cc44cc00cc44cc
def w17 : Nat := 0x00f000f000f000f0
def w18 : Nat := 0x00ff000000ff0000
def w19 : Nat := 0x00ff00aa00ff00aa
def w20 : Nat := 0x00ff00ff00000000
def w21 : Nat := 0x00ff55ff00000000
def w22 : Nat := 0x00ffffff00000000
def w23 : Nat := 0x0a000a000a000a00
def w24 : Nat := 0x0a0a00000a0a0000
def w25 : Nat := 0x0a0a0a0a0a0a0a0a
def w26 : Nat := 0x0a0aff0a0a0aff0a
def w27 : Nat := 0x0c0c0c0c0c0c0c0c
def w28 : Nat := 0x0f000f000f000f00
def w29 : Nat := 0x0f0a0f0a0f0a0f0a
def w30 : Nat := 0x0f0f00000f0f0000
def w31 : Nat := 0x2222222222222222
def w32 : Nat := 0x3300330033003300
def w33 : Nat := 0x3333000033330000
def w34 : Nat := 0x4444444444444444
def w35 : Nat := 0x44444444ff44ff44
def w36 : Nat := 0x5050505050505050
def w37 : Nat := 0x5500550000000000
def w38 : Nat := 0x5500550055005500
def w39 : Nat := 0x5555000055550000
def w40 : Nat := 0x5555555500000000
def w41 : Nat := 0x5555555500005500
def w42 : Nat := 0x5555ff550000ff00
def w43 : Nat := 0x8888888888888888
def w44 : Nat := 0xa0a0a0a0a0a0a0a0
def w45 : Nat := 0xa0a0aaaaa0a0aaaa
def w46 : Nat := 0xa0aaa0a0a0aaa0a0
def w47 : Nat := 0xa0aaa0aaa0aaa0aa
def w48 : Nat := 0xaa00aa00ff00ff00
def w49 : Nat := 0xaa00ff00aa00ff00
def w50 : Nat := 0xaaaa0000aaaa0000
def w51 : Nat := 0xaaaa00aaaaaa00aa
def w52 : Nat := 0xaaaaa0a0aaaaa0a0
def w53 : Nat := 0xaaaaaaaaaaaaaaaa
def w54 : Nat := 0xaaaaaaaaffaaffaa
def w55 : Nat := 0xaaaaaaaaffffaaaa
def w56 : Nat := 0xaaaaffaaaaaaaaaa
def w57 : Nat := 0xaaaaffaaaaaaffaa
def w58 : Nat := 0xaaaaffaaffaaffaa
def w59 : Nat := 0xaaaaffff00000000
def w60 : Nat := 0xaaaaffffaaaaaaaa
def w61 : Nat := 0xc0c0c0c0c0c0c0c0
def w62 : Nat := 0xcccccccccccccccc
def w63 : Nat := 0xeeeeeeeeeeeeeeee
def w64 : Nat := 0xf000f000f000f000
def w65 : Nat := 0xf000ff00f000ff00
def w66 : Nat := 0xf0f0f0f0f0f0f0f0
def w67 : Nat := 0xf0f0fafaf0f0fafa
def w68 : Nat := 0xf0fff0f0f0fff0f0
def w69 : Nat := 0xf4f4f4f4f4f4f4f4
def w70 : Nat := 0xf500f500f500f500
def w71 : Nat := 0xf5f50000f5f50000
def w72 : Nat := 0xfafafafafafafafa
def w73 : Nat := 0xfcfcfcfcfcfcfcfc
def w74 : Nat := 0xff000000ff000000
def w75 : Nat := 0xff000000ff00ff00
def w76 : Nat := 0xff00aa00ff00aa00
def w77 : Nat := 0xff00ff0000000000
def w78 : Nat := 0xff00ff000000ff00
def w79 : Nat := 0xff00ff00ff000000
def w80 : Nat := 0xff00ff00ff00ff00
def w81 : Nat := 0xff0cff0cff0cff0c
def w82 : Nat := 0xff33ff00ff33ff00
def w83 : Nat := 0xffaaaaaaffaaaaaa
def w84 : Nat := 0xffaaffaaffaaffaa
def w85 : Nat := 0xffcc0000ffcc0000
def w86 : Nat := 0xffccffccffccffcc
def w87 : Nat := 0xfff0fff0fff0fff0
def w88 : Nat := 0xffff000000000000
def w89 : Nat := 0xffff0000ffff0000
def w90 : Nat := 0xffff0000ffffff00
def w91 : Nat := 0xffff00ff00000000
def w92 : Nat := 0xffff00ffaaaa00aa
def w93 : Nat := 0xffff0a0affff0a0a
def w94 : Nat := 0xffff44ff44444444
def w95 : Nat := 0xffffaaaa00000000
def w96 : Nat := 0xffffaaaaaaaaaaaa
def w97 : Nat := 0xffffaaaaff00aa00
def w98 : Nat := 0xffffaaaaffffaaaa
def w99 : Nat := 0xffffaaffaaaaaaaa
def w100 : Nat := 0xffffccccffffcccc
def w101 : Nat := 0xffffeeeeeeeeeeee
def w102 : Nat := 0xfffff0f0fffff0f0
def w103 : Nat := 0xfffff500fffff500
def w104 : Nat := 0xffffff00ff00ff00
def w105 : Nat := 0xffffff00ffff0000
def w106 : Nat := 0xffffff00ffffff00
def w107 : Nat := 0xffffffff00000000
def w108 : Nat := 0xffffffff0000ff00
def w109 : Nat := 0xffffffffaaaaaaaa
def w110 : Nat := 0xffffffffff00ff00
def w111 : Nat := 0xffffffffffff0000
def s0_T : Nat := 0x7e7e7e7e7e7e7e7e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,10,s0_C.map (mkCut true s0_Z),(RN (RN (RN (RN (RL (2,0)) (RL (3,0))) (RL (4,0))) (RN (RL (3,7)) (RL (1,7)))) (RN (RN (RN (RL (1,0)) (RL (4,7))) (RL (6,7))) (RN (RL (5,7)) (RL (2,7))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w43,w63,w66],[5,3,9]),([w53,w62,0xf2f2f2f2f2f2f2f2],[1,7,5,3]),([w53,w62,0xd0d0d0d0d0d0d0d0],[2,6,1,3,7]),([w53,w62,w69],[2,8,5,3]),([w53,0xb0b0b0b0b0b0b0b0,w62],[2,3,4,1,8]),([w44,w62,w72],[1,4,8]),([w53,0xcececececececece,w66],[1,4,5,7]),([w53,0xc4c4c4c4c4c4c4c4,w66],[2,6,4,1]),([w53,0xdcdcdcdcdcdcdcdc,w66],[2,10,1,3,7]),([0x8c8c8c8c8c8c8c8c,w53,w66],[2,4,1,3,8]),([w53,w61,w73],[2,6,7]),([0xaeaeaeaeaeaeaeae,w62,w66],[2,4,8,5,1]),([0xa2a2a2a2a2a2a2a2,w62,w66],[2,6,4,1]),([0xbabababababababa,w62,w66],[2,10,1,3,8]),([0x8a8a8a8a8a8a8a8a,w62,w66],[2,6,1,3,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s0_G2x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LN (LN (LN (LN (LN (LN (LL s0_B s0_W s0_I1 s0_G2x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s0_G3x0 : List StP := [([w43,w53,w62,w66],[5,3,6,4,1,2,0]),([w53,w62,w63,w66],[5,3,6,4,2,1,0]),([w31,w53,w62,w66],[3,5,2,4,1,6,9,0]),([w34,w53,w62,w66],[3,5,6,1,2,4,9,0]),([w44,w53,w62,w66],[1,4,6,3,5,2,0]),([w53,w62,w66,w72],[1,4,6,3,2,5,0]),([w25,w53,w62,w66],[1,4,2,3,5,6,8,0]),([w36,w53,w62,w66],[1,4,6,5,2,3,8,0]),([w53,w61,w62,w66],[2,6,4,3,5,1,0]),([w53,w62,w66,w73],[2,6,4,3,1,5,0]),([w27,w53,w62,w66],[2,6,1,3,4,5,7,0]),([0x3030303030303030,w53,w62,w66],[2,6,4,5,1,3,7,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G3x0_ok : K true s0_T s0_t 2 s0_D2 s0_G3x0 = true := rfl
noncomputable def s0_D3 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s0_G3x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s0_I3 : LevelNT true s0_T 3 s0_D3 := (LN (LN (LN (LN (LN (LN (LL s0_B s0_W s0_I2 s0_G3x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s0_G4x0 : List StP := [([w53,w62,w66],[2,6,1,4,5,3,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G4x0_ok : K true s0_T s0_t 3 s0_D3 s0_G4x0 = true := rfl
noncomputable def s0_D4 : BTree StP := (BL s0_G4x0)
theorem s0_I4 : LevelNT true s0_T 4 s0_D4 := (LL s0_B s0_W s0_I3 s0_G4x0_ok)
theorem s0_L : LowN true s0_R s0_T 5 := lowSearchT s0_B s0_I4 0 rfl
def s1_T : Nat := 0x2aec2aec2aec2aec
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x000000000000aaaa,5,[1,2,3]) := mkSlice (w := 1) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 6 := lowProjected (k := 5) s1_B s1_slice (by decide)
def s2_T : Nat := 0x1ffa1ffa1ffa1ffa
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x0000000000003333,5,[0,2,3]) := mkSlice (w := 0) s2_B s0_B s0_L rfl
theorem s2_L : LowN true s2_R s2_T 6 := lowProjected (k := 5) s2_B s2_slice (by decide)
def s3_T : Nat := 0x6666666666666666
def s3_R : List Nat := [0,1]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_Y : ∀ q ∈ s3_Z, SliceN true s3_R s3_T q := by
  intro q h; cases h
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,4,s3_C.map (mkCut true s3_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0 : List StP := [([w53,w62],[1,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_G2x0_ok : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
noncomputable def s3_D2 : BTree StP := (BL s3_G2x0)
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_G2x0_ok)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 0 rfl
def s4_T : Nat := 0x2c2c2c2c2c2c2c2c
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s4_B s3_B s3_L rfl
theorem s4_L : LowN true s4_R s4_T 4 := lowProjected (k := 3) s4_B s4_slice (by decide)
def s5_T : Nat := 0x3e3e3e3e3e3e3e3e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s5_B s3_B s3_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0xacacacacacacacac
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_Y : ∀ q ∈ s6_Z, SliceN true s6_R s6_T q := by
  intro q h; cases h
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,5,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0 : List StP := [([w53,w62,w66],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G2x0_ok : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
noncomputable def s6_D2 : BTree StP := (BL s6_G2x0)
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_G2x0_ok)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 0 rfl
def s7_T : Nat := 0x0ab80ab80ab80ab8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x0000000000003333,4,[0,2,3]),(0x000000000000aaaa,4,[1,2,3]),(0x00000000000000ff,3,[0,2,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s7_B s4_B s4_L rfl,mkSlice (w := 1) s7_B s5_B s5_L rfl,mkSlice (w := 0) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (1,[(1,0,2)]))) (RN (RL (1,[])) (RL (2,[]))))
def s7_t : Tabs := (4,18,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RN (RL (4,0)) (RL (9,2))) (RL (9,1))) (RN (RL (4,12)) (RL (3,15)))) (RN (RN (RL (3,2)) (RL (3,0))) (RN (RL (9,13)) (RL (5,12))))) (RN (RN (RN (RN (RL (3,1)) (RL (11,15))) (RL (9,8))) (RN (RL (7,6)) (RL (4,8)))) (RN (RN (RL (4,6)) (RL (3,8))) (RN (RL (7,13)) (RL (9,0)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0 : List StP := [([0xaa88aa88aa88aa88,w66,w80,w86],[1,7,3,12,17,11,5]),([w17,w53,w66,w86],[3,2,4,6,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G3x0_ok : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
noncomputable def s7_D3 : BTree StP := (BL s7_G3x0)
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_G3x0_ok)
noncomputable def s7_G4x0 : List StP := [([w53,w66,w80,w86],[3,1,7,8,4,2,10,6,5,21,22,19,0]),([w53,w62,w66,w80,w87],[4,3,2,6,5,15,8,14,7,1,9]),([w17,w53,w62,w66,w80],[3,2,4,6,9,1,5,16,7,13,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G4x0_ok : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
noncomputable def s7_D4 : BTree StP := (BL s7_G4x0)
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_G4x0_ok)
noncomputable def s7_G5x0 : List StP := [([w53,w62,w66,w80],[4,1,5,18,10,6,9,2,8,20,19,22,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G5x0_ok : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
noncomputable def s7_D5 : BTree StP := (BL s7_G5x0)
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_G5x0_ok)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 0 rfl
def s8_T : Nat := 0x6e6e6e6e6e6e6e6e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x00000000000000f0,3,[0,1]) := mkSlice (w := 4) s8_B s3_B s3_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0x2cec2cec2cec2cec
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0x000000000000aaaa,4,[1,2,3]) := mkSlice (w := 1) s9_B s8_B s8_L rfl
theorem s9_L : LowN true s9_R s9_T 5 := lowProjected (k := 4) s9_B s9_slice (by decide)
def s10_T : Nat := 0xa8eca8eca8eca8ec
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_Y : ∀ q ∈ s10_Z, SliceN true s10_R s10_T q := by
  intro q h; cases h
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,8,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (2,0)) (RL (5,4))) (RN (RL (2,10)) (RL (11,1)))) (RN (RN (RL (2,4)) (RL (5,9))) (RN (RL (5,1)) (RL (11,10))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0 : List StP := [([w53,w62,w66,w80],[1,8,5,4,3,2,7,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G3x0_ok : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
noncomputable def s10_D3 : BTree StP := (BL s10_G3x0)
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_G3x0_ok)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 0 rfl
def s11_T : Nat := 0x2e2e2e2e2e2e2e2e
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_Y : ∀ q ∈ s11_Z, SliceN true s11_R s11_T q := by
  intro q h; cases h
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,6,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s11_D1 : BTree StP := BL []
theorem s11_I1 : LevelNT true s11_T 1 s11_D1 := levelEmpty
noncomputable def s11_G2x0 : List StP := [([w53,w62,w66],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G2x0_ok : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := rfl
noncomputable def s11_D2 : BTree StP := (BL s11_G2x0)
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_G2x0_ok)
theorem s11_L : LowN true s11_R s11_T 3 := lowSearchT s11_B s11_I2 0 rfl
def s12_T : Nat := 0x03aa03aa03aa03aa
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0x0000000000000f0f,3,[0,3,1]) := mkSlice (w := 0) s12_B s11_B s11_L rfl
theorem s12_L : LowN true s12_R s12_T 4 := lowProjected (k := 3) s12_B s12_slice (by decide)
def s13_T : Nat := 0x03aaafa003aaafa0
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,24,26),(2,1,5),(3,0,8),(4,1,17)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x0000000033333333,6,[0,3,4,2]),(0x00000000aaaaaaaa,6,[2,1,3,4]),(0x00000000cccccccc,6,[0,2,3,4]),(0x000000000f0f0f0f,5,[0,3,4,1]),(0x00000000ff00ff00,4,[4,2,1,0]),(0x0000000000003333,3,[0,3,2]),(0x00000000ffff0000,4,[0,1,2,3]),(0x000000000f0f0000,3,[0,3,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_Y : ∀ q ∈ s13_Z, SliceN true s13_R s13_T q := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s13_B s1_B s1_L rfl,mkSlice (w := 1) s13_B s2_B s2_L rfl,mkSlice (w := 2) s13_B s7_B s7_L rfl,mkSlice (w := 0) s13_B s9_B s9_L rfl,phaseSlice (w := 8) (flip := true) s10_B s10_L rfl,mkSlice (w := 0) s13_B s6_B s6_L rfl,mkSlice (w := 16) s13_B s12_B s12_L rfl,mkSlice (w := 16) s13_B s11_B s11_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,1,2)]))) (RL (2,[(1,1,3)]))) (RN (RN (RL (5,[])) (RL (0,[(3,1,2)]))) (RL (2,[(1,1,3),(0,2,3),(3,5,0)])))) (RN (RN (RN (RL (1,[(1,0,2)])) (RL (1,[(2,2,3)]))) (RL (2,[(1,1,3),(0,4,0)]))) (RN (RL (0,[(2,1,3),(3,4,0)])) (RL (1,[(0,2,3)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (2,[(1,2,3)]))) (RL (0,[(3,2,3),(3,4,1)]))) (RN (RN (RL (1,[(3,0,2)])) (RL (1,[(3,2,3),(1,4,0)]))) (RL (2,[(3,1,3)])))) (RN (RN (RN (RL (0,[(1,1,3)])) (RL (0,[(0,1,2)]))) (RL (3,[(0,0,2)]))) (RN (RL (0,[(2,1,3)])) (RL (2,[(0,2,3)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (1,[(1,2,3)]))) (RL (0,[(3,1,2),(1,4,3)]))) (RN (RN (RL (6,[])) (RL (2,[(3,2,3)]))) (RL (2,[(0,2,3),(1,1,3)])))) (RN (RN (RN (RL (2,[(1,1,2)])) (RL (2,[(2,2,3)]))) (RL (0,[(1,2,3),(0,4,0)]))) (RN (RL (0,[(2,1,3),(1,4,0)])) (RL (2,[(0,2,3),(3,4,0)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,1,2)]))) (RL (1,[(1,0,3)]))) (RN (RN (RL (2,[(3,1,2),(3,4,0)])) (RL (2,[(3,2,3),(1,4,1)]))) (RL (7,[])))) (RN (RN (RN (RL (4,[])) (RL (1,[(3,2,3)]))) (RL (0,[(1,2,3)]))) (RN (RL (2,[(3,1,2)])) (RL (2,[(0,2,3),(1,4,1)])))))))
def s13_t : Tabs := (44,60,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RN (RL (8,0)) (RL (5,2))) (RN (RL (7,4)) (RL (25,29)))) (RN (RN (RL (24,28)) (RL (13,4))) (RN (RL (8,16)) (RL (17,4))))) (RN (RN (RN (RL (13,29)) (RL (8,6))) (RN (RL (5,3)) (RL (8,28)))) (RN (RN (RL (10,0)) (RL (17,31))) (RL (10,12))))) (RN (RN (RN (RN (RL (10,26)) (RL (7,0))) (RN (RL (17,29)) (RL (7,26)))) (RN (RN (RL (21,29)) (RL (15,27))) (RN (RL (8,1)) (RL (24,4))))) (RN (RN (RN (RL (24,26)) (RL (10,4))) (RN (RL (7,3)) (RL (13,0)))) (RN (RN (RL (8,2)) (RL (24,16))) (RL (23,29)))))) (RN (RN (RN (RN (RN (RL (5,4)) (RL (5,16))) (RN (RL (19,27)) (RL (5,31)))) (RN (RN (RL (8,12)) (RL (13,31))) (RN (RL (5,12)) (RL (19,29))))) (RN (RN (RN (RL (17,1)) (RL (10,2))) (RN (RL (7,1)) (RL (9,1)))) (RN (RN (RL (13,12)) (RL (19,1))) (RL (21,31))))) (RN (RN (RN (RN (RL (5,1)) (RL (7,6))) (RN (RL (5,0)) (RL (7,29)))) (RN (RN (RL (5,6)) (RL (17,3))) (RN (RL (8,14)) (RL (24,12))))) (RN (RN (RN (RL (17,16)) (RL (13,1))) (RN (RL (8,4)) (RL (15,31)))) (RN (RN (RL (5,29)) (RL (25,27))) (RL (24,29))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0 : List StP := [([w28,w52,w62,w74],[20,1,16,3,32,15,13,33,35]),([w15,w28,w62,w102],[2,1,3,4,51,12,17,15,13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G3x0_ok : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
noncomputable def s13_D3 : BTree StP := (BL s13_G3x0)
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_G3x0_ok)
noncomputable def s13_G4x0 : List StP := [([w15,w62,w66,w87,w89],[2,6,8,3,24,1,12,17,39,37,15,13,4,59]),([w28,w52,w62,w80,w89],[20,5,3,19,10,32,28,29,1,33,35,55,58,45,0]),([w28,w53,w62,w74,w102],[2,1,9,16,4,27,15,13,12,17,52,50,21,22,3,0]),([w15,w28,w62,w66,w89],[2,6,3,4,1,27,12,17,8,15,13,24,21,22,0]),([w52,w62,w66,w74,w80],[2,10,3,1,5,12,17,20,26,29,28,15,13,16,0]),([w15,w62,w66,w80,w102],[2,1,3,60,6,34,26,4,85,0]),([w46,w62,w68,w80,w89],[1,3,5,19,2,10,12,17,20,29,28,15,13]),([w46,w62,w66,w80,w89],[2,10,1,3,5,12,17,20,26,29,28,15,13,19,16])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G4x0_ok : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
noncomputable def s13_D4 : BTree StP := (BL s13_G4x0)
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_G4x0_ok)
noncomputable def s13_G5x0 : List StP := [([w53,w62,w66,w74,w87,w89],[2,24,6,8,11,1,9,12,17,39,37,31,30,15,13,44,46,4,18,16,25,0]),([w47,w62,w66,w80,w89],[2,7,10,1,3,11,5,23,8,14,9,6,72,73]),([w28,w47,w62,w66,w80,w89],[7,5,3,2,11,4,10,1,8,41,40,6,72,74,73]),([w28,w53,w62,w66,w74,w89],[2,1,4,6,11,8,27,15,13,24,25,12,17,21,22,31,30,44,46,19,16,79,0]),([w18,w28,w53,w62,w66,w89],[2,4,3,16,11,1,8,18,30,31,6,27,15,13,24,12,17,21,22,64]),([w15,w62,w66,w80,w89],[36,23,9,3,38,6,7,54,8,14,69,90,0]),([w53,w62,w68,w80,w89],[2,7,10,1,3,23,5,19,14,8,9,104,78,68,103,0]),([w53,w62,w66,w68,w80,w89],[2,1,7,5,11,3,8,4,104,78,62,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x0_ok : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
noncomputable def s13_G5x1 : List StP := [([w28,w53,w62,w80,w89,w102],[2,7,9,19,5,4,32,1,43,12,41,57,45,42,22,40,3,77,78,0]),([w52,w62,w66,w80,w89],[2,7,10,1,3,18,5,8,49,11,14,81,82,83,70,0]),([w53,w62,w66,w74,w80,w102],[2,7,1,9,5,6,34,26,43,4,16,3,25,86,0]),([w53,w62,w66,0xff00f000ff00f000,w80,w89],[2,4,7,5,9,14,6,12,8,21,1,13,42,18,61,63]),([w53,w62,w66,w80,0xfff0f0f0fff0f0f0,w89],[2,1,7,5,11,8,6,9,4,92,61])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x1_ok : K true s13_T s13_t 4 s13_D4 s13_G5x1 = true := rfl
noncomputable def s13_D5 : BTree StP := (BN (BL s13_G5x0) (BL s13_G5x1))
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LN (LL s13_B s13_W s13_I4 s13_G5x0_ok) (LL s13_B s13_W s13_I4 s13_G5x1_ok))
noncomputable def s13_G6x0 : List StP := [([w53,w62,w66,w80,w87,w89],[2,7,3,6,10,11,8,49,4,68,66,64,65,67,69,70,0]),([w28,w53,w62,w66,w80,w89],[2,7,5,3,11,4,8,6,14,10,76,71,64,75,68,69,70,0]),([w53,w62,w66,w80,w89,w102],[2,7,1,11,9,5,14,4,70,77,80,64,84,68,0]),([w30,w53,w62,w66,w80,w89],[2,1,18,23,7,10,48,14,5,9,3,56,53,88,69,87,61]),([w53,w62,w66,w74,w80,w89],[9,7,8,23,14,6,38,18,3,25,69,89,91,93,64,68,0]),([w53,w62,w66,w80,w89,w106],[2,10,11,5,4,47,7,14,3,48,25,1,6,88,95,68,94,96]),([w9,w53,w62,w66,w80,w89],[14,4,36,11,6,7,10,47,1,3,9,16,88,98,97,93,99,68]),([w18,w53,w62,w66,w80,w89],[2,7,4,8,3,5,1,9,18,6,16,68,102,100,101,64,99,70,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G6x0_ok : K true s13_T s13_t 5 s13_D5 s13_G6x0 = true := rfl
noncomputable def s13_D6 : BTree StP := (BL s13_G6x0)
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := (LL s13_B s13_W s13_I5 s13_G6x0_ok)
noncomputable def s13_G7x0 : List StP := [([w53,w62,w66,w80,w89],[2,10,1,5,11,6,7,8,4,9,14,63,62,64,61,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G7x0_ok : K true s13_T s13_t 6 s13_D6 s13_G7x0 = true := rfl
noncomputable def s13_D7 : BTree StP := (BL s13_G7x0)
theorem s13_I7 : LevelNT true s13_T 7 s13_D7 := (LL s13_B s13_W s13_I6 s13_G7x0_ok)
theorem s13_L : LowN true s13_R s13_T 8 := lowSearchT s13_B s13_I7 0 rfl
def s14_T : Nat := 0x3dfc3dfc3dfc3dfc
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_slice : SliceN true s14_R s14_T (0x0000000000005555,5,[1,2,3]) := mkSlice (w := 0) s14_B s0_B s0_L rfl
theorem s14_L : LowN true s14_R s14_T 6 := lowProjected (k := 5) s14_B s14_slice (by decide)
def s15_T : Nat := 0x9a9a9a9a9a9a9a9a
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s15_B s3_B s3_L rfl
theorem s15_L : LowN true s15_R s15_T 4 := lowProjected (k := 3) s15_B s15_slice (by decide)
def s16_T : Nat := 0x83cc83cc83cc83cc
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,8,12),(3,0,8)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x000000000000aaaa,4,[1,2,3]),(0x0000000000000505,3,[1,3]),(0x000000000000ff00,4,[1,2,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_Y : ∀ q ∈ s16_Z, SliceN true s16_R s16_T q := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s16_B s15_B s15_L rfl,mkSlice (w := 0) s16_B s3_B s3_L rfl,phaseSlice (w := 8) (flip := true) s8_B s8_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s16_t : Tabs := (3,7,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RL (3,1)) (RL (8,12))) (RN (RL (6,14)) (RL (15,14)))) (RN (RN (RL (3,11)) (RL (15,11))) (RL (8,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s16_D4 : BTree StP := BL []
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := levelEmpty
noncomputable def s16_G5x0 : List StP := [([w53,w62,w66,w80],[1,5,2,6,7,4,3,9,10,8])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x0_ok : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
noncomputable def s16_D5 : BTree StP := (BL s16_G5x0)
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_G5x0_ok)
theorem s16_L : LowN true s16_R s16_T 6 := lowSearchT s16_B s16_I5 0 rfl
def s17_T : Nat := 0x9898989898989898
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x00000000000000f0,3,[0,1]) := phaseSlice (w := 4) (flip := true) s3_B s3_L rfl
theorem s17_L : LowN true s17_R s17_T 4 := lowProjected (k := 3) s17_B s17_slice (by decide)
def s18_T : Nat := 0x99b899b899b899b8
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x0000000000003333,3,[2,3,0]),(0x00000000000000ff,3,[0,2,1]),(0x0000000000000f00,3,[0,1]),(0x000000000000f0f0,4,[3,1,0]),(0x0000000000000f0f,4,[0,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_Y : ∀ q ∈ s18_Z, SliceN true s18_R s18_T q := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s18_B s11_B s11_L rfl,mkSlice (w := 0) s18_B s6_B s6_L rfl,phaseSlice (w := 8) (flip := true) s3_B s3_L rfl,phaseSlice (w := 4) (flip := true) s4_B s4_L rfl,mkSlice (w := 0) s18_B s17_B s17_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[(1,1,2)]))) (RN (RL (2,[])) (RL (4,[(3,1,2)])))) (RN (RN (RL (1,[])) (RL (3,[(2,0,1)]))) (RL (3,[]))))
def s18_t : Tabs := (7,14,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RL (3,1)) (RL (3,9))) (RN (RL (5,13)) (RL (8,10)))) (RN (RN (RL (4,6)) (RL (5,6))) (RL (8,9)))) (RN (RN (RN (RL (4,0)) (RL (3,0))) (RN (RL (8,0)) (RL (11,13)))) (RN (RN (RL (5,1)) (RL (7,6))) (RL (3,2))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s18_D3 : BTree StP := BL []
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := levelEmpty
noncomputable def s18_G4x0 : List StP := [([w53,w62,w63,w66,w80],[2,6,5,4,1,11,8,7,3,14,9]),([w31,w53,w62,w66,w80],[2,6,5,4,3,13,7,1,8,10]),([w32,w53,w62,w66],[8,2,7,6,1,5,3,9,4,20,16,19,21])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G4x0_ok : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
noncomputable def s18_D4 : BTree StP := (BL s18_G4x0)
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_G4x0_ok)
noncomputable def s18_G5x0 : List StP := [([w53,w62,w66,w80],[3,12,2,7,6,1,5,4,17,15,18,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x0_ok : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
noncomputable def s18_D5 : BTree StP := (BL s18_G5x0)
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LL s18_B s18_W s18_I4 s18_G5x0_ok)
theorem s18_L : LowN true s18_R s18_T 6 := lowSearchT s18_B s18_I5 0 rfl
def s19_T : Nat := 0xaefcaefcaefcaefc
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x0000000000005555,3,[1,2,3]),(0x0000000000003333,3,[0,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_Y : ∀ q ∈ s19_Z, SliceN true s19_R s19_T q := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s19_B s11_B s11_L rfl,mkSlice (w := 0) s19_B s6_B s6_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s19_t : Tabs := (2,14,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RL (2,0)) (RL (3,1))) (RN (RL (9,8)) (RL (11,12)))) (RN (RN (RL (4,12)) (RL (6,14))) (RL (10,14)))) (RN (RN (RN (RL (4,0)) (RL (5,1))) (RN (RL (10,8)) (RL (15,14)))) (RN (RN (RL (9,1)) (RL (10,12))) (RL (2,1))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s19_D2 : BTree StP := BL []
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := levelEmpty
noncomputable def s19_G3x0 : List StP := [([w38,w62,w66,w80],[1,2,7,6,3]),([w53,w66,w73,w80],[5,3,4,13,12,8,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G3x0_ok : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := rfl
noncomputable def s19_D3 : BTree StP := (BL s19_G3x0)
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_G3x0_ok)
noncomputable def s19_G4x0 : List StP := [([w53,w62,w66,w80],[1,5,2,3,14,4,7,11,9,10,6,15,16,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G4x0_ok : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
noncomputable def s19_D4 : BTree StP := (BL s19_G4x0)
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_G4x0_ok)
theorem s19_L : LowN true s19_R s19_T 5 := lowSearchT s19_B s19_I4 0 rfl
def s20_T : Nat := 0xaad8aad8aad8aad8
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_slice : SliceN true s20_R s20_T (0x0000000000003333,4,[0,3,2]) := mkSlice (w := 0) s20_B s17_B s17_L rfl
theorem s20_L : LowN true s20_R s20_T 5 := lowProjected (k := 4) s20_B s20_slice (by decide)
def s21_T : Nat := 0x0afe0afe0afe0afe
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x0000000000003333,3,[0,2,3]) := mkSlice (w := 0) s21_B s11_B s11_L rfl
theorem s21_L : LowN true s21_R s21_T 4 := lowProjected (k := 3) s21_B s21_slice (by decide)
def s22_T : Nat := 0x1a1a1a1a1a1a1a1a
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_slice : SliceN true s22_R s22_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s22_B s3_B s3_L rfl
theorem s22_L : LowN true s22_R s22_T 4 := lowProjected (k := 3) s22_B s22_slice (by decide)
def s23_T : Nat := 0x98aa98aa98aa98aa
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0x0000000000003333,4,[2,0,3]) := mkSlice (w := 0) s23_B s4_B s4_L rfl
theorem s23_L : LowN true s23_R s23_T 5 := lowProjected (k := 4) s23_B s23_slice (by decide)
def s24_T : Nat := 0x0aaaf7e40aaaf7e4
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8),(4,1,17)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0x0000000033333333,6,[0,3,2,4]),(0x00000000aaaaaaaa,6,[1,2,4,3]),(0x00000000cccccccc,6,[3,4,2,0]),(0x000000000f0f0f0f,6,[0,4,3,1]),(0x000000000000ffff,5,[2,3,1,0]),(0x000000000f000f00,4,[1,4,0]),(0x00000000000f000f,4,[0,4,1]),(0x0000000022222222,5,[2,3,4]),(0x0000000000ff00ff,5,[0,2,1,4]),(0x00000000f0f0f0f0,4,[0,1,3,4]),(0x0000000000cc00cc,4,[4,2,0]),(0x00000000aa00aa00,4,[2,4,1]),(0x00000000ff00ff00,5,[4,2,1,0]),(0x0000000000000f0f,3,[3,1,0]),(0x00000000cc00cc00,4,[4,2,0]),(0x00000000000000ff,3,[2,1,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_Y : ∀ q ∈ s24_Z, SliceN true s24_R s24_T q := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s24_B s1_B s1_L rfl,mkSlice (w := 1) s24_B s14_B s14_L rfl,phaseSlice (w := 2) (flip := true) s16_B s16_L rfl,mkSlice (w := 0) s24_B s18_B s18_L rfl,mkSlice (w := 0) s24_B s19_B s19_L rfl,phaseSlice (w := 8) (flip := true) s4_B s4_L rfl,mkSlice (w := 0) s24_B s17_B s17_L rfl,mkSlice (w := 1) s24_B s0_B s0_L rfl,mkSlice (w := 0) s24_B s20_B s20_L rfl,mkSlice (w := 4) s24_B s21_B s21_L rfl,phaseSlice (w := 2) (flip := true) s22_B s22_L rfl,phaseSlice (w := 9) (flip := true) s17_B s17_L rfl,phaseSlice (w := 8) (flip := true) s23_B s23_L rfl,mkSlice (w := 0) s24_B s11_B s11_L rfl,phaseSlice (w := 10) (flip := true) s15_B s15_L rfl,mkSlice (w := 0) s24_B s6_B s6_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(0,0,3)]))) (RL (3,[(0,0,1),(3,4,2)]))) (RN (RN (RL (8,[(2,0,1)])) (RL (0,[(3,2,3),(3,4,1)]))) (RL (3,[(0,1,2)])))) (RN (RN (RN (RL (5,[(1,0,1)])) (RL (12,[(3,0,2)]))) (RL (3,[(3,0,1)]))) (RN (RL (3,[(1,0,1)])) (RL (4,[]))))) (RN (RN (RN (RN (RL (2,[(0,2,3)])) (RL (7,[(3,0,2)]))) (RL (7,[(2,0,2)]))) (RN (RN (RL (10,[(3,1,2)])) (RL (0,[(0,1,3)]))) (RL (2,[(3,2,3),(0,0,1)])))) (RN (RN (RN (RL (6,[])) (RL (7,[(1,1,2)]))) (RL (1,[(1,2,3)]))) (RN (RL (2,[(3,0,3),(3,2,3)])) (RL (8,[(1,1,3)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,3)]))) (RL (0,[(2,0,1),(2,0,2)]))) (RN (RN (RL (4,[(3,0,3)])) (RL (0,[(3,2,3)]))) (RL (3,[(2,0,2)])))) (RN (RN (RN (RL (3,[(3,1,3)])) (RL (5,[(2,0,1)]))) (RL (14,[(3,1,2)]))) (RN (RL (3,[(2,0,1)])) (RL (12,[(1,0,2)]))))) (RN (RN (RN (RN (RL (1,[(1,0,2)])) (RL (2,[(1,1,2)]))) (RL (1,[(1,1,2),(0,1,2)]))) (RN (RN (RL (11,[])) (RL (2,[(0,0,1),(3,4,3)]))) (RL (8,[])))) (RN (RN (RN (RL (0,[(2,0,2)])) (RL (0,[(1,2,3),(0,4,0)]))) (RL (7,[(2,1,2)]))) (RN (RL (1,[(1,1,2)])) (RL (14,[]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (15,[]))) (RL (3,[(0,0,1)]))) (RN (RN (RL (7,[(3,0,1),(1,3,2)])) (RL (2,[(2,1,2),(3,4,0)]))) (RL (3,[(1,0,2)])))) (RN (RN (RN (RL (6,[(1,1,2)])) (RL (6,[(3,1,2)]))) (RL (1,[(0,1,2)]))) (RN (RL (1,[(2,2,3),(3,4,1)])) (RL (8,[(1,2,3)]))))) (RN (RN (RN (RN (RL (3,[(1,1,3)])) (RL (10,[(1,0,1)]))) (RL (13,[]))) (RN (RN (RL (7,[(3,0,1)])) (RL (2,[(0,0,1)]))) (RL (1,[(3,2,3)])))) (RN (RN (RN (RL (5,[])) (RL (1,[(2,2,3),(1,4,1)]))) (RL (3,[(3,1,2)]))) (RN (RL (7,[(0,0,1)])) (RL (10,[])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (2,[(3,1,3)]))) (RL (1,[(2,1,2)]))) (RN (RN (RL (9,[])) (RL (2,[(2,1,2)]))) (RL (2,[(3,2,3),(0,0,1),(3,5,3)])))) (RN (RN (RN (RL (7,[])) (RL (0,[(1,2,3)]))) (RL (1,[(0,2,3)]))) (RN (RL (12,[(3,1,3)])) (RL (1,[(3,1,3)]))))) (RN (RN (RN (RN (RL (4,[(0,0,3)])) (RL (7,[(1,0,1)]))) (RL (7,[(1,0,2)]))) (RN (RN (RL (3,[(3,0,2)])) (RL (2,[(3,0,1)]))) (RL (12,[])))) (RN (RN (RN (RL (2,[(3,2,3)])) (RL (3,[(1,1,2)]))) (RL (11,[(1,1,2)]))) (RN (RL (1,[(3,1,2)])) (RL (2,[(0,1,3)]))))))))
def s24_t : Tabs := (88,77,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RN (RN (RN (RN (RL (8,0)) (RL (2,20))) (RL (2,4))) (RN (RL (21,29)) (RL (10,24)))) (RN (RN (RN (RL (17,1)) (RL (19,31))) (RL (9,24))) (RN (RL (6,22)) (RL (17,11))))) (RN (RN (RN (RN (RL (25,29)) (RL (12,24))) (RL (6,18))) (RN (RL (25,24)) (RL (5,3)))) (RN (RN (RN (RL (13,29)) (RL (27,26))) (RL (19,18))) (RN (RL (21,20)) (RL (21,3)))))) (RN (RN (RN (RN (RN (RL (9,11)) (RL (9,3))) (RL (8,16))) (RN (RL (6,4)) (RL (27,31)))) (RN (RN (RN (RL (5,4)) (RL (21,31))) (RL (12,28))) (RN (RL (17,3)) (RL (19,3))))) (RN (RN (RN (RN (RL (9,1)) (RL (17,18))) (RL (2,11))) (RN (RL (7,3)) (RL (8,4)))) (RN (RN (RL (2,3)) (RL (6,0))) (RN (RL (9,29)) (RL (27,29))))))) (RN (RN (RN (RN (RN (RN (RL (2,0)) (RL (8,28))) (RL (7,11))) (RN (RL (23,31)) (RL (13,1)))) (RN (RN (RN (RL (17,16)) (RL (21,24))) (RL (10,16))) (RN (RL (12,0)) (RL (17,24))))) (RN (RN (RN (RN (RL (2,18)) (RL (14,16))) (RL (6,20))) (RN (RL (2,16)) (RL (7,16)))) (RN (RN (RL (15,11)) (RL (2,26))) (RN (RL (27,11)) (RL (23,22)))))) (RN (RN (RN (RN (RN (RL (5,1)) (RL (10,26))) (RL (12,4))) (RN (RL (23,18)) (RL (2,22)))) (RN (RN (RN (RL (8,24)) (RL (25,11))) (RL (12,29))) (RN (RL (25,16)) (RL (19,11))))) (RN (RN (RN (RN (RL (5,0)) (RL (17,29))) (RL (5,16))) (RN (RL (21,16)) (RL (15,29)))) (RN (RN (RL (10,11)) (RL (6,16))) (RN (RL (21,18)) (RL (2,1)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s24_D3 : BTree StP := BL []
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := levelEmpty
noncomputable def s24_G4x0 : List StP := [([w14,w25,w62,w89,w103],[39,2,8,28,24,4,32,42,35,1,6,106]),([w2,w14,w62,w71,w80],[2,8,4,16,6,12,3,41,32,40,7]),([w14,w25,w26,w62,w89],[8,2,6,9,7,3,32,39])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G4x0_ok : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := rfl
noncomputable def s24_D4 : BTree StP := (BL s24_G4x0)
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LL s24_B s24_W s24_I3 s24_G4x0_ok)
noncomputable def s24_G5x0 : List StP := [([w14,w25,w62,w70,w89],[12,9,2,7,28,39,20,1,74,3,98,105,106,107,0]),([w9,w14,w25,w62,w89],[9,6,2,16,3,8,20,28,7,1,98,105,124,0]),([w15,w25,w62,w80,w89],[8,21,23,2,1,6,3,9,7,20,12,96,127,129,128]),([w25,w51,w62,w80,w89],[12,9,2,16,1,18,8,5,20,3,98,124,81,100]),([w6,w51,w62,w66,w80,w89],[2,4,1,10,5,16,6,14,3,12,39,41,71,7,44,81])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G5x0_ok : K true s24_T s24_t 4 s24_D4 s24_G5x0 = true := rfl
noncomputable def s24_G5x1 : List StP := [([w25,w53,w80,w89,w93,w100],[1,2,3,7,27,8,24,10,61,5,4,57,22,9]),([w2,w25,w53,w80,w89,w100],[1,2,3,7,22,4,27,10,5,54,8,42,12,115,96]),([w53,w66,w80,w89,w93,w100],[10,7,11,5,2,1,3,27,26,61,4,47,57,22,9,84]),([w2,w53,w66,w80,w89,w100],[1,2,10,11,7,3,22,15,4,27,55,26,48,65,33,47,42,12]),([w25,w53,w80,w89,w100,w102],[1,5,11,2,48,3,7,54,70,55,26,69,22,33,47,115]),([w53,w66,w67,w80,w89,w100],[11,7,10,4,38,2,1,22,19,5,34,42,67,12])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G5x1_ok : K true s24_T s24_t 4 s24_D4 s24_G5x1 = true := rfl
noncomputable def s24_G5x2 : List StP := [([w2,w53,w62,w71,w80],[2,1,3,6,13,7,8,4,14,20,18,15,31,96,97,116,0]),([w2,w45,w53,w62,w80,w89],[2,7,3,1,6,13,31,8,85])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G5x2_ok : K true s24_T s24_t 4 s24_D4 s24_G5x2 = true := rfl
noncomputable def s24_G5x3 : List StP := [([w25,w53,w62,w80,w89,0xffff0a00ffff0a00],[2,1,3,17,4,5,8,24,15,76,6,95]),([w23,w53,w62,w80,w89,w93],[2,3,9,30,8,1,10,21,7,14,58,50,4,6]),([w53,w62,w70,w80,w89,w93],[2,8,7,5,3,9,10,4,28,63,27,1,31,60,34,6,102,103]),([w14,w24,w25,w62,w80,w89],[2,8,1,4,6,16,12,32,7,40,21,9,41,3,94,105,106,112]),([w14,w25,w62,w80,w89,w93],[2,8,1,3,9,24,21,30,32,7,28,41,4,6,102,105,94]),([w28,w53,w62,w80,w89,w93],[8,2,21,3,9,30,4,1,5,14,50,26,6]),([w28,w52,w53,w62,w80,w89],[2,6,13,3,4,15,16,12,14,1,8,53,72,26,155])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G5x3_ok : K true s24_T s24_t 4 s24_D4 s24_G5x3 = true := rfl
noncomputable def s24_G5x4 : List StP := [([w25,w53,w62,w80,w89,w103],[2,7,4,8,5,24,17,3,15,12,49,6,93,92,0]),([w14,w25,w62,w71,w80,w89],[2,8,1,4,24,16,9,30,32,7,21,3,6,106,112,105,94,0]),([w25,w26,w53,w62,w80,w89],[2,7,9,3,6,17,8,4,16,79,81,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G5x4_ok : K true s24_T s24_t 4 s24_D4 s24_G5x4 = true := rfl
noncomputable def s24_G5x5 : List StP := [([w2,w53,w62,w70,w80,w89],[2,7,8,6,3,12,5,15,4,14,34,9,28,40,63,1,104]),([w25,w45,w62,w80,w89],[8,10,14,2,1,6,13,3,18,20,7,97,105,96]),([w25,w53,w62,0xf500ff00f500ff00,w89],[2,1,6,3,9,18,4,8,14,20,7,12,15,96,110,94]),([w25,w52,w62,w80,w89],[5,17,15,8,2,3,6,13,7,20,18,115,97,105]),([w2,w14,w25,w62,w80,w89],[2,8,1,3,6,21,12,4,9,32,7,40,28,94,105,104,0]),([w25,w53,w62,w80,0xff0a0a0aff0a0a0a,w89],[2,1,6,3,9,7,8,21,4,35,79,81]),([w25,w53,w62,w65,w89],[2,1,6,3,9,18,4,8,14,20,7,66,15,96,123,94])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G5x5_ok : K true s24_T s24_t 4 s24_D4 s24_G5x5 = true := rfl
noncomputable def s24_D5 : BTree StP := (BN (BN (BN (BL s24_G5x0) (BL s24_G5x1)) (BL s24_G5x2)) (BN (BN (BN (BL s24_G5x3) (BL s24_G5x4)) (BL [])) (BL s24_G5x5)))
theorem s24_I5 : LevelNT true s24_T 5 s24_D5 := (LN (LN (LN (LL s24_B s24_W s24_I4 s24_G5x0_ok) (LL s24_B s24_W s24_I4 s24_G5x1_ok)) (LL s24_B s24_W s24_I4 s24_G5x2_ok)) (LN (LN (LN (LL s24_B s24_W s24_I4 s24_G5x3_ok) (LL s24_B s24_W s24_I4 s24_G5x4_ok)) levelEmpty) (LL s24_B s24_W s24_I4 s24_G5x5_ok)))
noncomputable def s24_G6x0 : List StP := [([w23,w25,w53,w62,w80,w89],[30,2,12,3,1,17,4,8,20,7,50,98,91,97,96,99,0]),([w25,w53,w62,w70,w80,w89],[12,2,9,4,15,8,20,1,98,100,107,101,81,93,96,0]),([w14,w25,w62,w80,w89],[4,9,2,8,6,3,20,1,21,7,120,81,89,0]),([w25,w28,w53,w62,w80,w89],[12,2,9,3,4,8,20,1,98,91,97,99,0]),([w6,w28,w53,w62,w66,w80,w89],[2,3,4,36,6,10,12,21,15,13,14,1,24,44,33,26,37,91,132,97])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G6x0_ok : K true s24_T s24_t 5 s24_D5 s24_G6x0 = true := rfl
noncomputable def s24_G6x1 : List StP := [([w53,w62,w66,w80,w89,0xffff00aaffff00aa],[29,23,2,16,1,14,5,124,91,140]),([0x0000aa000000aa00,w6,w53,w62,w66,w80,w89],[2,4,3,5,1,14,10,6,12,7,15,24,58,100,132,0]),([w6,w53,w62,w66,0xff005500ff005500,w80,w89],[2,5,4,10,6,3,12,21,15,24,33,1,100,132,145,144]),([w15,w53,w62,w66,w80,w89],[3,25,9,19,1,5,21,23,7,77,35,90,134,164,78,121,0]),([w51,w53,w62,w66,w80,w89],[25,14,3,4,1,2,17,16,5,124,90,139,122,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G6x1_ok : K true s24_T s24_t 5 s24_D5 s24_G6x1 = true := rfl
noncomputable def s24_G6x2 : List StP := [([w25,w53,w62,w74,w80,w89],[2,3,5,1,7,6,9,23,8,20,15,17,12,35,96,121,94,93,92,126,97,130,0]),([w9,w25,w53,w62,w80,w89],[2,14,6,3,9,5,8,1,15,17,20,98,100,97,123,124,0]),([w9,w14,w53,w62,w66,w89],[14,6,3,4,16,28,5,7,75,9,124,90,133,134,139,0]),([w6,w9,w53,w62,w66,w80,w89],[2,5,3,14,17,10,6,15,4,1,12,24,28,46,124,133,132,0]),([w53,w62,w66,0xff0fff00ff0fff00,w89],[2,25,11,4,16,13,23,1,18,100,157,134]),([w53,w62,w68,w80,w89],[11,37,19,4,13,15,1,23,73,91,100,134])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G6x2_ok : K true s24_T s24_t 5 s24_D5 s24_G6x2 = true := rfl
noncomputable def s24_G6x3 : List StP := [([w53,w66,w80,w89,w100,w102],[17,11,19,1,16,5,38,3,56,48,4,43,22,115,148,147,84,136,0]),([w7,w53,w66,w80,w89,w102],[1,17,11,2,16,43,19,3,5,38,10,117,88,143,134,150,151])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G6x3_ok : K true s24_T s24_t 5 s24_D5 s24_G6x3 = true := rfl
noncomputable def s24_G6x4 : List StP := [([w25,w53,w62,w80,w89,w93],[1,2,18,3,5,8,59,20,7,30,10,31,114,97,96,94,105,102,0]),([w53,w62,w66,w80,w89,w93],[1,18,2,11,45,51,59,3,30,21,31,6,114,102,132,133,97,96,0]),([w25,w53,w62,w66,w80,w89,w93],[2,1,3,9,7,11,29,5,27,60,97,102,118])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G6x4_ok : K true s24_T s24_t 5 s24_D5 s24_G6x4 = true := rfl
noncomputable def s24_G6x5 : List StP := [([w25,w30,w53,w62,w80,w89],[18,2,3,52,1,4,14,62,13,7,5,31,8,96,109,91,97,93,92,100,94,0]),([w2,w6,w53,w62,w66,w80,w89],[2,1,3,5,7,6,10,12,4,11,13,24,44,33,26,52,104,115,113,97]),([w53,w62,w65,w66,w89],[11,19,13,18,3,6,1,16,4,23,123,134,132,158,159,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G6x5_ok : K true s24_T s24_t 5 s24_D5 s24_G6x5 = true := rfl
noncomputable def s24_G6x6 : List StP := [([w25,w53,w62,w71,w80,w89],[2,1,18,8,20,9,4,3,14,30,7,15,5,6,96,119,93,92,118,113,97,105,94,0]),([w25,w53,w62,w66,w71,w80,w89],[2,1,17,9,3,11,29,7,4,27,97,118,102,93,92]),([w25,w53,w62,w80,w89,w102],[1,2,18,37,51,3,11,7,4,20,117,97,91,134,138,94,0]),([w53,w62,w66,0xfafaf0f0fafaf0f0,w80,w89],[2,15,1,6,13,18,3,5,29,16,4,97,111,134,78,80,132,133]),([w53,w62,w66,w67,w80,w89],[1,18,6,2,11,45,4,13,3,21,5,14,146,97,104,132,133,0]),([w6,w53,w62,w66,w67,w80,w89],[2,1,3,4,7,6,10,29,25,12,11,13,44,53,5,34,104,97]),([w6,w53,w62,w66,w80,w89,w102],[2,1,5,10,3,25,7,19,36,43,13,24,37,4,6,115,97]),([w28,w53,w62,w80,w89,w102],[16,2,10,4,13,37,3,1,19,147,91,97,143,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G6x6_ok : K true s24_T s24_t 5 s24_D5 s24_G6x6 = true := rfl
noncomputable def s24_G6x7 : List StP := [([w7,w53,w66,w80,w87,w89],[11,13,3,14,36,10,2,5,22,17,34,4,1,151,149,150,83]),([w7,w28,w53,w66,w80,w89],[11,43,19,36,3,22,14,1,17,26,152,99,143]),([w7,w53,w66,w80,w89,w106],[11,23,5,2,64,17,49,12,9,152,154,134]),([w7,w9,w53,w66,w80,w89],[16,4,14,10,3,11,17,22,12,5,151,124,134])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G6x7_ok : K true s24_T s24_t 5 s24_D5 s24_G6x7 = true := rfl
noncomputable def s24_G6x8 : List StP := [([w24,w25,w53,w62,w80,w89],[2,1,6,3,13,7,4,14,8,20,18,5,9,15,31,96,109,97,93,92,100,94,0]),([w2,w25,w53,w62,w80,w89],[2,1,3,7,6,13,5,8,18,4,9,10,20,117,97,96,105,94,113,0]),([w2,w53,w62,w66,w80,w89],[1,6,2,18,3,45,7,5,13,15,4,9,11,21,117,97,104,133,132,102,0]),([w52,w53,w62,w66,w80,w89],[17,5,6,13,19,3,15,1,16,18,11,4,51,115,108,78,80,133,132,156,0]),([w45,w53,w62,w66,w80,w89],[2,4,1,18,6,13,3,10,14,45,21,5,104,134,78,80,132,133,109,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G6x8_ok : K true s24_T s24_t 5 s24_D5 s24_G6x8 = true := rfl
noncomputable def s24_G6x9 : List StP := [([w44,w53,w80,w89,w100],[1,17,4,5,15,22,2,8,10,12,83,84,86,82,87,88]),([w25,w53,w80,w89,w100],[1,17,4,5,22,2,7,27,8,15,3,24,12,84,93,125,98,96,83,120,92,0]),([w25,w53,w66,w80,w89,w100],[1,17,22,2,3,11,27,7,29,38,19,12,83,93,125,98,96,86,88,0]),([w6,w53,w66,w80,w89,w100],[5,1,4,17,2,3,10,22,7,29,38,19,49,21,12,84,134,145,83,135,136,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G6x9_ok : K true s24_T s24_t 5 s24_D5 s24_G6x9 = true := rfl
noncomputable def s24_D6 : BTree StP := (BN (BN (BN (BN (BN (BL s24_G6x0) (BL s24_G6x1)) (BL s24_G6x2)) (BL s24_G6x3)) (BL [])) (BN (BN (BN (BL s24_G6x4) (BN (BL s24_G6x5) (BL s24_G6x6))) (BL s24_G6x7)) (BN (BL s24_G6x8) (BL s24_G6x9))))
theorem s24_I6 : LevelNT true s24_T 6 s24_D6 := (LN (LN (LN (LN (LN (LL s24_B s24_W s24_I5 s24_G6x0_ok) (LL s24_B s24_W s24_I5 s24_G6x1_ok)) (LL s24_B s24_W s24_I5 s24_G6x2_ok)) (LL s24_B s24_W s24_I5 s24_G6x3_ok)) levelEmpty) (LN (LN (LN (LL s24_B s24_W s24_I5 s24_G6x4_ok) (LN (LL s24_B s24_W s24_I5 s24_G6x5_ok) (LL s24_B s24_W s24_I5 s24_G6x6_ok))) (LL s24_B s24_W s24_I5 s24_G6x7_ok)) (LN (LL s24_B s24_W s24_I5 s24_G6x8_ok) (LL s24_B s24_W s24_I5 s24_G6x9_ok))))
noncomputable def s24_G7x0 : List StP := [([w44,w53,w62,w80,w89],[6,23,1,18,2,13,5,10,16,8,3,89,81,90,91,0]),([w25,w53,w62,w80,w89],[6,23,1,2,5,3,18,7,9,8,12,15,20,89,100,81,0]),([w25,w53,w62,w66,w80,w89],[6,1,2,18,3,7,9,25,11,62,33,89,81,91,90,97,134,100,0]),([0xaa00aa00aa00aa00,w53,w62,w66,w80,w89],[4,19,6,11,5,16,1,10,100,90,89,139]),([w14,w53,w62,w66,w80,w89],[25,14,2,4,9,21,16,1,15,5,91,89,80,134,140,0]),([w50,w53,w62,w66,w80,w89],[5,17,2,23,11,16,6,3,12,19,18,10,25,134,79,111,141,142,100,80,78,132,143,0]),([w6,w53,w62,w66,w80,w89],[1,23,5,2,6,3,18,7,10,29,25,21,19,89,100,104,134,132,0]),([w53,w62,w66,w80,w87,w89],[16,19,13,6,11,14,36,10,5,34,4,1,90,100,140,0]),([w28,w53,w62,w66,w80,w89],[19,11,13,6,4,10,3,14,1,36,26,91,139,137,143,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G7x0_ok : K true s24_T s24_t 6 s24_D6 s24_G7x0 = true := rfl
noncomputable def s24_G7x1 : List StP := [([w53,w62,w66,w74,w80,w89],[21,5,3,23,2,6,9,15,1,11,17,12,35,90,134,121,163,162,80,78,0]),([w53,w62,w66,w80,w89,w106],[11,19,4,17,12,5,10,35,1,6,91,100,140,134,132,0]),([w9,w53,w62,w66,w80,w89],[16,3,4,10,14,17,9,25,2,12,11,5,46,90,139,134,131,133,0]),([w18,w53,w62,w66,w80,w89],[2,10,4,13,23,68,15,17,6,11,1,46,100,91,134,80,78,81,165,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G7x1_ok : K true s24_T s24_t 6 s24_D6 s24_G7x1 = true := rfl
noncomputable def s24_G7x2 : List StP := [([w53,w66,w80,w89,w100],[15,4,1,17,5,22,56,11,2,10,3,19,12,80,140,139,83,84,134,78,0]),([w7,w53,w66,w80,w89],[23,1,12,11,5,16,17,2,3,13,9,19,22,10,89,88,134,80,0]),([w53,w62,w66,w80,w89,w102],[2,11,1,18,16,25,13,19,10,5,81,108,91,153,148,90,134,115,97,0]),([w30,w53,w62,w66,w80,w89],[10,18,19,1,3,25,4,16,13,14,5,11,134,81,160,161,109,90,91,80,78,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G7x2_ok : K true s24_T s24_t 6 s24_D6 s24_G7x2 = true := rfl
noncomputable def s24_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s24_G7x0) (BL [])) (BL [])) (BL s24_G7x1)) (BL [])) (BL [])) (BL s24_G7x2))
theorem s24_I7 : LevelNT true s24_T 7 s24_D7 := (LN (LN (LN (LN (LN (LN (LL s24_B s24_W s24_I6 s24_G7x0_ok) levelEmpty) levelEmpty) (LL s24_B s24_W s24_I6 s24_G7x1_ok)) levelEmpty) levelEmpty) (LL s24_B s24_W s24_I6 s24_G7x2_ok))
noncomputable def s24_G8x0 : List StP := [([w53,w62,w66,w80,w89],[2,11,4,1,18,6,13,16,14,3,10,19,5,78,80,79,81,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G8x0_ok : K true s24_T s24_t 7 s24_D7 s24_G8x0 = true := rfl
noncomputable def s24_D8 : BTree StP := (BL s24_G8x0)
theorem s24_I8 : LevelNT true s24_T 8 s24_D8 := (LL s24_B s24_W s24_I7 s24_G8x0_ok)
theorem s24_L : LowN true s24_R s24_T 9 := lowSearchT s24_B s24_I8 0 rfl
def s25_T : Nat := 0x07e207e207e207e2
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0x0000000000005555,4,[1,3,2]),(0x000000000000cccc,4,[2,0,3]),(0x0000000000000f0f,3,[3,0,1]),(0x0000000000003333,3,[0,3,2]),(0x00000000000000ff,3,[2,0,1]),(0x000000000000aaaa,3,[3,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_Y : ∀ q ∈ s25_Z, SliceN true s25_R s25_T q := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s25_B s4_B s4_L rfl,mkSlice (w := 2) s25_B s22_B s22_L rfl,mkSlice (w := 0) s25_B s11_B s11_L rfl,mkSlice (w := 0) s25_B s11_B s11_L rfl,mkSlice (w := 0) s25_B s6_B s6_L rfl,phaseSlice (w := 1) (flip := true) s6_B s6_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[(3,1,2)]))) (RL (4,[]))) (RN (RL (2,[])) (RL (1,[(1,0,1)])))) (RN (RN (RL (1,[])) (RL (5,[]))) (RN (RL (3,[])) (RL (0,[(0,0,2)])))))
def s25_t : Tabs := (9,38,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (7,13))) (RL (7,11))) (RN (RL (10,11)) (RL (8,13)))) (RN (RN (RN (RL (5,4)) (RL (8,11))) (RL (1,4))) (RN (RL (1,13)) (RL (1,11))))) (RN (RN (RN (RN (RL (6,4)) (RL (8,2))) (RL (6,0))) (RN (RL (7,3)) (RL (10,3)))) (RN (RN (RL (8,0)) (RL (6,3))) (RN (RL (9,13)) (RL (5,3)))))) (RN (RN (RN (RN (RN (RL (8,12)) (RL (7,14))) (RL (10,14))) (RN (RL (6,2)) (RL (9,12)))) (RN (RN (RN (RL (5,13)) (RL (8,14))) (RL (1,12))) (RN (RL (5,12)) (RL (5,0))))) (RN (RN (RN (RN (RL (1,3)) (RL (8,4))) (RL (7,15))) (RN (RL (6,14)) (RL (1,2)))) (RN (RN (RL (9,11)) (RL (6,12))) (RN (RL (10,2)) (RL (6,15))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s25_D2 : BTree StP := BL []
theorem s25_I2 : LevelNT true s25_T 2 s25_D2 := levelEmpty
noncomputable def s25_G3x0 : List StP := [([w17,w29,w53,w62],[5,4,3,11,10,30,13,1]),([w28,w53,w62,w81],[1,19,8,25,2,17,22,10])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G3x0_ok : K true s25_T s25_t 2 s25_D2 s25_G3x0 = true := rfl
noncomputable def s25_D3 : BTree StP := (BL s25_G3x0)
theorem s25_I3 : LevelNT true s25_T 3 s25_D3 := (LL s25_B s25_W s25_I2 s25_G3x0_ok)
noncomputable def s25_G4x0 : List StP := [([w53,w62,w66,w69,w80],[1,4,12,3,7,5,14,11]),([w53,w62,w66,w80,0xff44ff44ff44ff44],[1,4,2,11,9,8,6]),([w53,0xc8c8c8c8c8c8c8c8,w66,w80],[1,3,8,2,11,12,6,5,7,42,44,46]),([0x00fa00fa00fa00fa,w53,w62,w66,w80],[9,5,8,2,11,4,6]),([w53,w62,w66,w80,0xff50ff50ff50ff50],[1,3,11,2,9,4,8,6]),([w53,w62,w64,w66,w84],[3,4,10,11,6,14,1,33,13,12,39]),([w17,w53,w62,w66,w84],[4,3,27,7,6,2,14,10,22,1,39,0]),([w29,w53,w62,w66,w80],[5,9,3,6,4,11,7,24,10,39,0]),([0x88cc88cc88cc88cc,w53,w66,w80],[1,3,8,2,11,6,7,20,5,42,43]),([w53,w62,w66,0xf5f0f5f0f5f0f5f0,w80],[1,3,12,4,5,14,29,10,36,2,7,39]),([w17,w38,w53,w62,w66],[4,3,1,5,7,12,10,27,35,2,13]),([w62,0xeaeaeaeaeaeaeaea,w66,w80],[1,4,2,23,6,9,7,12,8,5,42,45]),([w53,w62,w66,w80,0xffc0ffc0ffc0ffc0],[1,4,2,9,8,21,12,31,17,10,6,40]),([w28,w53,w61,w62,w80],[1,8,4,10,12,13,25,2,18,7,23,37,19]),([w53,w62,w66,w80,w81],[1,8,3,2,9,21,16,10,6,40,0]),([w27,w53,w62,w64,w80],[1,9,16,7,2,4,18,26,19,13,40]),([w27,w28,w53,w62,w80],[1,9,10,19,2,13,4,38,7,24,40,0]),([w53,w62,w66,0xfcf0fcf0fcf0fcf0,w80],[1,3,12,4,7,5,14,10]),([0xaaeeaaeeaaeeaaee,w62,w66,w80],[1,28,2,10,7,32,9,5,8,42,47]),([w53,w62,w66,0xf0fcf0fcf0fcf0fc,w80],[1,8,3,12,5,7,14,2]),([w62,w66,0xfaaafaaafaaafaaa,w80],[4,26,10,1,14,9,3,7,34,8,5]),([0x0ccc0ccc0ccc0ccc,w53,w66,w80],[1,3,8,2,11,6,16,9,5]),([w53,w62,w66,w80,w87],[1,3,4,5,12,6,17,2,10,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x0_ok : K true s25_T s25_t 3 s25_D3 s25_G4x0 = true := rfl
noncomputable def s25_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s25_G4x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := (LN (LN (LN (LN (LN (LN (LL s25_B s25_W s25_I3 s25_G4x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s25_G5x0 : List StP := [([w34,w53,w62,w66,w80],[11,6,12,2,1,4,10,5,7,3,42,40,39,41,43,44,0]),([w53,w62,w66,w72,w80],[3,12,8,7,5,11,15,1,44,39,40,42,43,0]),([w36,w53,w62,w66,w80],[4,6,3,12,11,1,15,9,8,5,41,39,40,42,43,0]),([w53,w62,w66,w80,w84],[3,8,10,2,9,6,20,1,44,39,42,40,41,0]),([w38,w53,w62,w66,w80],[4,10,2,1,6,3,11,5,20,9,43,39,40,42,41,47,0]),([w53,w61,w62,w66,w80],[1,12,7,4,2,9,15,6,8,3,41,40,39,44,46,43,0]),([w27,w53,w62,w66,w80],[1,6,16,9,2,3,15,5,4,42,40,39,44,43,0]),([w53,0xcc00cc00cc00cc00,w62,w66,w80],[1,10,9,18,3,7,4,6,11,5,2,8,43,40,39,44,41,0]),([0x00cc00cc00cc00cc,w53,w62,w66,w80],[1,2,11,9,8,7,6,5,4,42,40,39,44,41,0]),([w53,w62,w64,w66,w80],[1,3,8,10,7,9,11,5,16,2,6,17,43,41,39,40,44,42,0]),([w53,w62,w66,w80,w87],[1,3,4,9,2,12,6,5,15,18,8,17,41,43,39,44,42,40]),([w17,w53,w62,w66,w80],[1,4,3,5,7,2,9,16,8,10,6,15,18,13,41,39,44,40,42,43,0]),([w28,w53,w62,w66,w80],[1,4,9,8,10,12,3,6,11,5,2,7,13,43,39,44,40,42,41,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x0_ok : K true s25_T s25_t 4 s25_D4 s25_G5x0 = true := rfl
noncomputable def s25_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s25_G5x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := (LN (LN (LN (LN (LN (LN (LL s25_B s25_W s25_I4 s25_G5x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s25_G6x0 : List StP := [([w53,w62,w66,w80],[1,3,8,10,12,9,2,6,11,5,7,39,40,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x0_ok : K true s25_T s25_t 5 s25_D5 s25_G6x0 = true := rfl
noncomputable def s25_D6 : BTree StP := (BL s25_G6x0)
theorem s25_I6 : LevelNT true s25_T 6 s25_D6 := (LL s25_B s25_W s25_I5 s25_G6x0_ok)
theorem s25_L : LowN true s25_R s25_T 7 := lowSearchT s25_B s25_I6 0 rfl
def s26_T : Nat := 0x8bf88bf88bf88bf8
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0x0000000000000f0f,3,[0,3,1]),(0x0000000000001111,3,[2,3]),(0x000000000000ff00,3,[2,1,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_Y : ∀ q ∈ s26_Z, SliceN true s26_R s26_T q := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s26_B s6_B s6_L rfl,mkSlice (w := 0) s26_B s3_B s3_L rfl,phaseSlice (w := 8) (flip := true) s11_B s11_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s26_t : Tabs := (3,14,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RN (RL (3,1)) (RL (4,12))) (RN (RL (8,12)) (RL (15,13)))) (RN (RN (RL (8,0)) (RL (5,13))) (RL (4,1)))) (RN (RN (RN (RL (3,2)) (RL (5,1))) (RN (RL (4,0)) (RL (15,14)))) (RN (RN (RL (8,10)) (RL (11,10))) (RL (4,2))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s26_D3 : BTree StP := BL []
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := levelEmpty
noncomputable def s26_G4x0 : List StP := [([w28,w53,w62,w66,w80],[2,1,4,12,6,5,3,7,8,9,15])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G4x0_ok : K true s26_T s26_t 3 s26_D3 s26_G4x0 = true := rfl
noncomputable def s26_D4 : BTree StP := (BL s26_G4x0)
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := (LL s26_B s26_W s26_I3 s26_G4x0_ok)
noncomputable def s26_G5x0 : List StP := [([w53,w62,w66,w80],[4,10,11,1,3,2,14,13,5,16,15,17,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G5x0_ok : K true s26_T s26_t 4 s26_D4 s26_G5x0 = true := rfl
noncomputable def s26_D5 : BTree StP := (BL s26_G5x0)
theorem s26_I5 : LevelNT true s26_T 5 s26_D5 := (LL s26_B s26_W s26_I4 s26_G5x0_ok)
theorem s26_L : LowN true s26_R s26_T 6 := lowSearchT s26_B s26_I5 0 rfl
def s27_T : Nat := 0x0bfa0bfa0bfa0bfa
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0x0000000000003333,4,[0,2,3]) := mkSlice (w := 0) s27_B s5_B s5_L rfl
theorem s27_L : LowN true s27_R s27_T 5 := lowProjected (k := 4) s27_B s27_slice (by decide)
def s28_T : Nat := 0xaefaaefaaefaaefa
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_slice : SliceN true s28_R s28_T (0x0000000000005555,4,[1,2,3]) := mkSlice (w := 0) s28_B s4_B s4_L rfl
theorem s28_L : LowN true s28_R s28_T 5 := lowProjected (k := 4) s28_B s28_slice (by decide)
def s29_T : Nat := 0x009bba98009bba98
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,0,16)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0x0000000033333333,7,[2,0,3,4]),(0x000000000f0f0f0f,6,[0,1,4,3]),(0x00000000f0f0f0f0,6,[4,3,1,0]),(0x0000000000ff00ff,6,[0,1,4,2]),(0x00000000aaaaaaaa,5,[1,2,3,4]),(0x0000000000ff0000,4,[2,1,0]),(0x000000000000ffff,5,[0,3,2,1]),(0x00000000ffff0000,5,[3,2,1,0]),(0x00000000000000ff,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_Y : ∀ q ∈ s29_Z, SliceN true s29_R s29_T q := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s29_B s25_B s25_L rfl,mkSlice (w := 0) s29_B s7_B s7_L rfl,phaseSlice (w := 4) (flip := true) s26_B s26_L rfl,mkSlice (w := 0) s29_B s18_B s18_L rfl,mkSlice (w := 1) s29_B s27_B s27_L rfl,phaseSlice (w := 16) (flip := true) s4_B s4_L rfl,mkSlice (w := 0) s29_B s20_B s20_L rfl,phaseSlice (w := 16) (flip := true) s28_B s28_L rfl,mkSlice (w := 0) s29_B s17_B s17_L rfl,by simp⟩
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (2,[(1,0,1)]))) (RL (6,[(2,0,1)]))) (RN (RL (5,[])) (RL (2,[(1,0,3)])))) (RN (RN (RL (0,[(1,1,2)])) (RL (1,[(0,0,2)]))) (RN (RL (2,[(3,1,3)])) (RL (2,[(3,0,3)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (1,[(2,2,3)]))) (RL (0,[(2,1,3)]))) (RN (RL (0,[(2,1,2)])) (RL (2,[(1,0,3),(2,4,1)])))) (RN (RN (RL (2,[(1,1,3)])) (RL (0,[(1,1,3)]))) (RN (RL (8,[])) (RL (0,[(1,2,3)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(3,2,3)]))) (RL (0,[(3,2,3),(2,1,2)]))) (RN (RL (6,[])) (RL (1,[(1,0,2),(2,4,3)])))) (RN (RN (RL (1,[(1,0,3)])) (RL (2,[(0,0,3)]))) (RN (RL (7,[])) (RL (0,[(3,1,3)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (2,[(2,0,1)]))) (RL (0,[(0,1,3)]))) (RN (RL (1,[(2,0,3)])) (RL (1,[(2,0,2)])))) (RN (RN (RL (4,[])) (RL (1,[(1,0,2)]))) (RN (RL (0,[(1,1,3),(2,4,2)])) (RL (1,[(1,2,3)])))))))
def s29_t : Tabs := (36,35,s29_C.map (mkCut true s29_Z),(RN (RN (RN (RN (RN (RN (RL (3,1)) (RL (13,21))) (RL (16,18))) (RN (RL (12,14)) (RL (20,21)))) (RN (RN (RL (13,5)) (RL (11,27))) (RN (RL (9,1)) (RL (7,21))))) (RN (RN (RN (RN (RL (16,24)) (RL (23,21))) (RL (3,18))) (RN (RL (4,0)) (RL (4,8)))) (RN (RN (RL (4,6)) (RL (15,6))) (RN (RL (9,8)) (RL (11,10)))))) (RN (RN (RN (RN (RN (RL (12,28)) (RL (17,25))) (RL (19,27))) (RN (RL (19,18)) (RL (3,27)))) (RN (RN (RL (12,8)) (RL (13,29))) (RN (RL (3,2)) (RL (9,0))))) (RN (RN (RN (RL (17,21)) (RL (4,21))) (RN (RL (4,5)) (RL (4,28)))) (RN (RN (RL (9,25)) (RL (17,1))) (RN (RL (16,0)) (RL (12,6))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s29_D5 : BTree StP := BL []
theorem s29_I5 : LevelNT true s29_T 5 s29_D5 := levelEmpty
noncomputable def s29_G6x0 : List StP := [([w14,w18,w53,w62,w66,w89],[7,11,1,13,30,4,23,5,16,44,52,53]),([w19,w53,w62,w66,w89],[18,23,11,4,28,10,7,1,24,5,51,49,43,61,62])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_G6x0_ok : K true s29_T s29_t 5 s29_D5 s29_G6x0 = true := rfl
noncomputable def s29_D6 : BTree StP := (BL s29_G6x0)
theorem s29_I6 : LevelNT true s29_T 6 s29_D6 := (LL s29_B s29_W s29_I5 s29_G6x0_ok)
noncomputable def s29_G7x0 : List StP := [([w53,w62,w66,w80,w84,w89],[7,11,16,2,18,17,15,5,4,3,43,39,40,42,41,44,45]),([w14,w53,w62,w66,w80,w89],[7,11,8,4,31,1,2,24,3,13,32,29,27,46,39,48,44,47,50,43,0]),([w50,w53,w62,w66,w80,w89],[35,4,13,18,6,14,2,1,12,3,10,8,7,19,50,55,56,57,54,43]),([w53,w62,w66,w80,w89,w98],[9,6,3,5,1,25,10,19,8,14,22,2,44,43,58,59,60,39,0]),([w6,w53,w62,w66,w80,w89],[1,6,3,9,5,4,2,25,10,14,8,20,44,54,63,64,45,37,38,43]),([w39,w53,w62,w66,w80,w89],[17,3,6,8,9,5,22,10,2,12,14,20,50,43,65,38,37]),([w53,w62,w66,w80,w89,w106],[4,15,9,21,6,1,3,2,12,34,33,13,16,50,66,68,67,49]),([w18,w53,w62,w66,w80,w89],[15,9,6,1,4,13,2,12,8,3,16,5,26,44,69,45,70,71,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_G7x0_ok : K true s29_T s29_t 6 s29_D6 s29_G7x0 = true := rfl
noncomputable def s29_D7 : BTree StP := (BL s29_G7x0)
theorem s29_I7 : LevelNT true s29_T 7 s29_D7 := (LL s29_B s29_W s29_I6 s29_G7x0_ok)
noncomputable def s29_G8x0 : List StP := [([w53,w62,w66,w80,w89],[12,7,11,3,2,5,10,21,4,1,15,9,6,17,36,39,37,38,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_G8x0_ok : K true s29_T s29_t 7 s29_D7 s29_G8x0 = true := rfl
noncomputable def s29_D8 : BTree StP := (BL s29_G8x0)
theorem s29_I8 : LevelNT true s29_T 8 s29_D8 := (LL s29_B s29_W s29_I7 s29_G8x0_ok)
theorem s29_L : LowN true s29_R s29_T 9 := lowSearchT s29_B s29_I8 0 rfl
def s30_T : Nat := 0x07e2f7e207e2f7e2
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8),(4,12,28)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_slice : SliceN true s30_R s30_T (0x00000000ffff0000,7,[0,1,2,3]) := mkSlice (w := 16) s30_B s25_B s25_L rfl
theorem s30_L : LowN true s30_R s30_T 8 := lowProjected (k := 7) s30_B s30_slice (by decide)
def s31_T : Nat := 0xbebebebebebebebe
def s31_R : List Nat := [0,1,2]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_slice : SliceN true s31_R s31_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s31_B s3_B s3_L rfl
theorem s31_L : LowN true s31_R s31_T 4 := lowProjected (k := 3) s31_B s31_slice (by decide)
def s32_T : Nat := 0xadf8adf8adf8adf8
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0x000000000000cccc,4,[0,2,3]),(0x0000000000001111,3,[2,3]),(0x000000000000ff00,4,[2,1,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_Y : ∀ q ∈ s32_Z, SliceN true s32_R s32_T q := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s32_B s31_B s31_L rfl,mkSlice (w := 0) s32_B s3_B s3_L rfl,phaseSlice (w := 8) (flip := true) s22_B s22_L rfl,by simp⟩
def s32_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s32_t : Tabs := (3,7,s32_C.map (mkCut true s32_Z),(RN (RN (RN (RL (3,1)) (RL (8,0))) (RN (RL (6,2)) (RL (13,12)))) (RN (RN (RL (3,2)) (RL (8,9))) (RL (6,14)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_W : TabsP true s32_R s32_T s32_t := ⟨cutsGoodT s32_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s32_D4 : BTree StP := BL []
theorem s32_I4 : LevelNT true s32_T 4 s32_D4 := levelEmpty
noncomputable def s32_G5x0 : List StP := [([w53,w62,w66,w80],[6,3,4,2,7,1,5,9,10,8])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_G5x0_ok : K true s32_T s32_t 4 s32_D4 s32_G5x0 = true := rfl
noncomputable def s32_D5 : BTree StP := (BL s32_G5x0)
theorem s32_I5 : LevelNT true s32_T 5 s32_D5 := (LL s32_B s32_W s32_I4 s32_G5x0_ok)
theorem s32_L : LowN true s32_R s32_T 6 := lowSearchT s32_B s32_I5 0 rfl
def s33_T : Nat := 0x1afa1afa1afa1afa
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_slice : SliceN true s33_R s33_T (0x0000000000003333,4,[0,2,3]) := mkSlice (w := 0) s33_B s8_B s8_L rfl
theorem s33_L : LowN true s33_R s33_T 5 := lowProjected (k := 4) s33_B s33_slice (by decide)
def s34_T : Nat := 0x88f088f088f088f0
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_slice : SliceN true s34_R s34_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s34_B s6_B s6_L rfl
theorem s34_L : LowN true s34_R s34_T 4 := lowProjected (k := 3) s34_B s34_slice (by decide)
def s35_T : Nat := 0x88b3ff8088b3ff80
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := rfl
def s35_Z : List SliceD := [(0x00000000aaaaaaaa,6,[1,2,3,4]),(0x00000000f0f0f0f0,6,[0,1,3,4]),(0x0000000005050505,4,[3,1,4]),(0x0000000001010101,3,[3,4]),(0x00000000cccccccc,4,[0,3,2,4]),(0x000000000f0f0f0f,6,[0,3,1,4]),(0x00000000ffff0000,5,[3,2,1,0]),(0x0000000000ff00ff,4,[0,2,4,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_Y : ∀ q ∈ s35_Z, SliceN true s35_R s35_T q := by
  unfold s35_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s35_B s32_B s32_L rfl,mkSlice (w := 4) s35_B s26_B s26_L rfl,mkSlice (w := 0) s35_B s22_B s22_L rfl,mkSlice (w := 0) s35_B s3_B s3_L rfl,mkSlice (w := 2) s35_B s10_B s10_L rfl,mkSlice (w := 0) s35_B s16_B s16_L rfl,phaseSlice (w := 16) (flip := true) s33_B s33_L rfl,mkSlice (w := 0) s35_B s34_B s34_L rfl,by simp⟩
def s35_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[]))) (RN (RL (5,[(3,1,2),(0,0,2)])) (RL (5,[(3,2,3),(0,1,3)])))) (RN (RN (RL (1,[(0,0,1),(1,1,2)])) (RL (6,[]))) (RN (RL (5,[(0,0,2),(3,1,2),(3,5,3)])) (RL (0,[(3,2,3)]))))) (RN (RN (RN (RL (2,[])) (RL (7,[]))) (RN (RL (1,[(3,1,3),(0,0,1)])) (RL (5,[(0,1,3)])))) (RN (RN (RL (4,[])) (RL (5,[(3,2,3)]))) (RN (RL (0,[(3,0,3)])) (RL (1,[(3,2,3)])))))) (RN (RN (RN (RN (RL (1,[(0,0,1)])) (RL (0,[(1,0,2)]))) (RN (RL (0,[(1,0,3)])) (RL (0,[(0,2,3)])))) (RN (RN (RL (0,[(3,0,2)])) (RL (5,[(3,1,2),(3,4,3)]))) (RN (RL (6,[(0,2,3)])) (RL (5,[(3,1,3)]))))) (RN (RN (RN (RL (3,[])) (RL (1,[(1,1,2)]))) (RN (RL (5,[(3,2,3),(0,0,2)])) (RL (1,[(0,2,3)])))) (RN (RN (RL (2,[(1,0,1)])) (RL (1,[(3,1,3)]))) (RL (5,[]))))))
def s35_t : Tabs := (31,42,s35_C.map (mkCut true s35_Z),(RN (RN (RN (RN (RN (RN (RL (7,3)) (RL (12,6))) (RL (8,26))) (RN (RN (RL (8,4)) (RL (20,18))) (RL (12,24)))) (RN (RN (RN (RL (8,24)) (RL (16,1))) (RL (16,4))) (RN (RL (27,25)) (RL (20,24))))) (RN (RN (RN (RN (RL (27,26)) (RL (14,26))) (RL (7,19))) (RN (RL (16,24)) (RL (14,6)))) (RN (RN (RN (RL (16,18)) (RL (16,3))) (RL (27,3))) (RN (RL (27,19)) (RL (10,0)))))) (RN (RN (RN (RN (RN (RL (8,0)) (RL (12,26))) (RL (27,24))) (RN (RN (RL (7,4)) (RL (31,29))) (RL (12,28)))) (RN (RN (RN (RL (16,0)) (RL (16,2))) (RL (16,22))) (RN (RL (10,26)) (RL (23,22))))) (RN (RN (RN (RN (RL (7,6)) (RL (14,30))) (RL (8,2))) (RN (RL (23,19)) (RL (20,22)))) (RN (RN (RN (RL (7,5)) (RL (16,19))) (RL (11,3))) (RN (RL (10,2)) (RL (10,18))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_W : TabsP true s35_R s35_T s35_t := ⟨cutsGoodT s35_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s35_D2 : BTree StP := BL []
theorem s35_I2 : LevelNT true s35_T 2 s35_D2 := levelEmpty
noncomputable def s35_G3x0 : List StP := [([w43,w66,w74,w82],[18,10,1,25,5,9,2,23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_G3x0_ok : K true s35_T s35_t 2 s35_D2 s35_G3x0 = true := rfl
noncomputable def s35_D3 : BTree StP := (BL s35_G3x0)
theorem s35_I3 : LevelNT true s35_T 3 s35_D3 := (LL s35_B s35_W s35_I2 s35_G3x0_ok)
noncomputable def s35_G4x0 : List StP := [([w43,w66,w80,w85,w89],[18,10,1,2,15,9,41,7,21,6,5]),([w43,w66,w80,w82,w89],[18,10,1,5,11,7,29,22,19,2,55,0]),([w33,w43,w66,w74,w80],[1,6,3,10,2,17,39,21,34,9,11,55,0]),([w53,w62,w66,w74,w82],[8,3,1,4,13,25,5,9,2,23,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_G4x0_ok : K true s35_T s35_t 3 s35_D3 s35_G4x0 = true := rfl
noncomputable def s35_D4 : BTree StP := (BL s35_G4x0)
theorem s35_I4 : LevelNT true s35_T 4 s35_D4 := (LL s35_B s35_W s35_I3 s35_G4x0_ok)
noncomputable def s35_G5x0 : List StP := [([w43,w66,w80,w86,w89],[26,6,1,18,4,33,28,15,10,12,2,50,49,47,51,0]),([w33,w43,w66,w80,w89],[1,2,3,10,11,17,7,24,40,5,53,54,49,56,52,57,0]),([w43,w62,w66,w74,w80,w89],[1,3,4,7,2,6,10,22,20,9,19,11,5,32,46,49,44,0]),([w18,w43,w62,w66,w80,w89],[1,4,7,3,12,2,30,5,11,6,10,22,20,17,9,23,46,49]),([w53,w62,w66,w80,w85,w89],[8,3,1,4,13,2,12,15,9,5,0]),([w53,w62,0xccff0000ccff0000,w66,w80,w89],[7,4,3,8,2,1,15,12,14,9]),([w53,w62,w66,w80,w82,w89],[8,3,1,4,13,5,11,29,19,2,6,64,59,0]),([w33,w53,w62,w66,w74,w80],[4,1,6,8,3,2,14,37,38,21,17,20,35,9,11,64,67,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_G5x0_ok : K true s35_T s35_t 4 s35_D4 s35_G5x0 = true := rfl
noncomputable def s35_D5 : BTree StP := (BL s35_G5x0)
theorem s35_I5 : LevelNT true s35_T 5 s35_D5 := (LL s35_B s35_W s35_I4 s35_G5x0_ok)
noncomputable def s35_G6x0 : List StP := [([w43,w62,w66,w80,w89],[1,24,14,3,4,7,6,12,11,10,28,9,46,56,44,0]),([w53,w62,w66,w80,w86,w89],[4,14,1,6,3,27,13,12,15,42,8,46,49,62,60,63,0]),([w32,w53,w62,w66,w80,w89],[4,1,14,7,8,3,26,16,27,12,13,2,31,15,61,48,49,45,59,63,0]),([w33,w53,w62,w66,w80,w89],[4,16,1,11,3,36,8,7,46,49,66,57,61,65,63,0]),([w53,w62,w66,w74,w80,w89],[7,4,1,3,13,6,2,8,16,5,70,61,68,63,69,49,46,0]),([w18,w53,w62,w66,w80,w89],[4,8,1,7,3,2,5,12,16,30,13,6,14,71,73,63,46,49,72,61,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_G6x0_ok : K true s35_T s35_t 5 s35_D5 s35_G6x0 = true := rfl
noncomputable def s35_D6 : BTree StP := (BL s35_G6x0)
theorem s35_I6 : LevelNT true s35_T 6 s35_D6 := (LL s35_B s35_W s35_I5 s35_G6x0_ok)
noncomputable def s35_G7x0 : List StP := [([w53,w62,w66,w80,w89],[7,2,5,3,8,1,16,6,4,13,14,43,59,63,46,58,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_G7x0_ok : K true s35_T s35_t 6 s35_D6 s35_G7x0 = true := rfl
noncomputable def s35_D7 : BTree StP := (BL s35_G7x0)
theorem s35_I7 : LevelNT true s35_T 7 s35_D7 := (LL s35_B s35_W s35_I6 s35_G7x0_ok)
theorem s35_L : LowN true s35_R s35_T 8 := lowSearchT s35_B s35_I7 0 rfl
def s36_T : Nat := 0x03ddffcc03ddffcc
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,24,28),(3,0,8),(4,0,16)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s36_slice : SliceN true s36_R s36_T (0x000000000f0f0f0f,6,[0,1,3,4]) := mkSlice (w := 0) s36_B s14_B s14_L rfl
theorem s36_L : LowN true s36_R s36_T 7 := lowProjected (k := 6) s36_B s36_slice (by decide)
def s37_T : Nat := 0x2eee2eee2eee2eee
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_slice : SliceN true s37_R s37_T (0x000000000000f0f0,3,[0,1,3]) := mkSlice (w := 4) s37_B s11_B s11_L rfl
theorem s37_L : LowN true s37_R s37_T 4 := lowProjected (k := 3) s37_B s37_slice (by decide)
def s38_T : Nat := 0xaad8ff88aad8ff88
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,0,8),(4,4,20)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_slice : SliceN true s38_R s38_T (0x00000000f0f0f0f0,6,[0,1,3,4]) := mkSlice (w := 4) s38_B s32_B s32_L rfl
theorem s38_L : LowN true s38_R s38_T 7 := lowProjected (k := 6) s38_B s38_slice (by decide)
def s39_T : Nat := 0x002e002e002e002e
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s39_slice : SliceN true s39_R s39_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s39_B s11_B s11_L rfl
theorem s39_L : LowN true s39_R s39_T 4 := lowProjected (k := 3) s39_B s39_slice (by decide)
def s40_T : Nat := 0x0efe0efe0efe0efe
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s40_slice : SliceN true s40_R s40_T (0x0000000000003333,3,[0,2,3]) := mkSlice (w := 0) s40_B s11_B s11_L rfl
theorem s40_L : LowN true s40_R s40_T 4 := lowProjected (k := 3) s40_B s40_slice (by decide)
def s41_T : Nat := 0x000faaee000faaee
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,2,10),(4,0,16)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := rfl
def s41_Z : List SliceD := [(0x0000000055555555,4,[1,4,2,3]),(0x0000000000ff00ff,4,[0,1,4,2]),(0x00000000cccccccc,4,[4,3,2,0]),(0x0000000033333333,4,[0,2,3,4]),(0x000000000f0f0f0f,4,[0,1,4,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s41_Y : ∀ q ∈ s41_Z, SliceN true s41_R s41_T q := by
  unfold s41_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s41_B s39_B s39_L rfl,mkSlice (w := 0) s41_B s40_B s40_L rfl,phaseSlice (w := 2) (flip := true) s10_B s10_L rfl,mkSlice (w := 0) s41_B s12_B s12_L rfl,mkSlice (w := 0) s41_B s21_B s21_L rfl,by simp⟩
def s41_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s41_t : Tabs := (5,26,s41_C.map (mkCut true s41_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (5,20))) (RN (RL (16,24)) (RL (17,25)))) (RN (RN (RL (6,22)) (RL (11,10))) (RL (2,4)))) (RN (RN (RN (RL (2,10)) (RL (7,20))) (RL (1,8))) (RN (RN (RL (9,25)) (RL (16,22))) (RL (2,22))))) (RN (RN (RN (RN (RL (2,0)) (RL (6,0))) (RN (RL (1,4)) (RL (18,22)))) (RN (RN (RL (9,10)) (RL (16,21))) (RL (2,14)))) (RN (RN (RN (RL (6,10)) (RL (9,24))) (RL (1,21))) (RN (RN (RL (16,20)) (RL (17,21))) (RL (5,0)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s41_W : TabsP true s41_R s41_T s41_t := ⟨cutsGoodT s41_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s41_D3 : BTree StP := BL []
theorem s41_I3 : LevelNT true s41_T 3 s41_D3 := levelEmpty
noncomputable def s41_G4x0 : List StP := [([w62,w66,w80,w89,w98],[2,9,3,17,1,20,13,18,19,6,4,14,10,16,5]),([w30,w53,w62,w80,w89],[1,2,9,3,8,15,12,22,23,7,6,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s41_G4x0_ok : K true s41_T s41_t 3 s41_D3 s41_G4x0 = true := rfl
noncomputable def s41_D4 : BTree StP := (BL s41_G4x0)
theorem s41_I4 : LevelNT true s41_T 4 s41_D4 := (LL s41_B s41_W s41_I3 s41_G4x0_ok)
noncomputable def s41_G5x0 : List StP := [([w53,w62,w66,w80,w89],[1,2,8,3,5,7,25,21,24,26,4,31,27,28,29,30,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s41_G5x0_ok : K true s41_T s41_t 4 s41_D4 s41_G5x0 = true := rfl
noncomputable def s41_D5 : BTree StP := (BL s41_G5x0)
theorem s41_I5 : LevelNT true s41_T 5 s41_D5 := (LL s41_B s41_W s41_I4 s41_G5x0_ok)
theorem s41_L : LowN true s41_R s41_T 6 := lowSearchT s41_B s41_I5 0 rfl
def s42_T : Nat := 0xaac0aac0aac0aac0
def s42_R : List Nat := [0,1,2,3]
def s42_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s42_B : baseOK s42_T s42_R s42_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s42_slice : SliceN true s42_R s42_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s42_B s6_B s6_L rfl
theorem s42_L : LowN true s42_R s42_T 4 := lowProjected (k := 3) s42_B s42_slice (by decide)
def s43_T : Nat := 0x00002eee00002eee
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14),(4,1,17)]
theorem s43_B : baseOK s43_T s43_R s43_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s43_slice : SliceN true s43_R s43_T (0x000000000000ffff,4,[0,1,2,3]) := mkSlice (w := 0) s43_B s37_B s37_L rfl
theorem s43_L : LowN true s43_R s43_T 5 := lowProjected (k := 4) s43_B s43_slice (by decide)
def s44_T : Nat := 0x1aba1aba1aba1aba
def s44_R : List Nat := [0,1,2,3]
def s44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
theorem s44_B : baseOK s44_T s44_R s44_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s44_slice : SliceN true s44_R s44_T (0x0000000000003333,4,[0,2,3]) := mkSlice (w := 0) s44_B s8_B s8_L rfl
theorem s44_L : LowN true s44_R s44_T 5 := lowProjected (k := 4) s44_B s44_slice (by decide)
def stop_T : Nat := 0x0505bb55ff44aa44
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,48,52),(3,1,9),(4,8,24),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x3333333333333333,8,[3,2,0,5,4]),(0x0f0f0f0f0f0f0f0f,9,[3,1,4,5,0]),(0xf0f0f0f0f0f0f0f0,9,[3,0,1,4,5]),(0x5555555555555555,8,[1,3,4,5,2]),(0xcccccccccccccccc,8,[5,4,2,0,3]),(0x1111111111111111,5,[3,5,4,2]),(0xff00ff00ff00ff00,7,[1,0,2,4,5]),(0x00000f0f00000f0f,6,[3,0,5,1]),(0x0055005500550055,4,[1,5,2,4]),(0xffffffff00000000,7,[4,2,1,0,3]),(0x000000000c0c0c0c,4,[0,4,3]),(0x0000000000000c0c,3,[0,3]),(0xcccccccc00000000,6,[4,2,0,3]),(0xffff0000ffff0000,6,[3,1,2,0,5]),(0xff00ff0000000000,5,[4,2,1,0]),(0xcc00cc0000000000,4,[0,2,4]),(0x00000c0c00000000,3,[0,3]),(0x3300330033003300,6,[0,2,4,5]),(0x0000000000000f0f,4,[0,3,1]),(0x4444444444444444,4,[2,5,3,4]),(0x00000f0f00000000,4,[1,0,3]),(0x000000000f0f0f0f,5,[3,4,1,0]),(0x3333333300000000,4,[4,0,2,3]),(0x0000030300000303,3,[3,5,0]),(0x5555555500000000,4,[2,1,3,4]),(0x5500550000000000,3,[2,1,4]),(0x00ff00ff00ff00ff,5,[1,5,2,4,0]),(0x5500550055005500,5,[4,1,5,2]),(0x00ff000000ff0000,4,[1,5,2,0]),(0x0000050500000505,3,[5,1,3]),(0x0055000000550000,3,[1,5,2]),(0x5555000055550000,4,[1,3,5,2]),(0x0000000005050505,3,[4,1,3]),(0xcc00cc00cc00cc00,5,[0,2,4,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s13_B s13_L rfl,mkSlice (w := 0) stop_B s24_B s24_L rfl,mkSlice (w := 4) stop_B s29_B s29_L rfl,mkSlice (w := 0) stop_B s30_B s30_L rfl,phaseSlice (w := 2) (flip := true) s35_B s35_L rfl,mkSlice (w := 0) stop_B s9_B s9_L rfl,mkSlice (w := 8) stop_B s36_B s36_L rfl,mkSlice (w := 0) stop_B s18_B s18_L rfl,mkSlice (w := 0) stop_B s37_B s37_L rfl,phaseSlice (w := 32) (flip := true) s38_B s38_L rfl,phaseSlice (w := 2) (flip := true) s22_B s22_L rfl,phaseSlice (w := 2) (flip := true) s3_B s3_L rfl,phaseSlice (w := 34) (flip := true) s32_B s32_L rfl,mkSlice (w := 16) stop_B s41_B s41_L rfl,phaseSlice (w := 40) (flip := true) s20_B s20_L rfl,mkSlice (w := 42) stop_B s22_B s22_L rfl,phaseSlice (w := 34) (flip := true) s3_B s3_L rfl,mkSlice (w := 8) stop_B s2_B s2_L rfl,mkSlice (w := 0) stop_B s17_B s17_L rfl,phaseSlice (w := 2) (flip := true) s34_B s34_L rfl,phaseSlice (w := 32) (flip := true) s4_B s4_L rfl,mkSlice (w := 0) stop_B s20_B s20_L rfl,phaseSlice (w := 32) (flip := true) s10_B s10_L rfl,mkSlice (w := 0) stop_B s6_B s6_L rfl,phaseSlice (w := 32) (flip := true) s42_B s42_L rfl,phaseSlice (w := 40) (flip := true) s6_B s6_L rfl,mkSlice (w := 0) stop_B s43_B s43_L rfl,mkSlice (w := 8) stop_B s44_B s44_L rfl,mkSlice (w := 16) stop_B s39_B s39_L rfl,mkSlice (w := 0) stop_B s11_B s11_L rfl,mkSlice (w := 16) stop_B s11_B s11_L rfl,mkSlice (w := 16) stop_B s40_B s40_L rfl,mkSlice (w := 0) stop_B s6_B s6_L rfl,mkSlice (w := 10) stop_B s33_B s33_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(1,2,3),(1,5,0)]))) (RL (2,[(1,1,3),(3,5,0)]))) (RN (RN (RL (2,[(2,0,4),(2,0,3),(3,1,2)])) (RL (1,[(2,0,3),(1,5,4)]))) (RL (3,[(1,1,3),(3,5,2)])))) (RN (RN (RN (RL (3,[(0,2,3),(1,5,1)])) (RL (2,[(2,0,3),(1,5,4)]))) (RL (4,[(0,1,4),(1,1,3)]))) (RN (RL (1,[(1,0,4),(2,5,2)])) (RL (2,[(2,0,3),(1,1,4)]))))) (RN (RN (RN (RN (RL (3,[(2,1,2),(0,2,3)])) (RL (4,[(3,0,1),(2,0,3)]))) (RL (2,[(2,0,1),(0,0,3)]))) (RN (RN (RL (3,[(1,2,3)])) (RL (1,[(1,0,4),(2,5,3)]))) (RL (0,[(1,2,4),(3,5,3),(3,6,0)])))) (RN (RN (RN (RL (0,[(2,3,4),(0,0,4)])) (RL (2,[(2,0,3),(0,0,4)]))) (RL (4,[(1,1,3),(0,5,4)]))) (RN (RL (1,[(1,0,3),(1,5,4)])) (RL (2,[(3,1,4),(1,5,0),(2,6,3)])))))) (RN (RN (RN (RN (RN (RL (1,[(2,0,2),(1,1,4)])) (RL (2,[(2,0,4),(2,0,3),(3,1,4)]))) (RL (2,[(0,0,4),(2,5,1)]))) (RN (RN (RL (3,[(2,1,3)])) (RL (2,[(0,3,4),(1,5,1),(1,2,6)]))) (RL (2,[(1,1,3),(0,3,4),(3,6,0)])))) (RN (RN (RN (RL (19,[])) (RL (1,[(2,0,2),(3,0,3)]))) (RL (1,[(2,0,2),(1,0,3)]))) (RN (RL (1,[(2,0,3)])) (RL (0,[(0,3,4),(1,2,3)]))))) (RN (RN (RN (RN (RL (0,[(0,0,3)])) (RL (2,[(1,0,3),(2,5,1)]))) (RL (6,[(1,3,4)]))) (RN (RN (RL (2,[(3,1,2),(3,3,4),(3,6,0),(1,5,7)])) (RL (1,[(3,2,3),(1,5,4),(0,6,0)]))) (RL (31,[])))) (RN (RN (RN (RL (1,[(2,1,4),(2,0,2),(1,6,3),(3,4,7)])) (RL (4,[(2,1,4),(1,5,3)]))) (RL (2,[(0,0,4),(1,1,3)]))) (RN (RL (28,[])) (RL (1,[(2,0,2),(2,3,4),(3,6,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[(1,1,4),(0,0,2)])) (RL (3,[(1,1,3),(2,5,2)]))) (RL (2,[(2,0,1)]))) (RN (RN (RL (3,[(0,1,3),(1,5,2)])) (RL (1,[(3,0,3)]))) (RL (2,[(3,0,4),(1,1,3)])))) (RN (RN (RN (RL (2,[(3,3,4),(1,1,2)])) (RL (2,[(2,0,3),(0,3,4),(1,6,1)]))) (RL (4,[(1,1,3),(3,1,4),(3,6,0)]))) (RN (RL (2,[(0,3,4),(1,0,1),(2,6,3)])) (RL (0,[(0,0,3),(1,2,3)]))))) (RN (RN (RN (RN (RL (3,[(3,2,3),(2,1,2)])) (RL (2,[(0,0,3),(1,5,1),(2,2,6)]))) (RL (1,[(2,0,3),(2,0,4)]))) (RN (RN (RL (0,[(3,3,4),(1,5,2)])) (RL (2,[(1,3,4),(0,5,0)]))) (RL (1,[(3,2,3),(2,0,2),(1,6,4)])))) (RN (RN (RN (RL (1,[(2,1,4),(2,0,2),(0,6,3),(1,7,4)])) (RL (1,[(3,2,3),(0,0,2)]))) (RL (7,[(0,0,1)]))) (RN (RL (4,[(3,3,4)])) (RL (3,[(2,1,3),(3,5,0)])))))) (RN (RN (RN (RN (RN (RL (3,[(1,1,2)])) (RL (0,[(3,2,3),(0,3,4)]))) (RL (1,[(2,0,4),(2,0,3),(1,6,4)]))) (RN (RN (RL (23,[])) (RL (1,[(0,2,3),(1,5,4),(1,0,6)]))) (RL (4,[(1,1,3),(0,5,0)])))) (RN (RN (RN (RL (1,[(2,1,4),(1,2,3)])) (RL (1,[(2,0,2),(3,5,3),(1,4,6)]))) (RL (2,[(2,0,3),(1,1,3),(0,6,4)]))) (RN (RL (13,[(2,0,4)])) (RL (0,[(3,2,3)]))))) (RN (RN (RN (RN (RL (1,[(3,0,3),(1,1,4),(3,5,6)])) (RL (2,[(2,0,3),(1,5,1),(1,6,4)]))) (RL (2,[(2,3,4),(2,0,1),(3,5,6)]))) (RN (RL (6,[])) (RL (2,[(2,0,3),(3,1,3)])))) (RN (RN (RN (RL (1,[(2,1,4),(0,2,3),(3,6,0)])) (RL (2,[(0,0,4),(1,5,3)]))) (RL (12,[(1,0,2)]))) (RN (RL (0,[(2,0,2),(1,5,4)])) (RL (1,[(1,0,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (2,[(2,0,4),(3,1,4),(1,0,3)]))) (RL (2,[(0,3,4),(1,1,3),(3,6,0)]))) (RN (RN (RL (2,[(2,0,3),(3,3,4),(3,1,2)])) (RL (0,[(3,0,3),(1,5,2)]))) (RL (3,[(2,2,3),(1,5,1)])))) (RN (RN (RN (RL (2,[(1,1,2),(0,3,4),(3,6,0)])) (RL (1,[(2,0,2),(1,5,4),(3,5,3)]))) (RL (3,[(3,1,3),(3,5,2)]))) (RN (RL (9,[])) (RL (32,[]))))) (RN (RN (RN (RN (RL (0,[(2,0,4),(0,3,4)])) (RL (2,[(0,0,3),(1,5,1)]))) (RL (1,[(2,0,4),(0,0,3)]))) (RN (RN (RL (3,[(1,2,3),(0,5,1)])) (RL (0,[(1,3,4),(2,5,2)]))) (RL (0,[(3,2,4),(3,5,0)])))) (RN (RN (RN (RL (0,[(2,0,4),(0,5,3)])) (RL (1,[(2,0,2),(0,2,3),(1,6,4),(1,1,7)]))) (RL (0,[(0,3,4),(1,2,4),(0,6,0)]))) (RN (RL (2,[(3,3,4),(1,0,1)])) (RL (1,[(2,3,4),(3,5,0),(1,6,1)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (2,[(3,1,4),(0,0,4)]))) (RL (1,[(0,0,3),(2,5,4)]))) (RN (RN (RL (1,[(2,0,3),(2,1,4)])) (RL (1,[(0,2,3),(1,5,4),(2,1,6)]))) (RL (0,[(2,3,4),(1,2,4)])))) (RN (RN (RN (RL (9,[(2,2,3)])) (RL (1,[(1,3,4),(3,5,2)]))) (RL (1,[(2,0,2),(1,2,4),(1,0,3),(0,6,7)]))) (RN (RL (2,[(1,0,1),(0,3,4),(3,6,0)])) (RL (2,[(1,1,4),(0,3,4),(3,6,0)]))))) (RN (RN (RN (RN (RL (15,[])) (RL (2,[(1,0,3),(0,5,4)]))) (RL (2,[(2,0,1),(1,3,4)]))) (RN (RN (RL (2,[(3,1,2),(3,3,4),(3,6,0)])) (RL (2,[(3,3,4),(3,5,0),(1,1,6)]))) (RL (2,[(3,1,3)])))) (RN (RN (RN (RL (3,[(2,1,2),(3,5,3),(1,0,6)])) (RL (0,[(0,0,3),(1,5,2)]))) (RL (4,[(1,0,4)]))) (RN (RL (1,[(2,0,4),(3,5,3)])) (RL (1,[(2,3,4),(1,5,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[(1,1,2),(0,0,3),(2,5,6)])) (RL (1,[(2,3,4),(2,0,2),(3,6,3)]))) (RL (1,[(0,0,3),(1,5,4)]))) (RN (RN (RL (3,[(2,1,3),(1,5,0)])) (RL (2,[(0,3,4)]))) (RL (2,[(1,1,3),(0,3,4),(3,6,0),(1,7,1)])))) (RN (RN (RN (RL (3,[(0,1,2),(1,5,0)])) (RL (1,[(3,2,3),(3,5,0)]))) (RL (2,[(2,0,3),(1,1,3)]))) (RN (RL (1,[(3,2,3),(1,0,4),(2,6,2)])) (RL (0,[(1,2,3),(0,5,0)]))))) (RN (RN (RN (RN (RL (3,[(3,1,2)])) (RL (1,[(2,0,2),(3,2,3)]))) (RL (4,[(3,3,4),(0,0,1)]))) (RN (RN (RL (0,[(3,3,4),(3,5,0)])) (RL (2,[(2,3,4)]))) (RL (9,[(2,0,3),(3,5,4)])))) (RN (RN (RN (RL (9,[(3,0,4),(2,2,3)])) (RL (4,[(3,1,4),(2,0,1)]))) (RL (1,[(1,2,4),(2,5,0)]))) (RN (RL (1,[(2,0,4),(2,5,2)])) (RL (1,[(1,0,2),(1,0,3)])))))) (RN (RN (RN (RN (RN (RL (3,[(2,1,2)])) (RL (2,[(3,1,4),(0,3,4),(3,6,0)]))) (RL (1,[(1,0,3)]))) (RN (RN (RL (2,[(3,1,2),(0,3,4),(3,6,0)])) (RL (2,[(0,3,4),(3,5,0),(1,6,1)]))) (RL (1,[(1,2,4),(2,5,3)])))) (RN (RN (RN (RL (3,[(3,2,3),(0,1,2)])) (RL (2,[(0,0,4)]))) (RL (4,[(3,1,4),(1,1,3),(0,6,0)]))) (RN (RL (1,[(0,2,3),(0,5,0)])) (RL (0,[(3,2,3),(1,5,0)]))))) (RN (RN (RN (RN (RL (2,[(1,1,2),(0,3,4)])) (RL (2,[(0,3,4),(2,0,3),(1,6,1)]))) (RL (1,[(1,2,4)]))) (RN (RL (7,[])) (RL (1,[(1,3,4)])))) (RN (RN (RN (RL (2,[(2,0,3),(2,0,4),(3,1,2),(1,6,7)])) (RL (2,[(1,0,4),(0,5,3)]))) (RL (1,[(2,0,3),(1,2,4),(3,5,6)]))) (RN (RL (1,[(2,0,2),(1,5,4)])) (RL (2,[(3,1,4),(1,0,3),(3,5,6)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[(1,1,4)])) (RL (7,[(3,1,2)]))) (RL (1,[(0,2,3),(1,2,4),(0,6,0)]))) (RN (RN (RL (2,[(2,0,3),(3,1,2),(0,3,4)])) (RL (1,[(2,0,3),(1,5,2)]))) (RL (1,[(3,0,3),(1,2,4),(3,5,6)])))) (RN (RN (RN (RL (3,[(0,2,3),(3,5,1)])) (RL (2,[(2,0,3),(3,5,4)]))) (RL (1,[(2,0,2),(1,2,4)]))) (RN (RL (1,[(0,0,2)])) (RL (2,[(1,1,4),(2,0,3),(3,6,4)]))))) (RN (RN (RN (RN (RL (1,[(2,0,2),(1,1,4),(0,2,3)])) (RL (2,[(0,0,3)]))) (RL (1,[(2,0,2),(2,0,4)]))) (RN (RN (RL (2,[(3,1,2),(1,3,4),(0,6,0)])) (RL (1,[(1,2,3)]))) (RL (1,[(1,2,4),(3,5,3)])))) (RN (RN (RN (RL (0,[(2,0,4)])) (RL (2,[(2,0,3),(0,3,4)]))) (RL (2,[(1,1,3),(0,5,0)]))) (RN (RL (9,[(1,3,4)])) (RL (1,[(2,0,3),(2,3,4)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(3,2,3),(0,0,3)]))) (RL (1,[(2,0,4),(0,5,3)]))) (RN (RN (RL (1,[(2,1,4),(2,0,3),(1,6,2)])) (RL (33,[]))) (RL (1,[(0,2,3),(1,2,4)])))) (RN (RN (RN (RL (2,[(3,1,2),(0,0,3)])) (RL (2,[(2,0,3),(3,5,4),(1,1,6)]))) (RL (12,[(3,0,3),(1,0,2)]))) (RN (RL (4,[(1,3,4),(0,0,1)])) (RL (0,[(1,2,3),(0,3,4),(3,6,0)]))))) (RN (RN (RN (RN (RL (3,[(0,1,3)])) (RL (1,[(2,0,3),(1,0,2)]))) (RL (1,[(2,0,4),(1,2,3)]))) (RN (RN (RL (3,[(3,2,3),(3,5,1),(1,0,6)])) (RL (2,[(3,3,4),(3,5,0)]))) (RL (0,[(3,2,4)])))) (RN (RN (RN (RL (2,[(3,1,2),(2,0,3),(3,6,4),(1,5,7)])) (RL (2,[(3,0,3),(3,5,4)]))) (RL (7,[(1,0,2)]))) (RN (RL (1,[(2,0,4),(1,5,3)])) (RL (9,[(0,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[(0,1,4)])) (RL (2,[(3,1,4),(2,0,3),(1,6,4)]))) (RL (1,[(0,2,3),(0,0,2),(2,6,4)]))) (RN (RN (RL (9,[(2,2,3),(1,0,4)])) (RL (1,[(3,0,3),(1,5,2)]))) (RL (4,[(0,0,1),(1,1,3)])))) (RN (RN (RN (RL (2,[(3,1,2)])) (RL (2,[(2,0,3)]))) (RL (0,[(2,0,4),(1,2,4)]))) (RN (RL (7,[(1,0,1)])) (RL (4,[(0,0,4),(1,0,3)]))))) (RN (RN (RN (RN (RL (1,[(3,2,3),(1,1,4),(0,0,2)])) (RL (2,[(0,0,3),(3,5,4)]))) (RL (1,[(2,0,4),(0,2,3),(2,5,6)]))) (RN (RN (RL (24,[])) (RL (2,[(2,3,4),(1,5,1)]))) (RL (1,[(3,2,3),(2,2,4),(3,6,0)])))) (RN (RN (RN (RL (1,[(2,1,4),(2,0,2),(3,6,3)])) (RL (1,[(2,0,2),(3,2,3),(1,6,4)]))) (RL (9,[(2,0,4)]))) (RN (RL (1,[(1,2,4),(3,5,0)])) (RL (2,[(3,1,4),(3,5,0),(3,6,2)])))))) (RN (RN (RN (RN (RN (RL (12,[(1,0,3)])) (RL (0,[(3,2,3),(0,3,4),(3,6,0)]))) (RL (1,[(0,3,4)]))) (RN (RN (RL (2,[(3,1,2),(0,3,4)])) (RL (1,[(0,2,3),(1,5,4),(2,0,6)]))) (RL (2,[(1,1,3),(0,5,4),(2,0,6)])))) (RN (RN (RN (RL (17,[(3,2,3)])) (RL (6,[(2,1,3)]))) (RL (1,[(0,0,2),(1,2,4),(0,6,3)]))) (RN (RL (2,[(1,0,1),(0,3,4),(2,5,6)])) (RL (1,[(2,3,4)]))))) (RN (RN (RN (RN (RL (0,[(0,3,4)])) (RL (2,[(2,0,3),(1,5,1),(3,6,4)]))) (RL (2,[(3,3,4),(2,0,1)]))) (RN (RL (4,[(1,3,4)])) (RL (4,[(2,0,1),(2,1,3)])))) (RN (RN (RN (RL (1,[(2,2,3),(2,1,4)])) (RL (1,[(1,0,3),(2,5,4)]))) (RL (2,[(1,1,3),(1,0,4),(0,5,6)]))) (RN (RL (4,[(3,3,4),(1,5,1)])) (RL (2,[(3,1,4),(1,0,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[(2,1,4),(0,0,2)])) (RL (1,[(2,0,2),(2,3,4),(1,5,6)]))) (RL (2,[(2,0,1),(2,0,3),(1,6,1)]))) (RN (RN (RL (2,[(3,1,2),(0,0,4),(1,6,3)])) (RL (4,[(2,0,4),(1,5,3)]))) (RL (7,[(3,0,2)])))) (RN (RN (RN (RL (4,[(2,0,1)])) (RL (1,[(2,0,2),(2,2,4),(1,0,3)]))) (RL (21,[(1,1,3)]))) (RN (RL (1,[(0,2,3),(2,0,2),(1,6,4)])) (RL (1,[(2,0,2),(1,3,4),(3,5,6)]))))) (RN (RN (RN (RN (RL (9,[(3,0,4),(1,2,3)])) (RL (2,[(0,0,3),(1,5,1),(1,2,6)]))) (RL (2,[(2,0,1),(0,0,4)]))) (RN (RN (RL (0,[(3,3,4)])) (RL (1,[(1,2,3),(2,5,4),(3,6,0)]))) (RL (2,[(3,1,3),(3,5,0)])))) (RN (RN (RN (RL (0,[(2,0,4),(0,5,3),(1,6,2)])) (RL (1,[(2,0,2),(0,2,3),(1,6,4),(2,1,7)]))) (RL (2,[(0,3,4),(1,1,3),(0,6,0)]))) (RN (RL (20,[])) (RL (12,[(0,2,3)])))))) (RN (RN (RN (RN (RN (RL (1,[(1,1,4),(1,0,2)])) (RL (4,[(3,0,4),(2,0,3)]))) (RL (17,[(3,0,3)]))) (RN (RN (RL (2,[(3,1,2),(0,3,4),(1,5,6)])) (RL (2,[(0,3,4),(1,5,1),(0,0,6)]))) (RL (2,[(3,3,4),(1,1,3)])))) (RN (RN (RN (RL (1,[(2,1,4),(2,0,2),(0,6,3)])) (RL (4,[(3,1,4),(3,5,0)]))) (RL (3,[(2,1,3),(2,1,2)]))) (RN (RL (7,[(3,0,1)])) (RL (4,[(1,0,3),(2,5,1)]))))) (RN (RN (RN (RN (RL (3,[(3,1,3)])) (RL (4,[(3,1,4),(1,5,3)]))) (RL (3,[(0,1,3),(3,5,2)]))) (RN (RL (2,[])) (RL (4,[(3,1,4),(2,1,3)])))) (RN (RN (RN (RL (2,[(3,1,2),(2,0,3),(3,6,4)])) (RL (2,[(0,0,4),(1,5,1)]))) (RL (2,[(1,1,3),(1,0,4)]))) (RN (RL (6,[(3,1,3)])) (RL (2,[(3,1,4),(1,5,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[(1,1,3)])) (RL (1,[(2,0,2)]))) (RL (0,[(0,0,3),(2,5,2)]))) (RN (RN (RL (22,[])) (RL (2,[(0,3,4),(1,5,1)]))) (RL (0,[(1,2,4),(0,3,4),(3,6,0)])))) (RN (RN (RN (RL (7,[(3,1,3)])) (RL (2,[(2,0,3),(1,5,4),(3,1,6)]))) (RL (9,[(3,0,4),(1,0,3)]))) (RN (RL (4,[(1,3,4),(0,5,0)])) (RL (4,[(1,0,3),(0,5,4)]))))) (RN (RN (RN (RN (RL (2,[(3,0,3),(1,1,2)])) (RL (4,[(1,1,4),(2,5,3)]))) (RL (2,[(2,0,1),(0,3,4),(3,6,0)]))) (RN (RN (RL (0,[(2,3,4)])) (RL (4,[(2,0,1),(1,5,3)]))) (RL (4,[(2,1,3),(3,5,0)])))) (RN (RN (RN (RL (1,[(2,1,4),(2,0,2),(1,6,3)])) (RL (1,[(1,0,4),(3,5,2)]))) (RL (2,[(1,1,3),(2,5,0)]))) (RN (RL (27,[])) (RL (1,[(1,0,2),(2,3,4),(3,6,0)])))))) (RN (RN (RN (RN (RN (RL (2,[(2,0,3),(1,1,2)])) (RL (2,[(3,1,4),(2,3,4),(3,6,0)]))) (RL (2,[(2,0,1),(3,5,4)]))) (RN (RN (RL (0,[(1,3,4)])) (RL (1,[(0,2,3),(3,5,0),(2,6,4)]))) (RL (4,[(1,1,3),(2,5,0)])))) (RN (RN (RN (RL (2,[(3,3,4),(3,1,2),(0,0,3)])) (RL (1,[(2,0,2),(0,5,3)]))) (RL (2,[(1,1,3),(0,5,0),(1,2,6)]))) (RN (RL (1,[(1,0,2),(1,5,4)])) (RL (1,[(2,3,4),(1,5,0)]))))) (RN (RN (RN (RN (RL (4,[(0,0,1)])) (RL (9,[(2,0,3)]))) (RL (2,[(1,1,3)]))) (RN (RL (0,[(1,0,2),(2,5,4)])) (RL (2,[(1,1,4)])))) (RN (RN (RN (RL (6,[(2,0,1),(3,5,4)])) (RL (2,[(2,0,4),(1,5,1),(3,6,2)]))) (RL (1,[(1,2,4),(0,5,3)]))) (RN (RL (0,[(1,2,4),(3,5,0)])) (RL (3,[(1,2,3),(3,5,1)])))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[(2,1,4)])) (RL (3,[(1,1,3),(1,1,2)]))) (RL (6,[(1,1,3)]))) (RN (RN (RL (1,[(2,0,3),(2,0,2),(2,1,4)])) (RL (2,[(2,0,4),(1,5,1)]))) (RL (2,[(2,0,4)])))) (RN (RN (RN (RL (4,[(0,0,1),(1,5,4)])) (RL (1,[(2,0,2),(1,5,3)]))) (RL (2,[(0,0,3),(1,1,3)]))) (RN (RL (2,[(1,0,1),(2,5,3)])) (RL (7,[(1,1,2)]))))) (RN (RN (RN (RN (RL (2,[(2,0,3),(1,1,2),(0,3,4)])) (RL (2,[(2,3,4),(3,1,4)]))) (RL (3,[(1,1,3)]))) (RN (RN (RL (0,[(1,3,4),(0,5,0)])) (RL (1,[(3,2,3)]))) (RL (0,[(1,2,4),(3,5,3)])))) (RN (RN (RN (RL (1,[(2,0,2),(3,2,3),(2,1,4)])) (RL (2,[(2,0,4),(2,0,3)]))) (RL (2,[(1,1,3),(0,5,0),(2,2,6)]))) (RN (RL (1,[(3,2,3),(1,0,4)])) (RL (1,[(2,3,4),(1,5,0),(2,6,2)])))))) (RN (RN (RN (RN (RN (RL (9,[(1,2,3)])) (RL (2,[(2,0,3),(3,1,4),(0,3,4)]))) (RL (6,[(3,1,4)]))) (RN (RN (RL (2,[(3,1,2),(2,0,4),(1,6,3)])) (RL (1,[(0,2,3),(1,5,4),(1,1,6)]))) (RL (2,[(1,1,3),(3,3,4),(3,6,0)])))) (RN (RN (RN (RL (20,[(2,0,1)])) (RL (1,[(2,0,2),(0,2,3)]))) (RL (3,[(2,1,2),(1,1,3),(0,6,2)]))) (RN (RL (6,[(0,3,4)])) (RL (4,[(0,0,1),(1,0,3)]))))) (RN (RN (RN (RN (RL (2,[(1,1,2),(0,0,4)])) (RL (2,[(2,0,4),(1,0,3)]))) (RL (4,[(1,0,1)]))) (RN (RN (RL (1,[(2,1,4),(3,2,3),(3,6,0),(1,5,7)])) (RL (2,[(3,3,4)]))) (RL (9,[(3,0,4),(2,0,3)])))) (RN (RN (RN (RL (1,[(2,0,2),(2,1,4),(0,2,3)])) (RL (2,[(3,0,3),(1,5,1)]))) (RL (1,[(3,0,3),(1,2,4)]))) (RN (RL (9,[(3,3,4)])) (RL (2,[(2,0,3),(3,1,4),(3,6,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[(0,1,2)])) (RL (2,[(2,0,3),(3,1,4)]))) (RL (2,[(2,0,1),(2,5,3)]))) (RN (RN (RL (17,[(1,2,3)])) (RL (2,[(3,0,4),(1,5,3)]))) (RL (0,[(0,3,4),(1,2,4)])))) (RN (RN (RN (RL (16,[])) (RL (1,[(2,0,2),(0,2,3),(2,6,4)]))) (RL (1,[(1,2,4),(0,2,3),(3,6,0)]))) (RN (RL (6,[(2,3,4)])) (RL (1,[(0,0,3),(1,3,4)]))))) (RN (RN (RN (RN (RL (2,[(2,0,3),(3,3,4),(1,1,2)])) (RL (2,[(3,3,4),(0,0,3),(1,6,1)]))) (RL (1,[(2,0,4),(0,2,3)]))) (RN (RN (RL (2,[(3,1,2),(2,3,4),(1,6,1)])) (RL (4,[(3,0,1),(1,5,3)]))) (RL (4,[(2,0,1),(2,1,3),(3,6,4)])))) (RN (RN (RN (RL (13,[(2,1,3)])) (RL (2,[(2,0,3),(3,3,4),(1,6,1)]))) (RL (2,[(3,3,4),(1,1,3),(0,6,0)]))) (RN (RL (1,[(2,0,4)])) (RL (1,[(2,3,4),(3,5,0),(3,6,1)])))))) (RN (RN (RN (RN (RN (RL (4,[(1,1,4)])) (RL (4,[(2,0,3),(0,0,1)]))) (RL (1,[(2,0,4),(2,5,3)]))) (RN (RN (RL (9,[(2,2,3),(1,5,0)])) (RL (2,[(0,3,4),(1,5,1),(2,0,6)]))) (RL (2,[(1,1,3),(0,5,4)])))) (RN (RN (RN (RL (2,[(3,1,2),(0,0,3),(3,6,4)])) (RL (1,[(2,0,2),(1,3,4),(0,6,2)]))) (RL (1,[(2,0,2),(1,2,4),(0,6,3)]))) (RN (RL (9,[(3,0,4)])) (RL (4,[(2,0,3)]))))) (RN (RN (RN (RN (RL (2,[(3,0,4),(1,1,2),(3,5,6)])) (RL (1,[(2,0,2),(1,5,4),(1,6,3)]))) (RL (4,[(3,0,1),(3,3,4)]))) (RN (RL (1,[(1,0,4)])) (RL (0,[(2,3,4),(3,2,4)])))) (RN (RN (RN (RL (17,[(0,2,3)])) (RL (2,[(1,0,4)]))) (RL (1,[(1,2,4),(1,0,3),(0,5,6)]))) (RN (RL (1,[(2,0,4),(1,5,2)])) (RL (2,[(1,0,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (1,[(2,0,3),(2,0,2),(2,3,4)]))) (RL (1,[(0,0,2),(2,5,4)]))) (RN (RN (RL (2,[(3,1,2),(0,0,4)])) (RL (1,[(3,0,3),(1,5,4)]))) (RL (1,[(1,2,3),(1,5,4)])))) (RN (RN (RN (RL (3,[(3,2,3)])) (RL (2,[(2,0,3),(1,0,4)]))) (RL (2,[(1,1,3),(0,0,3),(3,6,4)]))) (RN (RL (21,[])) (RL (2,[(2,0,3),(1,1,4),(3,5,6)]))))) (RN (RN (RN (RN (RL (4,[(3,1,4),(0,0,1)])) (RL (4,[(0,1,4),(1,5,3)]))) (RL (7,[(0,0,2)]))) (RN (RN (RL (1,[(3,0,2),(2,1,4)])) (RL (4,[(1,0,1),(2,5,3)]))) (RL (4,[(2,1,3),(3,5,4)])))) (RN (RN (RN (RL (3,[(2,1,2),(0,5,3)])) (RL (2,[(2,0,3),(0,3,4),(1,6,1),(2,2,7)]))) (RL (4,[(0,0,1),(1,1,3),(0,6,4)]))) (RN (RL (6,[(3,3,4)])) (RL (2,[(3,1,4),(3,5,0),(1,6,2)])))))) (RN (RN (RN (RN (RN (RL (0,[(1,0,4)])) (RL (0,[(2,0,3),(3,2,3)]))) (RL (12,[(3,2,3)]))) (RN (RN (RL (2,[(2,0,4),(3,1,2)])) (RL (1,[(0,2,3),(1,5,4),(0,0,6)]))) (RL (4,[(2,0,1),(1,1,3)])))) (RN (RN (RN (RL (3,[(0,1,2),(3,5,3)])) (RL (1,[(0,2,3),(3,5,0)]))) (RL (2,[(2,0,3),(1,1,3),(1,0,4),(0,6,7)]))) (RN (RL (1,[(1,0,4),(0,2,3),(3,6,0)])) (RL (0,[(1,2,3),(2,5,4)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (0,[(2,0,4),(1,5,2)]))) (RL (1,[(2,2,3),(2,0,4),(3,5,6)]))) (RN (RL (1,[])) (RL (0,[(2,0,4),(3,2,4)])))) (RN (RN (RN (RL (21,[(2,2,3)])) (RL (4,[(0,0,4),(1,5,3)]))) (RL (1,[(1,2,4),(1,0,3)]))) (RN (RL (1,[(2,0,4),(0,5,2),(3,6,3)])) (RL (4,[(2,0,3),(1,5,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[(1,0,1),(2,5,3)])) (RL (1,[(2,0,2),(2,3,4),(0,2,3)]))) (RL (1,[(2,3,4),(3,5,0)]))) (RN (RN (RL (1,[(2,0,3),(2,1,4),(1,5,6)])) (RL (0,[(0,3,4),(1,5,2)]))) (RL (1,[(1,2,4),(0,2,3),(3,6,0),(1,7,4)])))) (RN (RN (RN (RL (17,[])) (RL (2,[(2,0,3),(0,5,4)]))) (RL (13,[(1,0,4)]))) (RN (RL (0,[(1,0,2),(0,5,3)])) (RL (1,[(1,3,4),(0,5,0)]))))) (RN (RN (RN (RN (RL (4,[(2,1,4)])) (RL (0,[(1,0,4),(2,5,2)]))) (RL (2,[(2,0,1),(0,3,4)]))) (RN (RN (RL (3,[(2,2,3),(3,5,1)])) (RL (0,[(2,3,4),(1,5,2)]))) (RL (0,[(3,2,4),(3,5,3)])))) (RN (RN (RN (RL (2,[(3,1,2),(2,0,3),(1,6,4)])) (RL (2,[(2,0,3),(3,3,4)]))) (RL (9,[(1,0,3)]))) (RN (RL (26,[])) (RL (3,[(2,1,3),(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (4,[(3,1,4)])) (RL (1,[(2,3,4),(2,2,3),(3,6,0)]))) (RL (4,[(3,3,4),(3,5,0)]))) (RN (RN (RL (1,[(3,2,3),(2,1,4)])) (RL (2,[(0,3,4),(3,5,0)]))) (RL (2,[(1,1,3),(2,5,4)])))) (RN (RN (RN (RL (1,[(3,2,3),(2,1,4),(0,0,2)])) (RL (1,[(0,0,3)]))) (RL (0,[(1,2,4),(0,5,0)]))) (RN (RL (3,[(2,1,3),(0,5,2)])) (RL (4,[(2,0,3),(1,5,4)]))))) (RN (RN (RN (RN (RL (3,[(0,2,3)])) (RL (4,[(0,0,1),(3,1,4),(1,6,3)]))) (RL (4,[(1,1,3)]))) (RN (RL (1,[(3,2,4)])) (RL (4,[(1,0,3)])))) (RN (RN (RN (RL (1,[(2,0,2),(2,0,3),(2,1,4),(1,6,7)])) (RL (2,[(1,0,4),(2,5,3)]))) (RL (2,[(2,0,4),(1,1,3),(3,5,6)]))) (RN (RL (1,[(1,2,4),(0,5,0)])) (RL (1,[(2,3,4),(1,0,2),(3,5,6)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (2,[(1,1,2)])) (RL (1,[(2,0,3),(2,3,4),(1,0,2)]))) (RL (4,[(0,0,1),(1,1,3),(3,6,4)]))) (RN (RN (RL (17,[(2,2,3)])) (RL (2,[(2,0,4),(1,5,3)]))) (RL (2,[(3,0,4),(1,1,3),(3,5,6)])))) (RN (RN (RN (RL (4,[(0,0,1),(3,5,4)])) (RL (1,[(2,0,2),(3,5,3)]))) (RL (1,[(1,2,4),(3,2,3),(3,6,0)]))) (RN (RL (13,[])) (RL (1,[(1,3,4),(2,0,2),(3,6,3)]))))) (RN (RN (RN (RN (RL (14,[(1,2,3)])) (RL (0,[(0,0,4),(1,5,2)]))) (RL (2,[(2,0,3),(2,0,1)]))) (RN (RN (RL (1,[(2,1,4),(1,2,3),(0,6,0)])) (RL (2,[(1,3,4)]))) (RL (4,[(1,1,3),(3,5,0)])))) (RN (RN (RN (RL (2,[(2,0,3),(3,1,2)])) (RL (2,[(2,0,3),(0,3,4),(1,6,1),(1,2,7)]))) (RL (3,[(0,1,2),(1,5,3)]))) (RN (RL (14,[])) (RL (0,[(3,2,3),(3,5,0)])))))) (RN (RN (RN (RN (RN (RL (6,[(1,0,1)])) (RL (4,[(2,0,3),(0,0,4)]))) (RL (2,[(2,0,1),(0,5,4)]))) (RN (RN (RL (3,[(2,1,3),(1,5,2)])) (RL (2,[(0,3,4),(1,5,1),(2,2,6)]))) (RL (1,[(3,2,3),(1,2,4)])))) (RN (RN (RN (RL (1,[(2,0,2),(2,1,4)])) (RL (3,[(3,1,3),(1,5,2)]))) (RL (17,[(1,0,2)]))) (RN (RL (2,[(1,0,1),(0,3,4)])) (RL (4,[(1,0,3),(0,0,1),(3,6,4)]))))) (RN (RN (RN (RN (RL (4,[(0,0,4)])) (RL (7,[(2,0,2)]))) (RL (18,[]))) (RN (RN (RL (13,[(2,1,3),(1,5,0)])) (RL (1,[(3,2,3),(3,5,0),(1,4,6)]))) (RL (4,[(2,1,3)])))) (RN (RN (RN (RL (1,[(2,1,4),(2,0,2),(3,6,3),(1,5,7)])) (RL (2,[(3,0,3)]))) (RL (0,[(1,0,3)]))) (RN (RL (3,[(3,2,3),(3,5,1)])) (RL (0,[(3,2,3),(1,5,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (1,[(2,3,4),(2,0,2),(1,6,3)]))) (RL (3,[(0,1,2),(0,2,3)]))) (RN (RN (RL (0,[(2,0,3)])) (RL (2,[(3,0,4)]))) (RL (2,[(0,3,4),(1,1,3)])))) (RN (RN (RN (RL (2,[(3,1,2),(0,0,3),(1,5,6)])) (RL (2,[(2,0,3),(0,5,4),(1,6,1)]))) (RL (4,[(3,1,4),(1,1,3)]))) (RN (RL (4,[(0,0,1),(1,3,4),(2,6,1)])) (RL (2,[(0,0,4),(1,1,4)]))))) (RN (RN (RN (RN (RL (0,[(2,0,4),(2,3,4)])) (RL (2,[(3,3,4),(0,0,3)]))) (RL (2,[(2,0,1),(0,3,4),(2,5,6)]))) (RN (RN (RL (25,[])) (RL (2,[(2,3,4),(3,5,0)]))) (RL (2,[(3,3,4),(3,1,3),(3,6,0)])))) (RN (RN (RN (RL (2,[(3,1,2),(2,0,3),(0,6,4)])) (RL (1,[(0,0,2),(3,2,3),(1,6,4)]))) (RL (0,[(2,3,4),(1,2,4),(0,6,0)]))) (RN (RL (7,[(2,0,1)])) (RL (2,[(3,1,4),(3,5,0)])))))) (RN (RN (RN (RN (RN (RL (13,[(1,1,3)])) (RL (4,[(2,0,3),(0,0,1),(3,6,4)]))) (RL (0,[(2,0,2),(3,5,3)]))) (RN (RN (RL (0,[(0,3,4),(3,5,0)])) (RL (2,[(0,3,4),(1,5,0)]))) (RL (1,[(2,0,3),(3,5,2)])))) (RN (RN (RN (RL (6,[(2,0,1)])) (RL (1,[(2,0,3),(2,0,2),(3,6,3)]))) (RL (21,[(2,0,1)]))) (RN (RL (1,[(1,0,4),(0,2,3),(2,5,6)])) (RL (2,[(3,1,4)]))))) (RN (RN (RN (RN (RL (1,[(1,1,4),(0,2,3)])) (RL (1,[(2,0,2),(1,5,4),(3,6,3)]))) (RL (0,[(1,2,4)]))) (RN (RL (2,[(1,0,1)])) (RL (0,[(1,2,3)])))) (RN (RN (RN (RL (1,[(2,0,2),(2,1,4),(1,0,3)])) (RL (2,[(1,0,4),(2,5,1)]))) (RL (30,[]))) (RN (RL (2,[(2,0,1),(1,5,3)])) (RL (3,[(1,1,2),(2,5,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (0,[(0,0,4)])) (RL (2,[(2,0,3),(3,1,4),(1,5,6)]))) (RL (1,[(2,0,4),(2,0,2),(1,6,4)]))) (RN (RN (RL (1,[(2,1,4),(0,0,3),(1,6,2)])) (RL (2,[(3,0,4),(1,5,1)]))) (RL (0,[(3,0,3)])))) (RN (RN (RN (RL (1,[(3,2,3),(1,1,4)])) (RL (1,[(2,0,2),(1,5,4),(1,0,3)]))) (RL (1,[(0,0,2),(1,2,4)]))) (RN (RL (1,[(0,2,3),(1,2,4),(3,6,0)])) (RL (2,[(2,0,3),(0,3,4),(1,1,4)]))))) (RN (RN (RN (RN (RL (1,[(2,0,2),(3,2,3),(1,1,4)])) (RL (18,[(1,0,2)]))) (RL (4,[(3,0,4)]))) (RN (RN (RL (3,[(2,2,3)])) (RL (2,[(1,3,4),(2,5,1),(3,6,0)]))) (RL (1,[(0,2,3),(2,2,4),(3,6,0)])))) (RN (RN (RN (RL (2,[(3,1,2),(2,0,3),(0,6,4),(1,7,1)])) (RL (1,[(1,0,3),(2,5,2)]))) (RL (1,[(3,2,3),(1,2,4),(0,6,0)]))) (RN (RL (0,[(2,0,2)])) (RL (4,[(2,0,3),(3,5,4)])))))) (RN (RN (RN (RN (RN (RL (2,[(1,1,2),(1,0,3)])) (RL (2,[(2,0,4),(3,1,4)]))) (RL (2,[(2,0,1),(2,0,4),(1,6,1)]))) (RN (RN (RL (3,[(0,2,3),(1,5,0)])) (RL (2,[(0,3,4),(1,5,1),(1,0,6)]))) (RL (0,[(1,2,4),(0,5,3)])))) (RN (RN (RN (RL (1,[(2,1,4),(3,2,3),(3,6,0)])) (RL (2,[(2,0,4),(2,0,3),(3,6,4)]))) (RL (1,[(2,0,3),(2,0,2)]))) (RN (RL (3,[(0,2,3),(0,5,1)])) (RL (2,[(1,1,4),(2,5,3)]))))) (RN (RN (RN (RN (RL (4,[(2,0,4)])) (RL (2,[(2,0,3),(1,5,1)]))) (RL (3,[(2,1,2),(1,5,3)]))) (RN (RL (0,[(1,0,2)])) (RL (1,[(2,0,2),(2,2,4)])))) (RN (RN (RN (RL (3,[(2,1,2),(3,5,3)])) (RL (1,[(0,0,3),(1,5,2)]))) (RL (3,[(1,1,3),(0,5,2)]))) (RN (RL (2,[(2,0,1),(0,5,3)])) (RL (9,[(1,0,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (1,[(2,0,2),(2,3,4)]))) (RL (4,[(0,0,4),(2,5,3)]))) (RN (RN (RL (2,[(2,0,4),(3,1,2),(1,5,6)])) (RL (4,[(0,0,1),(1,5,3)]))) (RL (4,[(1,1,3),(0,0,1),(3,6,4)])))) (RN (RN (RN (RL (18,[(3,0,2)])) (RL (1,[(2,0,2),(1,5,3),(3,4,6)]))) (RL (3,[(2,1,2),(1,1,3)]))) (RN (RL (2,[(1,0,1),(0,5,4)])) (RL (2,[(1,1,4),(0,5,0)]))))) (RN (RN (RN (RN (RL (1,[(2,1,4),(0,0,3)])) (RL (1,[(1,0,2),(2,5,4)]))) (RL (1,[(3,2,3),(2,0,4)]))) (RN (RN (RL (2,[(3,3,4),(3,1,2)])) (RL (2,[(3,3,4),(1,5,1),(0,6,0)]))) (RL (2,[(2,0,3),(3,1,3),(3,6,4)])))) (RN (RN (RN (RL (2,[(3,1,2),(2,0,3),(1,6,4),(3,1,7)])) (RL (0,[(3,0,4),(1,5,2)]))) (RL (1,[(0,0,3),(1,2,4)]))) (RN (RL (2,[(2,0,1),(0,0,3),(1,6,1)])) (RL (2,[(1,0,3),(3,1,4),(3,6,0)])))))) (RN (RN (RN (RN (RN (RL (12,[(3,0,3)])) (RL (0,[(3,3,4),(3,2,3)]))) (RL (1,[(2,0,4),(0,0,2)]))) (RN (RN (RL (2,[(3,1,2),(1,3,4)])) (RL (2,[(0,3,4),(3,5,0),(2,6,1)]))) (RL (1,[(3,2,3),(1,5,4)])))) (RN (RN (RN (RL (14,[(2,2,3)])) (RL (1,[(2,0,2),(0,0,3)]))) (RL (29,[]))) (RN (RL (3,[(2,1,3),(3,5,2)])) (RL (2,[(3,1,4),(1,5,0)]))))) (RN (RN (RN (RN (RL (2,[(1,1,2),(0,3,4),(1,6,0)])) (RL (2,[(3,3,4),(2,0,3),(1,6,1)]))) (RL (0,[(0,0,4),(1,2,4)]))) (RN (RL (4,[(1,3,4),(2,5,1)])) (RL (1,[(2,0,2),(1,3,4)])))) (RN (RN (RN (RL (0,[(2,0,4),(2,0,3)])) (RL (1,[(2,0,3),(1,5,4),(3,6,1)]))) (RL (3,[(3,1,2),(1,5,3)]))) (RN (RL (4,[(1,1,3),(3,5,4)])) (RL (1,[(0,2,3),(2,5,4)])))))))))))
def stop_t : Tabs := (693,156,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (40,42)) (RL (25,0))) (RL (13,5))) (RN (RL (2,16)) (RL (44,12)))) (RN (RN (RN (RL (18,16)) (RL (34,52))) (RL (6,1))) (RN (RL (25,1)) (RL (44,52))))) (RN (RN (RN (RN (RL (25,57)) (RL (28,61))) (RL (11,10))) (RN (RL (6,3)) (RL (27,57)))) (RN (RN (RN (RL (56,57)) (RL (48,37))) (RL (9,3))) (RN (RL (29,61)) (RL (9,42)))))) (RN (RN (RN (RN (RN (RL (9,8)) (RL (27,35))) (RL (43,59))) (RN (RL (28,12)) (RL (24,10)))) (RN (RN (RN (RL (2,3)) (RL (43,35))) (RL (36,60))) (RN (RL (22,23)) (RL (58,57))))) (RN (RN (RN (RN (RL (56,60)) (RL (32,37))) (RL (32,1))) (RN (RL (9,57)) (RL (36,37)))) (RN (RN (RL (24,0)) (RL (24,60))) (RN (RL (6,5)) (RL (18,8))))))) (RN (RN (RN (RN (RN (RN (RL (36,52)) (RL (25,19))) (RL (28,52))) (RN (RL (2,1)) (RL (2,7)))) (RN (RN (RN (RL (26,10)) (RL (41,17))) (RL (22,52))) (RN (RL (2,42)) (RL (48,57))))) (RN (RN (RN (RN (RL (24,16)) (RL (30,60))) (RL (15,46))) (RN (RL (9,10)) (RL (30,62)))) (RN (RN (RN (RL (18,19)) (RL (56,49))) (RL (13,8))) (RN (RL (38,46)) (RL (11,59)))))) (RN (RN (RN (RN (RN (RL (41,57)) (RL (28,0))) (RL (9,12))) (RN (RL (28,60)) (RL (25,8)))) (RN (RN (RN (RL (6,7)) (RL (47,46))) (RL (44,8))) (RN (RL (28,20)) (RL (6,23))))) (RN (RN (RN (RN (RL (6,4)) (RL (32,52))) (RL (50,49))) (RN (RL (11,3)) (RL (41,61)))) (RN (RN (RL (18,3)) (RL (36,0))) (RN (RL (27,3)) (RL (24,4)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (48,52)) (RL (25,16))) (RL (28,4))) (RN (RL (6,54)) (RL (48,17)))) (RN (RN (RN (RL (34,42)) (RL (40,10))) (RL (9,17))) (RN (RL (9,0)) (RL (45,57))))) (RN (RN (RN (RN (RL (9,1)) (RL (29,60))) (RL (6,0))) (RN (RL (36,4)) (RL (28,8)))) (RN (RN (RN (RL (48,49)) (RL (50,35))) (RL (13,1))) (RN (RL (22,7)) (RL (11,8)))))) (RN (RN (RN (RN (RN (RL (2,0)) (RL (27,51))) (RL (9,5))) (RN (RL (13,12)) (RL (24,57)))) (RN (RN (RN (RL (50,54)) (RL (45,60))) (RL (41,49))) (RN (RL (27,19)) (RL (6,12))))) (RN (RN (RN (RN (RL (32,0)) (RL (32,42))) (RL (45,61))) (RN (RL (48,33)) (RL (40,57)))) (RN (RN (RL (6,14)) (RL (29,57))) (RN (RL (18,17)) (RL (18,42))))))) (RN (RN (RN (RN (RN (RN (RL (22,54)) (RL (25,59))) (RL (34,33))) (RN (RL (2,4)) (RL (18,1)))) (RN (RN (RN (RL (2,10)) (RL (41,37))) (RL (25,61))) (RN (RL (26,42)) (RL (58,42))))) (RN (RN (RN (RN (RL (40,8)) (RL (32,4))) (RL (25,49))) (RN (RL (27,59)) (RL (36,33)))) (RN (RN (RN (RL (38,54)) (RL (58,59))) (RL (24,17))) (RN (RL (38,52)) (RL (18,0)))))) (RN (RN (RN (RN (RN (RL (24,8)) (RL (28,16))) (RL (9,33))) (RN (RL (43,42)) (RL (25,33)))) (RN (RN (RN (RL (41,33)) (RL (48,16))) (RL (2,8))) (RN (RL (44,60)) (RL (6,42))))) (RN (RN (RN (RN (RL (32,33)) (RL (34,1))) (RL (2,35))) (RN (RL (11,42)) (RL (43,57)))) (RN (RN (RL (25,17)) (RL (40,33))) (RN (RL (41,1)) (RL (24,20))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D5 : BTree StP := BL []
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := levelEmpty
noncomputable def stop_G6x0 : List StP := [([w9,w35,w53,w66,w89,w107],[1,2,16,4,14,3,38,24,118,32,22,28,26,125,172,282,265,281,283]),([w9,w53,w62,w66,w97,w107],[20,2,49,21,24,6,104,12,1,46,495,498,490,494,496,497]),([w16,w21,w53,w66,w80,w89,w107],[6,5,13,20,8,3,1,16,18,2,35,36,33,4,41,31,9,93]),([w9,w53,w66,w80,w96,w101,w107],[9,8,49,7,14,29,46,6,20,35,145,3,768,235,769]),([w5,w53,w66,w80,w89,w101,w107],[2,60,83,8,12,6,35,1,10,43,20,81,115,100,16,9,70,74,813,814])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w34,w56,w66,w80,w89,w107],[6,5,2,10,8,9,4,30,3,1,26,19,17,110,96,14,11,260,261,259]),([w9,w34,w41,w66,w80,w89,w107],[6,16,2,102,1,5,3,12,11,50,7,33,46,29,268,269,265]),([w41,w57,w62,w66,w80,w89,w107],[21,5,6,10,7,12,3,1,91,71,96,48,41,99,50,80,36,74,33,70,90,94,84,64,45,338]),([w57,w62,w66,w80,w89,w99,w107],[6,16,10,9,5,7,3,11,12,68,108,141,138,36,74,89,33,43,105,70,90,71,91,94,84,64,103,338]),([w9,w57,w62,w66,w80,w96,w107],[6,5,12,3,1,14,46,49,7,8,111,114,10,153,29,36,74,43,127,135,94,84,741]),([w3,w9,w53,w66,w80,w96,w107],[9,8,49,6,7,14,29,1,46,60,20,5,143,770,171,771]),([w3,w5,w53,w66,w80,w89,w107],[2,3,9,6,8,1,16,12,10,35,36,33,5,20,108,50,7,70,84,14,816,817])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w53,w66,w80,w89,w94,w107],[5,2,20,8,6,83,26,12,3,10,1,142,17,11,271,273,272]),([w9,w53,w66,w80,w89,w94,w107],[16,2,6,83,12,5,1,3,11,20,8,46,29,124,271,272]),([w53,w66,w80,0xff444444ff44ff44,w89,w107],[5,2,88,6,8,4,26,3,24,14,13,9,1,17,333,335,334,336]),([w38,w57,w62,w66,w80,w88,w107],[21,6,5,10,3,12,7,8,14,122,91,71,29,110,41,99,36,74,89,60,146,70,90,140,95,34]),([w10,w58,w62,w66,w98,w107],[1,5,12,4,2,10,3,46,15,58,73,65,22,17,20,47,24,172,397,553,554])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BL stop_G6x2))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LL stop_B stop_W stop_I5 stop_G6x2_ok))
noncomputable def stop_G7x0 : List StP := [([w38,w57,w62,w66,w80,w89,w107],[1,13,39,21,3,15,5,10,9,16,7,4,40,11,103,50,22,47,28,24,14,397,419,420,185,0]),([w9,w48,w53,w62,w66,w89,w107],[5,1,9,2,3,11,4,18,23,15,28,14,54,27,17,8,51,29,16,394,499,654,653,504,345,640,651,493]),([0xaaaaaa00ffffff00,w53,w62,w66,w80,w89,w107],[21,6,2,18,3,14,32,19,44,5,17,1,27,16,665,664,666,157,162,545,304,541,433,667,668,669]),([w0,w40,w53,w62,w66,w89,w106],[6,2,21,147,14,4,11,64,59,19,5,54,1,113,27,17,67,20,3,673,660,672,430,650,670,671,674]),([w0,w9,w40,w53,w62,w66,w89],[1,2,11,3,21,4,14,18,15,5,64,28,54,27,17,67,29,8,77,172,685,674,671,504,374,492,672]),([w9,w53,w57,w62,w66,w89,w107,w110],[1,2,12,3,5,6,67,11,32,24,18,148,86,10,43,71,48,36,136,4,490,739,738,740,359])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w0,w9,w34,w53,w66,w89,w107],[1,2,11,3,16,4,14,18,38,15,28,17,26,29,76,8,51,35,172,285,265,284,235,286,248,0]),([w38,w62,w66,w80,w83,w89,w107],[39,13,1,7,25,21,15,10,16,28,4,20,22,172,392,395,396,397]),([w0,w9,w53,w62,w66,w98,w107],[6,31,18,11,2,24,14,63,3,4,46,58,22,55,59,15,29,104,51,21,28,491,373,499,500,486]),([w53,w62,w66,w80,w89,w97,w107],[21,2,44,24,14,20,533,496,535,532,534,490,0]),([0x0000ff550000ff00,w40,w53,w62,w66,w80,w107],[15,1,23,3,5,2,18,66,19,9,40,34,80,504,327,637,638]),([w48,w53,w62,w66,w89,w106,w107],[21,6,14,11,2,16,8,54,18,4,113,9,1,20,22,19,3,397,652,650,649,640,651,354])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w53,0xee00ee00eeeeeeee,w66,w80,w89,w107],[10,7,9,16,6,11,14,2,62,17,168,214,176,210,213]),([w9,w53,w62,w66,w98,w107,w110],[6,31,18,24,2,12,11,3,46,58,22,59,15,67,55,20,21,28,133,63,4,491,490,492,493,0]),([w53,w62,w66,0xff00aa00ffffaaaa,w80,w89,w107],[6,16,2,20,3,39,53,14,7,10,17,13,1,28,44,11,18,25,22,481,544,483,157,162,543,545,410,541,391,546]),([w5,w53,w62,w66,w80,w89,w96,w107],[6,2,7,9,8,10,12,1,26,79,21,33,49,14,822,609,359,823,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w53,w63,w66,w89,w104,w107],[67,11,76,2,8,86,61,15,18,5,68,1,37,30,171,176,221,222,220]),([w35,w53,w66,w80,w89,w107],[16,2,3,8,15,38,88,4,17,14,26,22,234,298,297,299,241,237,300,0]),([w38,w54,w62,w66,w80,w89,w107],[22,3,19,21,4,73,10,27,14,92,435,434,436,394,437,395]),([w54,w62,w66,w80,w89,w98,w107],[10,6,26,5,7,102,4,53,18,15,65,78,38,31,92,8,14,536,533]),([w48,w53,0xeecceeccffccffcc,w66,w80,w89,w107],[5,3,8,9,13,1,88,6,16,397,643,642,297,157,641]),([0x44cc44cc00cc00cc,w48,w53,w66,w80,w89,w107],[28,22,4,21,8,1,9,23,15,16,10,7,397,435,646,647,297,645]),([0x4444444400440044,w53,w54,w66,w80,w89,w107],[28,1,8,22,6,10,18,38,4,7,536,435,796,241,174,795])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w53,w66,w80,w89,w96,w101,w107],[2,10,37,11,14,57,15,13,26,25,1,609,533,171,813,235,815,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w5,w53,w62,w66,w80,w89,w107],[1,8,12,25,13,23,4,3,10,15,19,17,5,20,47,32,24,394,223,455,456,162,157,406,380,399,276]),([w53,w66,w76,w80,0xffcceeccffcceecc,w89,w107],[9,13,25,3,7,1,15,23,20,16,14,2,4,89,18,508,397,506,507,210,175]),([0x00005500ff00ff00,w53,w62,w66,w80,w89,w107],[3,1,5,12,19,13,27,4,24,22,17,41,48,149,354,394,223,567,373,157,162,568]),([w9,w53,w60,w62,w66,w80,w107],[6,2,34,9,8,29,16,3,1,40,7,63,28,19,20,774,352,775,197,403,504,590,776]),([w53,w62,w66,w80,w89,w96,0xffffffaaffaaffaa,w107],[6,2,8,9,14,10,26,1,7,79,5,33,49,820,609,392,815,234,821,189]),([0xaa00ff00aa00aa00,w53,w62,w66,w80,w89,w107],[40,1,7,9,13,4,19,20,27,17,16,11,14,10,394,844,258,845,157,162,293,276,585]),([w53,w62,w66,w80,0xffaaaaaaffaaffaa,w89,w107],[7,9,13,1,5,18,4,19,65,15,73,25,17,14,21,22,32,172,849,157,162,848,304,779,381,242])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w34,w55,w66,w80,w89,w107],[137,30,11,17,2,3,38,7,16,14,36,235,241,325,328,326]),([w9,w53,w59,w62,w66,w80,w107],[1,49,21,15,2,8,34,3,16,39,7,63,13,5,19,28,85,589,345,588,590,395]),([w42,w53,w62,w66,w80,w89,w107],[32,6,21,2,3,9,116,5,18,12,1,27,17,8,44,327,676,675,504,677,172,157,162]),([w53,w66,w80,w83,0xffeeeeeeffeeeeee,w89,w107],[9,32,13,18,15,1,25,3,7,14,536,171,707,706,235,708,210])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([0x5500550000005500,w53,w62,w66,w80,w89,w107],[1,13,56,12,16,4,23,11,7,15,47,28,22,17,5,20,27,394,330,398,466,162,157,406,467,469]),([0x0044444400444444,w53,w66,w80,w83,w89,w107],[9,32,30,4,15,3,7,13,1,25,536,235,496,171,709,236,299]),([w53,w57,w62,w66,w80,w89,w107,0xffffffffaaaaffaa],[6,11,7,2,10,12,1,3,5,16,43,48,33,45,725,172,726,276,189,403,0]),([w9,w41,w53,w62,w66,w80,w89,w107],[6,2,9,21,1,12,11,3,10,7,5,92,31,33,29,747,468,748,517,414,276,374,0]),([0xaa00aa00aa00ff00,w53,w62,w66,w80,w89,w107],[5,2,3,7,4,9,11,14,6,20,27,18,17,643,394,836,667,835,157,304]),([0xaa00aa00ff00aa00,w53,w62,w66,w80,w89,w107],[7,9,4,13,10,3,16,41,96,1,643,517,394,378,157,339])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w53,w66,w80,0xff444444ff444444,w89,w107],[4,2,25,15,38,10,1,3,101,18,14,13,235,234,233,236,238,232]),([w16,w53,w66,w76,w80,w89,w107],[9,13,25,23,1,15,3,7,4,20,22,10,18,508,397,506,233,510,299,0]),([w53,w62,w66,w76,w80,w89,w107,0xffffffffff00aa00],[6,16,2,7,20,9,3,21,1,25,13,18,41,36,33,93,24,508,210,299,511,242,249]),([w9,w42,w53,w62,w66,w80,w89,w107],[21,6,2,9,5,1,12,3,11,18,56,31,33,29,676,675,345,341,276,172])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w21,w53,w62,w66,w76,w80,w89,w107],[21,6,13,7,20,3,25,1,2,18,9,16,41,36,33,93,10,508,512,175,0]),([w9,w53,w62,w66,w80,w89,w92,w107],[16,6,2,9,5,3,11,12,1,32,20,8,43,46,33,29,610,611,374,186,255,341]),([w53,w56,w62,w66,w80,w89,w107],[3,1,30,151,24,7,2,17,4,9,22,19,13,354,258,352,259,394,162,744,0]),([w53,w58,w62,w66,w80,w89,w107],[4,15,9,8,1,2,38,65,3,40,47,19,24,21,7,359,223,825,394,157,162,258,381,829,276])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([0x00eeeeee00eeeeee,w53,w66,w80,w89,w107],[4,10,22,25,28,8,9,61,6,1,13,18,171,168,170,172,169]),([w53,w62,w66,0xff00aa00ff00ff00,w80,w89,w107],[3,5,1,13,7,9,27,4,22,41,18,19,354,394,352,400,157,162,573]),([0x5555005500000000,w53,w57,w62,w66,w80,w89,w107],[6,2,10,7,3,12,5,1,11,21,43,48,33,45,727,172,728,468,723,722,492,0]),([w9,w53,w62,w66,w80,w89,w99,w107],[6,2,9,16,12,32,3,1,11,20,8,68,46,21,33,29,751,276,757,468,186,255,172,758,759,0]),([w53,w62,w66,0xff00aa00aa00aa00,w80,w89,w107],[25,7,9,13,1,23,4,19,20,15,11,17,22,10,18,14,394,819,372,157,162,818,467,242])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w38,w53,0xaaffffff00000000,w62,w66,w80,w89,w107],[6,2,3,8,1,21,13,39,16,10,24,5,20,41,50,31,36,33,394,399,401,402]),([w38,w53,w62,w66,w80,w89,0xffffaaff00000000,w107],[6,2,3,8,12,16,10,1,21,13,24,5,20,41,50,31,36,33,87,394,399,401,389,388,421]),([w9,w53,w62,w66,w80,w95,w107],[46,1,2,7,15,5,3,14,66,19,23,63,12,28,20,34,504,501,189,352,341,502,503,505]),([w53,w62,w66,w80,w89,0xffffaaaa00ff00aa,w107],[6,5,2,20,8,4,12,27,24,7,17,1,26,19,29,538,380,537,172,373,157,162,540,539,541]),([w53,w62,w66,w80,w89,w92,w107],[5,2,37,26,1,30,17,12,57,32,3,609,188,610,157,338]),([w53,w62,w66,w80,w89,w99,w107],[7,24,2,109,12,3,15,44,25,13,11,1,17,57,609,175,751,172,157,381,752,753]),([w9,w53,w62,w66,w80,w96,w107],[6,2,9,8,29,46,3,7,1,14,63,154,28,19,12,44,25,345,741,189,384,504,491,0]),([w3,w53,w66,w80,w89,w96,w107],[7,2,10,9,15,14,1,30,19,26,25,11,609,235,816,810,171,234,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w9,w12,w53,w63,w66,w80,w107],[1,2,34,29,43,3,9,15,8,68,49,39,19,20,45,28,85,14,5,184,198,196,197,195,176,199,191,200]),([w9,w34,w53,w66,w80,w89,w91,w107],[2,6,16,5,3,11,1,12,20,8,35,29,262,275,263,235,267,255,280,172,0]),([w9,w12,w34,w53,w66,w80,w107],[1,2,34,9,29,16,38,8,15,3,49,20,45,85,14,35,13,262,289,200,197,265,248,254,250,270]),([w34,w53,w66,w80,w89,w105,w107],[22,16,14,6,10,38,1,7,35,8,294,262,291,293,292,295,274]),([w53,w57,w62,w66,w80,w89,w91,w107],[6,11,2,3,5,12,10,1,43,71,48,36,70,87,24,64,352,276,737,374,359,735,354,723,722,724,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w34,w53,w66,w79,w80,w89,w107],[2,3,9,4,6,5,10,7,1,25,30,13,28,14,35,16,319,241,318,321,262,320,163,322]),([w34,w53,w66,w78,w80,w89,w107],[4,55,15,38,26,1,3,12,2,7,13,35,33,235,330,329,241]),([w10,w53,w62,w66,w89,w109],[30,15,10,3,4,75,19,98,1,2,12,21,22,606,374,223,623,624,625]),([w10,w40,w53,w62,w66,w89],[30,15,4,3,23,19,12,1,5,10,2,48,31,22,671,223,354,695,696,697])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w10,w53,w63,w66,w89,w107],[11,2,4,62,8,12,43,6,1,5,188,171,223,225]),([w10,w34,w53,w66,w89,w107],[4,30,19,38,26,3,12,22,6,1,18,35,235,312,223,313,265,274]),([w22,w38,w53,w62,w66,w80,w89,w107],[6,13,8,3,21,1,2,9,16,10,24,39,4,5,20,41,50,31,36,33,258,446,211,400]),([w10,w53,w62,w66,w98,w107],[30,4,15,10,3,58,12,19,1,46,345,223,397,491,557,555,556,483,0]),([w9,w53,w62,w66,w80,w89,w91,w109],[6,2,16,12,48,3,11,1,9,20,8,46,21,33,105,29,4,607,374,608,352]),([w9,w53,w57,w62,w66,w80,w88,w107],[6,2,14,29,5,1,3,12,49,8,10,7,43,48,60,729,352,355,384,742,403,0]),([w10,w53,w58,w62,w66,w89,w107],[4,15,1,3,12,38,19,65,2,40,47,24,21,359,223,825,394,312,224,354,374,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_G7x15 : List StP := [([w34,w53,w66,w80,w89,w91,w107],[3,22,16,1,17,12,26,35,10,51,4,274,278,276,275,277,279,262,0]),([w34,w53,w66,w80,w89,w90,w107],[22,16,14,38,6,11,19,18,4,17,26,35,247,302,304,241,303]),([w11,w53,w62,w66,w80,w88,w107],[15,42,119,1,29,2,26,37,12,3,47,19,28,13,24,22,34,359,189,358,357,353,360,361]),([w4,w53,w62,w66,w80,w88,w107],[15,42,25,1,2,23,12,29,3,37,7,47,28,13,24,5,20,56,392,352,189,416,415,353,417]),([w38,w53,w62,w66,w80,w89,w91,w107],[6,2,3,8,12,16,10,1,21,13,5,20,41,50,31,36,33,87,24,394,446,211,389,388,390,421]),([w9,w38,w53,w62,w66,w80,w88,w107],[6,2,12,21,1,3,14,8,13,16,49,106,10,7,5,29,41,129,46,36,60,95,34,395,356,423,447,0]),([w9,w53,w62,w66,w80,w88,w109],[15,37,26,75,2,3,42,44,1,12,19,29,21,22,63,34,606,384,189,612,194])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
noncomputable def stop_G7x16 : List StP := [([w34,w53,w66,w75,w80,w89,w107],[22,16,1,3,19,38,4,14,15,26,13,35,17,20,172,247,244,337,0]),([w53,w62,w66,w75,w80,w98,w107],[45,8,13,1,46,7,4,3,58,18,15,25,22,69,24,21,19,78,59,172,352,483,480,558]),([w53,w62,w66,w80,w89,w91,w109],[37,16,30,2,6,75,1,26,9,97,17,13,57,3,11,4,188,354,276,607,394,352])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
noncomputable def stop_G7x17 : List StP := [([w9,w53,w63,w66,w80,w88,w107],[42,37,66,61,15,1,3,43,2,12,49,79,5,34,171,194,189,192,190,195,196,176]),([w9,w34,w53,w66,w80,w88,w107],[42,37,66,15,38,26,1,2,12,3,35,60,13,34,235,189,193,288,265,287,254]),([w53,w66,w80,w89,0xffff444444444444,w107],[83,30,26,2,17,38,8,1,60,139,18,235,308,309,307,237,278,274,310]),([w4,w38,w53,w62,w66,w80,w88,w107],[6,2,12,3,1,14,16,13,7,21,8,106,56,25,29,41,10,50,36,60,95,34,424,395,0]),([w53,w62,w66,w76,w80,w88,w107],[16,2,15,8,1,3,30,42,23,7,25,12,19,28,13,18,22,10,52,34,508,513,514,515,356,353,516]),([w53,w57,w62,w66,w80,w88,w107],[15,42,29,2,1,3,38,7,37,40,12,47,19,28,13,24,22,359,189,352,729,353,730,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
noncomputable def stop_G7x18 : List StP := [([w5,w10,w53,w62,w66,w89,w107],[6,2,3,4,12,19,21,10,1,16,27,17,5,47,32,24,394,828,223,827,374,224,312,373,354])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x18_ok : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
noncomputable def stop_G7x19 : List StP := [([w22,w34,w53,w66,w80,w89,w107],[26,22,38,11,18,3,17,1,13,8,35,107,247,235,242,246]),([w22,w53,w62,w66,w80,w98,w107],[15,30,58,8,13,10,25,22,3,19,1,17,4,39,45,387,483,242,482]),([w53,w62,w66,w80,w91,w98,w107],[15,30,3,46,2,10,7,12,19,58,1,69,25,21,22,13,78,97,51,483,276,352,486,485,172]),([w40,w53,w62,w66,w78,w80,w89],[45,1,12,13,4,5,23,3,15,123,22,17,27,20,172,384,698,699]),([w0,w53,w62,w66,w80,w89,w91],[23,3,19,5,13,97,4,1,14,51,27,22,17,9,64,77,18,172,354,755,352,756,366])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x19_ok : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
noncomputable def stop_G7x20 : List StP := [([w12,w53,w62,w66,w76,w80,w107],[1,25,45,13,3,23,7,34,8,15,20,22,19,28,18,14,37,30,10,397,249,518,516,519,415,520]),([w10,w53,w62,w66,w80,w89,w109],[15,57,4,75,98,1,3,12,19,2,44,13,21,22,606,223,374,623,624,625]),([w10,w40,w53,w62,w66,w80,w89],[15,4,57,23,12,5,3,1,19,2,44,13,48,31,22,671,223,354,695,696,697]),([w0,w9,w53,w62,w66,w89,w91],[5,2,55,23,3,4,14,131,76,64,120,126,31,77,464,172,188,760])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x20_ok : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
noncomputable def stop_G7x21 : List StP := [([0x0000eeeeeeeeeeee,w53,w66,w80,w89,w107],[10,8,3,26,15,2,39,61,13,1,43,14,171,168,210]),([w10,w53,w63,w66,w80,w89,w107],[61,8,43,4,2,12,6,1,13,3,5,100,188,171,223,225]),([w12,w34,w53,w66,w74,w80,w107],[30,3,9,34,15,38,1,16,2,8,18,10,28,19,13,35,22,25,29,235,249,252,251,253,254]),([w8,w34,w53,w66,w80,w89,w107],[2,10,14,1,5,15,30,8,9,4,16,3,18,7,12,35,13,262,264,258,257,244,265,263,243,0]),([w9,w34,w53,w66,w80,w89,w107,w108],[2,6,16,1,3,11,5,12,18,7,35,29,262,266,267,265,263,185,270,0]),([w10,w34,w53,w66,w80,w89,w107],[4,15,38,26,1,3,12,19,2,13,35,235,223,312,274,265,313]),([w10,w53,w62,w66,w84,w89,w107],[6,2,3,4,12,155,19,10,73,1,47,17,20,21,369,366,223,370,371,312,224,373,354,374]),([0x0000ffaaffaaffaa,w53,w62,w66,w80,w89,w107],[26,6,2,10,3,4,12,73,19,1,47,17,32,24,223,375,376,157,162,378,258,377,379,380,381,276]),([w10,w38,w53,w62,w66,w89,w107],[4,15,8,23,1,65,16,12,13,3,19,47,24,5,31,22,392,394,223,224,312,374,354,459]),([w10,w53,w62,w66,w80,w98,w107],[1,8,12,13,31,4,7,25,3,15,19,17,150,69,172,345,557,397,483,556,555,491]),([w9,w40,w53,w62,w66,w80,w89,w108],[6,2,21,12,5,1,3,11,9,72,45,48,4,31,33,29,679,352,680,681,394,374,682]),([w12,w53,w57,w62,w66,w80,w107],[6,2,10,5,8,3,34,45,7,1,40,29,24,19,47,28,14,732,352,581,197,731,397,355]),([w53,w57,w62,w66,w80,w89,w107,w108],[6,11,7,2,24,5,1,12,3,21,43,71,48,36,33,128,87,45,172,355,733,734,468,276,724,403,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x21_ok : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
noncomputable def stop_G7x22 : List StP := [([w12,w49,w53,w62,w66,w80,w107],[1,5,45,13,3,34,7,23,8,15,29,37,22,16,28,14,19,20,66,397,197,585,580,582,583,584]),([w9,w40,w53,w62,w66,w80,w88],[1,23,5,2,9,15,14,3,37,66,12,63,19,44,20,45,48,504,189,686,671,384,194]),([w12,w53,w62,w66,w80,w83,w107],[18,10,45,3,13,7,34,25,28,8,156,22,19,14,536,464,710])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x22_ok : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BL stop_G7x4)) (BN (BN (BN (BL stop_G7x5) (BL stop_G7x6)) (BN (BL stop_G7x7) (BL stop_G7x8))) (BN (BN (BL stop_G7x9) (BL stop_G7x10)) (BL stop_G7x11)))) (BN (BN (BL []) (BN (BN (BN (BL stop_G7x12) (BL stop_G7x13)) (BL stop_G7x14)) (BN (BL stop_G7x15) (BN (BL stop_G7x16) (BL stop_G7x17))))) (BN (BL stop_G7x18) (BN (BL stop_G7x19) (BN (BL stop_G7x20) (BN (BL stop_G7x21) (BL stop_G7x22)))))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x3_ok))) (LL stop_B stop_W stop_I6 stop_G7x4_ok)) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x5_ok) (LL stop_B stop_W stop_I6 stop_G7x6_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x7_ok) (LL stop_B stop_W stop_I6 stop_G7x8_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x9_ok) (LL stop_B stop_W stop_I6 stop_G7x10_ok)) (LL stop_B stop_W stop_I6 stop_G7x11_ok)))) (LN (LN levelEmpty (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x12_ok) (LL stop_B stop_W stop_I6 stop_G7x13_ok)) (LL stop_B stop_W stop_I6 stop_G7x14_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x15_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x16_ok) (LL stop_B stop_W stop_I6 stop_G7x17_ok))))) (LN (LL stop_B stop_W stop_I6 stop_G7x18_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x19_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x20_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x21_ok) (LL stop_B stop_W stop_I6 stop_G7x22_ok)))))))
noncomputable def stop_G8x0 : List StP := [([w9,w53,w63,w66,w80,w89,w107],[2,4,12,6,1,3,61,55,43,62,5,121,17,29,177,185,173,186,176,188,187,0]),([w18,w53,w63,w66,w80,w89,w107],[4,2,62,17,8,68,1,11,3,5,81,20,7,37,29,18,171,176,202,201,174,175,203]),([w20,w53,w63,w66,w80,w89,w107],[13,8,68,6,3,22,39,1,43,7,18,4,5,81,9,51,177,211,176,212,0]),([w9,w34,w53,w66,w80,w89,w107],[4,22,16,12,6,1,28,38,26,35,11,234,240,185,235,262,256,241,0]),([0x5500000055000000,w38,w53,w62,w66,w80,w89,w107],[39,13,23,4,16,3,15,1,5,20,10,50,7,22,397,395,392,389,388,185,398,404,0]),([w53,w62,w66,w80,w89,0xffff5500ffff5500,w107],[6,14,16,10,21,8,4,2,1,11,24,3,56,395,352,408,407,405,406,354,353]),([w4,w38,w53,w62,w66,w80,w89,w107],[1,12,4,3,16,23,15,2,25,11,10,50,22,28,397,395,393,166,422,389,388,398,0]),([w9,w53,w62,w66,w80,w98,w107],[1,12,49,31,6,7,4,25,3,2,20,21,29,352,489,185,488,414,487,479,172,484,0]),([w53,w62,w66,w76,w80,w89,w107],[9,6,7,4,16,20,2,1,28,25,13,14,21,18,166,511,352,506,509,414,394,410,354,353,517,162,157,0]),([w19,w53,w62,w66,w80,w89,w98,w107],[25,13,9,7,4,53,1,15,20,31,5,18,8,508,397,352,523,521,414,484,410]),([w9,w39,w53,w62,w66,w80,w107],[4,17,23,55,1,12,2,5,78,3,31,48,36,345,185,595,387,464,395,594,597,596,0]),([w40,w48,w53,w62,w66,w80,w89,w107],[8,23,5,15,59,3,1,9,19,16,4,31,80,464,327,648,640,630,635,426,629,639]),([w53,w57,w62,w66,w80,w89,w107],[9,6,10,7,4,1,5,2,14,40,24,33,185,724,723,352,722,172,409,359,354,353,403,0]),([w0,w9,w53,w62,w66,w80,w89,w107],[1,21,13,3,4,14,5,28,27,17,11,18,172,766,374,341,500,345,352,186,255,452,296,0]),([w53,0xaaffaaaaaaffaaaa,w62,w66,w80,w89,w107],[4,17,53,2,32,18,26,7,9,22,1,19,37,395,345,780,781,354,353,782]),([w53,0xaaffaaffaaaaaaaa,w62,w66,w80,w89,w107],[2,7,9,6,20,24,19,16,1,17,11,12,68,26,395,804,803,354,801,398,802,162,157,352,345])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w53,w62,w66,w80,0xff00ffff00000000,w89,w107],[6,2,18,23,37,7,5,10,4,36,11,175,384,345,234,783])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w53,w63,w66,w74,w80,w89,w107],[2,4,117,6,3,9,61,13,1,5,36,33,11,8,82,14,177,166,165,167,173,176,0]),([w53,w63,w66,w80,w89,w106,w107],[14,35,6,8,7,9,11,5,62,1,17,82,20,3,176,180,183,181,182,179,171,173,184,175]),([w34,w53,w66,w74,w80,w89,w107],[4,22,25,10,28,9,18,38,13,35,6,1,11,235,234,166,239,163,241,0]),([w11,w53,w62,w66,w80,w89,w107],[5,1,10,12,6,40,4,2,3,24,352,350,185,341,348,347,349,353,354,0]),([w4,w53,w62,w66,w80,w89,w107],[1,12,16,10,6,4,21,7,2,24,5,20,8,3,352,413,185,412,411,414,410,394,353,354,391,0]),([w53,0xaaffaaff00000000,w62,w66,w80,w89,w107],[3,16,2,24,15,27,39,19,20,17,107,12,41,4,11,354,395,442,440,157,162,352,345,443]),([w38,w53,w62,w66,w74,w80,w89,w107],[9,13,4,23,3,16,15,1,5,20,10,50,22,32,397,395,392,389,388,444,391,445,398,0]),([w9,w38,w53,w62,w66,w80,w89,w107],[1,12,21,4,3,15,2,16,10,5,11,32,130,28,397,395,447,448,391,418,389,388,398,0]),([w53,w62,w66,w74,w80,w98,w107],[4,15,30,9,10,3,58,25,2,7,1,17,14,18,112,114,8,345,166,477,414,352,464,476,478,387,201,0]),([w53,w62,w66,w76,w80,w89,w98,w107],[9,13,25,7,4,53,1,15,20,31,21,18,3,508,397,352,511,472,474,166,506,410,521,522,464]),([w53,w62,w66,w80,w89,w98,w107,w110],[6,2,39,27,7,12,18,17,26,24,69,44,72,20,4,414,531,446,522,530,527,352,528,529,472,474,490,345,508,0]),([w20,w53,w62,w66,w80,w89,w98,w107],[2,6,39,26,7,12,53,20,17,11,1,69,44,4,51,414,549,211,526,352,547,522,483,472,474,548,212,345,508,524,0]),([w49,w53,w62,w66,w80,w89,w107],[4,9,15,1,7,23,2,5,55,28,345,185,578,387,577,464,579,0]),([w53,w62,w66,w80,w83,w89,w107],[4,9,15,32,2,7,1,25,13,28,117,345,166,706,387,464,704,705,162,157,391,172,0]),([0x5555550055555500,w53,w62,w66,w80,w89,w107],[6,7,9,10,11,19,16,4,21,2,1,24,395,717,352,392,715,714,716,354,353]),([w0,w53,w62,w66,w89,w106,w107],[5,8,54,24,4,86,14,2,27,18,11,20,3,183,234,718,720,719,373,500,0]),([w9,w53,w62,w66,w77,w80,w89,w107],[1,13,21,4,14,40,3,11,17,5,27,28,20,172,765,341,354,353,764,352,345,504,208,205,186,255,500]),([w0,w9,w53,w62,w66,w89,w107],[5,2,11,4,27,17,24,59,54,3,14,29,76,1,8,51,387,188,172,766,345,500,341,0]),([0x5555555555005500,w53,w62,w66,w80,w89,w107],[44,7,10,6,21,19,32,2,18,27,17,12,395,234,792,353,791,345,352])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w53,w62,w66,w80,0xffff0000ff000000,w107],[23,8,10,2,44,7,39,3,20,210,345,234,793]),([w53,w62,w66,w80,w89,0xffff00ffffff0000,w107],[4,22,28,27,11,12,9,6,41,10,177,234,352,806,807])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w53,w62,w66,w80,0xffaaffaa00000000,w89,w107],[40,7,1,24,2,17,4,14,5,13,3,41,27,36,11,354,207,341,363,362,364,345,352]),([w9,w53,w62,w66,w80,w89,w107,w109],[6,16,2,9,3,40,1,11,54,28,26,17,21,44,384,605,185,604,606,352,600,602,374,255,186,345,0]),([w53,w62,w66,w77,w80,w89,w109],[6,77,2,8,10,19,14,11,9,98,17,144,21,4,18,39,384,616,207,615,613,614,606]),([w40,w53,w62,w66,w80,0xff55ff55ff00ff00,w89,w107],[8,15,23,5,59,3,1,9,19,40,39,31,80,464,327,636,633,634,635,426,639,0]),([w40,w53,w62,w66,w80,w89,w106,w107],[2,8,23,15,9,56,1,11,5,19,16,27,54,44,3,464,430,181,663,178,182,661,629,630,353,0]),([w40,w53,w62,w66,w77,w80,w89],[1,3,2,10,7,17,14,9,23,5,13,4,11,77,67,27,36,18,354,207,688,687,430,172,353,689,671]),([w9,w53,w57,w62,w66,w80,w89,w107],[1,12,13,5,4,11,3,15,40,54,10,7,28,29,172,352,724,409,185,723,722,374,464,0]),([w9,w53,w62,w66,w89,w107,w110],[23,15,5,2,76,12,3,24,59,11,20,31,32,4,387,188,738,234,492,490,493,464,345,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_G8x5 : List StP := [([w53,w63,w66,w77,w80,w89,w107],[3,2,61,6,1,62,4,5,20,11,17,14,18,9,72,209,175,207,206]),([w34,w53,w66,w77,w80,w89,w107],[22,19,16,7,6,1,14,25,10,4,5,13,11,35,17,234,290,207,241,274,204,235,252,0]),([w0,w34,w53,w66,w80,w89,w107],[19,5,24,6,14,26,2,20,3,35,18,17,4,234,241,306,301,305,235,0]),([w37,w53,w62,w66,w80,w89,w107],[56,1,23,30,2,9,17,11,5,4,13,27,3,40,18,39,36,14,354,207,428,427,394,430,426,352,345,429]),([w37,w38,w53,w62,w66,w80,w89,w107],[1,3,13,9,4,16,23,15,19,56,22,5,20,10,50,397,395,431,384,388,389,301,432]),([0x0000000055005500,w38,w53,w62,w66,w80,w89,w107],[3,9,6,4,19,16,2,23,22,1,15,40,18,10,50,397,395,438,389,388,207,398,421,0]),([w38,w53,w62,w66,w77,w80,w89,w107],[6,2,3,21,19,4,14,22,16,23,27,15,17,20,24,395,384,394,449,433,451]),([w0,w38,w53,w62,w66,w80,w89,w107],[3,6,14,21,4,19,2,16,22,1,10,5,18,41,24,115,397,395,453,398,389,388,433,421,0]),([w53,w62,w66,w77,w80,w89,w98,w107],[1,25,14,13,7,53,20,4,15,11,21,22,69,18,9,72,397,207,525,354,384,472,474,205,208,524,522,345,483,352,526]),([w0,w53,w62,w66,w80,w89,w98,w107],[1,14,25,13,7,53,18,4,15,24,22,78,20,9,21,69,59,51,397,301,522,345,474,472,475,352,365,542,296,452,0]),([w53,w62,w66,0xff00ff00aa00aa00,w80,w89,w107],[6,21,2,8,9,20,11,19,16,27,4,17,10,14,384,207,620,619,617,618,345,352]),([w48,w53,w62,w66,w80,w89,w107],[7,6,9,18,16,3,1,19,5,13,14,21,301,648,397,644,640,354,426,655,345,352,157,162,0]),([w9,w40,w53,w62,w66,w80,w89,w107],[1,2,27,5,9,17,3,55,54,16,28,44,464,185,678,430,352,629,630,345,172,353,186,255,341,684,0]),([w0,w40,w53,w62,w66,w80,w89],[6,8,64,3,9,14,21,1,2,5,17,4,18,27,39,132,692,301,353,691,430,354,690,639,327,172,446,671,0]),([w53,w62,w66,w80,0xffaaffaaaaaaaaaa,w89,w107],[6,8,24,9,25,40,2,19,17,11,21,14,384,207,787,786,785,425,345,352]),([w53,w54,w62,w66,w80,w89,w107],[10,8,6,3,5,9,1,13,32,7,14,210,301,798,536,797,345,352,157,433,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
noncomputable def stop_G8x6 : List StP := [([w53,w62,w66,w80,w89,0xffffff0000000000,w107],[6,23,37,2,20,7,14,10,11,18,175,384,352,721,234,450,338]),([w13,w53,w62,w66,w80,w107],[21,8,29,34,5,7,2,18,12,49,9,210,234,794,677,772,387,352]),([w13,w53,w62,w66,w80,w89,w107],[4,23,22,11,12,17,27,1,32,9,387,234,352,794,772,210]),([w53,w62,w66,w89,w104,w107],[23,67,15,19,30,134,2,86,10,16,18,1,37,11,234,345,824,221,660,354,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x6_ok : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
noncomputable def stop_G8x7 : List StP := [([w53,w62,w66,w80,w89,w95,w98,w107],[2,24,17,26,7,30,53,1,42,12,25,8,508,352,566,464,472,474,569,218,565,414,397]),([0x0000555500000000,w53,w62,w66,w80,w89,w107],[1,2,18,26,8,10,4,23,9,15,19,13,16,3,14,5,7,37,11,464,226,576,574,352,572,339,341,0]),([0x0000ffff0000aaaa,w53,w62,w66,w80,w89,w107],[53,15,30,2,8,10,4,9,16,1,3,14,40,34,387,226,352,628,626,627,346]),([0x5555555555550000,w53,w62,w66,w80,w89,w107],[2,17,9,11,7,4,23,5,30,28,22,1,27,13,52,464,317,833,834,338,339,341,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x7_ok : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
noncomputable def stop_G8x8 : List StP := [([w53,w62,w66,w80,w89,w95,w107],[26,2,24,8,14,30,23,15,1,7,19,5,11,12,4,464,218,565,566,564,539,162,157,341,0]),([0x00000000ffffaaaa,w53,w62,w66,w80,w89,w98,w107],[17,2,10,53,7,30,25,42,22,1,12,3,508,387,352,570,559,571,472,414,397,539]),([w53,w59,w62,w66,w80,w89,w107],[23,15,8,30,2,10,7,5,4,1,19,39,9,13,37,152,11,387,226,587,586,354,439,339,0]),([w53,w62,w66,w80,w89,0xffff5555ffff0000,w107],[26,2,1,11,4,3,9,15,116,23,30,5,13,8,52,14,464,317,658,656,352,657,659]),([w53,w62,w66,w80,w89,w96,w107],[57,10,15,18,2,7,1,26,14,19,79,25,11,345,218,812,810,811,354,609,341,522,162,157,0]),([w53,w55,w62,w66,w80,w89,w107],[57,10,17,1,2,18,53,3,7,14,345,324,384,838,325,839,328,353,0]),([w53,w60,w62,w66,w80,w89,w107],[15,30,8,2,9,109,10,40,7,4,1,19,21,13,37,11,387,226,843,842,575,339,341,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x8_ok : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
noncomputable def stop_G8x9 : List StP := [([w9,w53,w62,w66,w80,w89,w91,w107],[6,2,16,12,5,3,1,55,32,8,177,352,735,345,374,276,736,186,255,394,0]),([w9,w12,w53,w62,w66,w80,w107],[1,5,29,9,34,8,16,3,6,2,49,21,20,45,85,14,352,778,777,374,386,200,713,397,504,772,773,750,0]),([w53,w62,w66,w80,w89,w105,w107],[1,2,11,4,56,14,7,23,6,5,10,9,8,464,209,789,788,0]),([w53,w62,w66,w79,w80,w89,w107],[2,3,6,23,7,4,9,5,20,10,52,464,384,210,837,0]),([w53,w62,w66,w78,w80,w89,w107],[23,15,3,4,2,7,11,5,32,12,384,345,210,840,161,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x9_ok : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
noncomputable def stop_G8x10 : List StP := [([w12,w53,w62,w66,w80,w84,w89,w107],[6,2,5,4,8,40,10,9,1,24,19,25,17,32,21,47,34,386,385,226,383,359,382,352,387,340,343,331,227,354]),([w12,w38,w53,w62,w66,w80,w89,w107],[1,16,13,39,8,23,10,15,9,24,4,3,14,5,22,47,19,32,34,397,226,471,387,352,454,389,388,227,331,460,354,398]),([w40,w53,w62,w66,w80,w88,w89],[15,30,2,9,8,1,42,23,5,11,12,44,19,48,52,31,13,57,37,45,671,218,354,694,693,0]),([w10,w53,w62,w66,w89,w107],[4,30,23,15,3,19,10,12,16,1,2,5,31,345,374,224,312,354,826,223,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x10_ok : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
noncomputable def stop_G8x11 : List StP := [([w1,w38,w53,w62,w66,w80,w89,w107],[17,42,2,27,32,1,3,12,16,13,56,8,4,41,7,36,34,392,324,398,470,358,395,394,323,388,421,390,0]),([w53,w62,w66,w80,w89,w91,w107],[3,16,2,11,12,5,15,10,1,13,31,18,51,4,175,464,735,366,754,276,162,157,0]),([w9,w53,w62,w66,w80,w88,w107],[23,15,42,5,1,2,37,66,3,12,49,26,60,345,384,194,352,193,189,767,504,374,750,341,0]),([w53,w62,w66,w80,w89,w90,w107],[55,5,2,8,4,23,9,17,32,1,14,387,210,352,800,304,799,386,397,0]),([w53,w62,w66,w75,w80,w89,w107],[6,2,8,5,4,9,3,23,13,24,18,31,36,1,33,20,230,400,847,386,394,162,157,763,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x11_ok : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
noncomputable def stop_G8x12 : List StP := [([w12,w53,w63,w66,w80,w89,w107],[2,11,62,6,1,8,4,43,9,13,3,14,5,33,34,230,226,229,175,228,0]),([w12,w34,w53,w66,w80,w89,w107],[2,20,15,38,8,9,4,26,11,1,18,17,16,35,34,238,331,226,314,332,247,241,235,262,274,0]),([w12,w53,w62,w66,w80,w98,w107],[1,18,45,10,31,7,6,8,25,4,2,14,21,13,34,352,563,226,562,561,522,483,559,560,0]),([w12,w39,w53,w62,w66,w80,w107],[16,2,1,18,8,17,45,4,7,11,23,5,22,13,3,111,14,31,37,464,226,599,598,387,0]),([w22,w53,w62,w66,w80,w89,w107],[3,15,13,11,16,2,10,5,4,41,31,39,9,387,175,386,242,711,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x12_ok : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
noncomputable def stop_G8x13 : List StP := [([w53,w63,w66,w80,w88,w89,w107],[11,2,79,42,8,43,6,1,13,5,81,37,12,4,171,210,218,216,217,176,0]),([w34,w53,w66,w80,w88,w89,w107],[30,42,2,26,19,38,15,1,12,18,35,11,4,52,235,215,218,311,241,234,274,314,0]),([w34,w53,w66,w80,w89,w107,w111],[10,6,5,7,28,9,1,35,4,16,52,8,241,316,317,315,262,245,235,248,314,0]),([w53,w62,w66,w80,w84,w88,w89,w107],[15,42,2,25,73,8,32,1,21,33,4,52,359,366,218,367,368,383,340,382,215,343,354,0]),([w38,w53,w62,w66,w80,w88,w89,w107],[15,42,2,26,1,8,12,23,65,13,24,33,37,32,4,52,392,218,457,366,398,395,215,394,354,388,458,460,389,0]),([w38,w53,w62,w66,w80,w89,w107,w111],[6,2,3,21,10,4,7,1,56,39,13,17,16,47,28,32,27,52,8,14,398,465,317,461,463,464,315,462,352,394,395,388,389,392,460]),([w53,w62,w66,w80,w88,w98,w107],[15,30,42,26,37,10,2,58,7,1,12,25,112,33,3,52,345,218,551,352,522,550,552,508,483,324,0]),([w1,w40,w53,w62,w66,w80,w89],[17,11,2,27,1,42,18,45,3,5,9,4,8,671,324,701,384,702,700,317,354,327,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x13_ok : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
noncomputable def stop_G8x14 : List StP := [([w1,w34,w53,w66,w80,w89,w107],[11,17,2,38,7,1,3,16,13,42,8,4,35,36,12,34,235,241,324,323,231,158,248,0]),([w53,w62,w66,w80,w88,w89,w109],[15,30,10,2,26,8,75,9,42,1,44,19,21,13,57,37,11,12,4,606,353,218,622,621,0]),([w12,w53,w62,w66,w74,w80,w107],[6,2,16,18,1,8,25,34,9,3,13,10,7,14,41,36,101,29,177,386,397,387,351,712,713,0]),([w8,w53,w62,w66,w80,w89,w107],[2,40,1,3,23,4,9,11,10,15,13,18,7,12,5,8,31,464,175,258,745,746,352,386,394,0]),([w9,w53,w62,w66,w80,w89,w107,w108],[23,15,55,2,5,3,1,12,54,7,387,352,188,733,468,734,394,736,749,750,0]),([w10,w53,w62,w66,w80,w89,w107],[4,23,15,5,1,3,12,19,13,31,48,345,172,374,224,312,354,826,223,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x14_ok : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL stop_G8x2) (BL stop_G8x3))) (BN (BL stop_G8x4) (BN (BL stop_G8x5) (BL stop_G8x6)))) (BL [])) (BN (BL stop_G8x7) (BL stop_G8x8))) (BN (BN (BL []) (BN (BN (BL stop_G8x9) (BL stop_G8x10)) (BL stop_G8x11))) (BN (BL []) (BN (BL stop_G8x12) (BN (BL stop_G8x13) (BL stop_G8x14))))))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LL stop_B stop_W stop_I7 stop_G8x1_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) (LL stop_B stop_W stop_I7 stop_G8x3_ok))) (LN (LL stop_B stop_W stop_I7 stop_G8x4_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x5_ok) (LL stop_B stop_W stop_I7 stop_G8x6_ok)))) levelEmpty) (LN (LL stop_B stop_W stop_I7 stop_G8x7_ok) (LL stop_B stop_W stop_I7 stop_G8x8_ok))) (LN (LN levelEmpty (LN (LN (LL stop_B stop_W stop_I7 stop_G8x9_ok) (LL stop_B stop_W stop_I7 stop_G8x10_ok)) (LL stop_B stop_W stop_I7 stop_G8x11_ok))) (LN levelEmpty (LN (LL stop_B stop_W stop_I7 stop_G8x12_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x13_ok) (LL stop_B stop_W stop_I7 stop_G8x14_ok))))))
noncomputable def stop_G9x0 : List StP := [([w53,w62,w66,w80,w89,w107,w109],[6,20,8,16,11,9,40,2,19,26,1,17,3,21,13,353,603,161,602,600,601,387,384,341,345,0]),([w40,w53,w62,w66,w80,w89,w107],[6,20,8,9,1,3,18,5,2,27,11,17,632,161,464,630,629,353,631,341,345,0]),([w53,w62,w66,w74,w80,w89,w107],[25,4,23,9,2,17,30,3,10,1,13,18,36,11,82,345,167,164,341,166,703,387,464,351,162,157,683,353,0]),([w53,w62,w66,w80,w89,w106,w107],[21,4,22,19,6,7,11,14,1,9,16,32,82,3,234,662,352,345,661,181,384,683,353,0]),([w9,w53,w62,w66,w80,w89,w107],[21,6,12,4,11,5,3,1,2,9,32,16,31,33,29,743,352,186,345,341,255,185,683,353,0]),([w18,w53,w62,w66,w80,w89,w107],[4,27,22,17,9,20,8,10,7,16,11,3,1,29,18,234,345,784,201,353,384,464,0]),([w53,w62,w66,w80,w89,w107,w110],[21,8,24,44,7,6,2,27,1,12,3,72,20,4,210,234,790,446,441,387,345,0]),([w20,w53,w62,w66,w80,w89,w107],[22,21,3,44,6,12,20,16,7,19,10,27,4,17,11,51,234,808,464,353,805,211,162,157,345,762,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_G9x1 : List StP := [([w53,w63,w66,w80,w89,w107],[2,20,8,4,7,35,6,9,11,1,43,3,14,5,62,17,13,160,161,162,210,159,0]),([w34,w53,w66,w80,w89,w107],[2,10,8,9,4,18,6,5,26,3,1,17,11,14,35,231,157,161,234,158,0]),([w53,w62,w66,w80,w84,w89,w107],[6,2,4,3,38,19,14,10,25,1,17,43,21,36,32,24,341,161,342,343,340,344,384,345,353,0]),([w38,w53,w62,w66,w80,w89,w107],[6,8,9,10,1,3,2,16,14,27,17,39,32,24,5,13,421,161,389,395,388,341,390,345,353,0]),([w53,w62,w66,w80,w89,w98,w107],[6,20,9,14,7,11,17,26,2,1,27,25,18,475,161,474,472,352,345,473,341,353,0]),([w39,w53,w62,w66,w80,w89,w107],[4,17,11,2,9,23,7,1,5,18,13,27,16,345,161,592,591,593,464,387,473,341,353,0]),([w53,w62,w66,w77,w80,w89,w107],[6,5,8,20,14,27,2,4,11,7,40,19,10,1,17,3,72,761,384,464,208,205,353,341,762,207,345,0]),([w0,w53,w62,w66,w80,w89,w107],[5,8,24,6,27,14,2,3,18,7,4,20,17,51,210,542,341,301,365,387,162,157,762,345,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x1_ok : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
noncomputable def stop_G9x2 : List StP := [([w53,w62,w66,w80,w88,w89,w107],[26,15,30,42,2,8,23,10,1,12,5,33,11,4,52,345,219,353,215,809,218,354,830,162,157,341,0]),([w53,w62,w66,w80,w89,w107,w111],[5,10,7,6,3,9,27,1,11,2,4,52,8,210,832,345,352,831,317,384,341,830,0]),([w1,w53,w62,w66,w80,w89,w107],[11,27,17,2,5,42,3,7,10,1,13,8,4,41,12,34,210,345,324,841,338,341,384,0]),([w12,w53,w62,w66,w80,w89,w107],[21,6,20,8,9,4,2,10,16,1,18,5,31,33,11,34,846,387,352,227,331,830,226,353,345,354,341,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x2_ok : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
noncomputable def stop_D9 : BTree StP := (BN (BN (BN (BN (BL stop_G9x0) (BL stop_G9x1)) (BL [])) (BL [])) (BL stop_G9x2))
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LN (LN (LL stop_B stop_W stop_I8 stop_G9x0_ok) (LL stop_B stop_W stop_I8 stop_G9x1_ok)) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I8 stop_G9x2_ok))
noncomputable def stop_G10x0 : List StP := [([w53,w62,w66,w80,w89,w107],[6,5,20,8,9,27,4,3,2,10,1,17,7,16,11,18,14,339,162,157,161,338,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G10x0_ok : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_G10x0_ok)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (361901323102497348 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0x0505bb55ff44aa44
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨2, by decide⟩
    let r1 : Row := ⟨3, by decide⟩
    let r2 : Row := ⟨11, by decide⟩
    let r3 : Row := ⟨59, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  omega

def witness : Circuit := ⟨[⟨.and, [1,3]⟩,⟨.or, [1,5]⟩,⟨.or, [0,4]⟩,⟨.and, [3,8]⟩,⟨.and, [4,5]⟩,⟨.or, [0,6]⟩,⟨.not, [11]⟩,⟨.and, [12,7]⟩,⟨.or, [13,9]⟩,⟨.or, [0,2]⟩,⟨.and, [15,10]⟩,⟨.not, [16]⟩,⟨.and, [17,14]⟩], 18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_130062__k13

theorem PEqualNP.Outside.V_meta_130062__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361901323102497348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361901323102497348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130062__k13.LB.upper, PEqualNP.Outside.V_meta_130062__k13.LB.lower⟩
